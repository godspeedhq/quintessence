# Prior Art: ZFS / OpenZFS (transactional object store, copy-on-write Merkle tree, atomic root publication)

Status: prior-art survey for Quintessence. Access date for all sources: 2026-12-10.

## Claim classification

Each substantive claim carries a tag:

- **[SF]** Sourced fact. Stated in a primary source listed in the references. Quotes are verbatim. Struct definitions, function names and comments come from OpenZFS source at a pinned commit.
- **[IA]** Informal argument. Our reasoning, not proven.
- **[H]** Hypothesis. A conjecture that could be tested or formalised.
- **[UQ]** Unresolved question.

Part I (sections 1 to 9) contains sourced material only. Where we describe how mechanisms fit together, we cite the code that shows it. Part II (sections 10 to 14) is our analysis and is kept separate. Source tags such as [S:spa.h] or [P03] point to the references in section 15.

**Source pin.** Unless noted otherwise, source citations refer to OpenZFS `master` at commit `f8d02e59dc5aad5c4fb5f6df5f13a5647822b621`, fetched on 2026-12-10. Line numbers are for that commit and will drift. The 2006 Sun on-disk specification [SPEC06] is outdated in places. Where it differs from current source, we say so.

---

# Part I: Sourced facts

## 1. Layering and responsibilities

### 1.1 The original architecture (2003)

- [SF][P03] The 2003 paper gives the stack from the bottom up: "the device driver exports a block device to the Storage Pool Allocator (SPA). The SPA handles block allocation and I/O, and exports virtually addressed, explicitly allocated and freed blocks to the Data Management Unit (DMU). The DMU turns the virtually addressed blocks from the SPA into a transactional object interface for the ZFS POSIX Layer (ZPL). Finally, the ZPL implements a POSIX file system on top of DMU objects".
- [SF][P03] Figure 3 labels the addresses passed between layers: ZPL → `< dataset, object, offset >` → DMU → `< data virtual address >` → SPA → `< physical device, offset >`. The DMU/ZPL boundary is labelled "Object Transaction Interface".
- [SF][P03] On vdevs: "Most vdevs take only about 100 lines of code to implement; this is because on-disk consistency is maintained by the DMU, rather than at the block allocation level."
- [SF][P03] Allocation: "Storage is divided up into metaslabs, which are in turn divided into blocks of a particular size". It is described as "a derivative of the slab allocator".
- [SF][P03] Stated contribution: "integrating all these techniques together in an actual implementation of a general purpose POSIX file system using pooled storage, transactional copy-on-write of all blocks, an object-based storage model, and self-validating checksums."

### 1.2 The seven pieces (2006 specification)

- [SF][SPEC06] "The ZFS software is comprised of seven distinct pieces: the SPA (Storage Pool Allocator), the DSL (Dataset and Snapshot Layer), the DMU (Data Management Layer), the ZAP (ZFS Attribute Processor), the ZPL (ZFS Posix layer), the ZIL (ZFS Intent Log), and ZVOL (ZFS Volume)."
- [SF][SPEC06] DMU: it "consumes blocks and groups them into logical units called objects. Objects can be further grouped by the DMU into object sets." The spec also says: "With the exception of a small amount of infrastructure, described in chapters 1 and 2, everything in ZFS is an object."
- [SF][SPEC06] DSL: it "provides a mechanism for describing and managing relationships-between and properties-of object sets". There are four kinds of object set: filesystems, clones, snapshots and volumes.
- [SF][SPEC06] Object-set types: `DMU_OST_META` (DSL), `DMU_OST_ZFS` (ZPL) and `DMU_OST_ZVOL`.

### 1.3 Component map (current source)

| Component | Responsibility | Key on-disk / API anchors |
|---|---|---|
| SPA | Pool-wide: vdev tree, block allocation (metaslabs, space maps), I/O via ZIO, txg sync, uberblock publication, import/rewind | `spa.h` (`blkptr_t`, `dva_t`), `spa.c` (`spa_sync`, `spa_ld_select_uberblock`, `spa_load_best`) |
| VDEV | Device tree. Leaves are disks or files. Interior nodes are mirror, RAID-Z, dRAID and root. Also labels and uberblock rings | `vdev_impl.h` (`vdev_label_t`), `vdev_label.c` (`vdev_config_sync`), `vdev_mirror.c`, `vdev_raidz.c` |
| ZIO | Staged I/O pipeline: compression, encryption, checksum, dedup, gang blocks, allocation, vdev I/O, verification | `zio_impl.h` (`enum zio_stage`), `zio.c` |
| DMU | Objects and object sets, buffers (dbufs), transactions, txg assignment | `dmu.h`, `dnode.h` (`dnode_phys_t`), `dmu_objset.h` (`objset_phys_t`), `dmu_tx.c`, `txg.c` |
| DSL | Datasets, snapshots, clones, properties, space accounting, dead lists, synctasks | `dsl_dataset.h` (`dsl_dataset_phys_t`), `dsl_deadlist.c`, `dsl_destroy.c`, `dsl_synctask.c` |
| ZAP | Name→value attribute objects (directories, property tables, MOS directory) | `zap.h` |
| ZPL | POSIX semantics on DMU objects: znodes, directories as ZAPs, SA, range locks, ZIL records | `zfs_znode.h`, `zfs_vnops.c`, `zfs_log.c` |
| ZIL | Per-dataset intent log for synchronous semantics, replayed on mount | `zil.h`, `zil.c` |
| ZVOL | Block device on one DMU object | `zvol.h`, `zvol.c` |

## 2. On-disk structures

### 2.1 Block pointer (`blkptr_t`)

- [SF][S:spa.h] The struct:

```c
typedef struct blkptr {
	dva_t		blk_dva[SPA_DVAS_PER_BP]; /* Data Virtual Addresses */
	uint64_t	blk_prop;	/* size, compression, type, etc	    */
	uint64_t	blk_prop2;	/* additional properties	    */
	uint64_t	blk_pad;	/* Extra space for the future	    */
	uint64_t	blk_birth_word[2];
	uint64_t	blk_fill;	/* fill count			    */
	zio_cksum_t	blk_cksum;	/* 256-bit checksum		    */
} blkptr_t;
```

  It is 128 bytes (`SPA_BLKPTRSHIFT 7`), with `SPA_DVAS_PER_BP 3`. Each `dva_t` is `uint64_t dva_word[2]`, holding a vdev id, an offset, ASIZE and the gang bit G.
- [SF][S:spa.h] The layout comment defines the fields. LSIZE is "logical size". PSIZE is "physical size (after compression)". ASIZE is "allocated size (including RAID-Z parity and gang block headers)". `lvl` is the "level of indirection". `type` is the "DMU object type". `cksum` and `comp` are function ids. B is byteorder, D is dedup, X is encryption and E is embedded. "phys birth" is the "txg when dva[0] was written; zero if same as logical birth txg". "log. birth" is the "transaction group in which the block was logically born". "fill count" is the "number of non-zero blocks under this bp". "checksum[4]" is the "256-bit checksum of the data this bp describes".
- [SF][S:spa.h] Encrypted BPs reuse fields. DVA[2] holds the salt and part of the IV. The checksum is split into "128-bit checksum" plus "128-bit message authentication code". "As a result encrypted blocks can only have 2 copies maximum instead of the normal 3."
- [SF][S:spa.h] Embedded BPs carry up to 112 bytes of payload inside the pointer itself (`BPE_PAYLOAD_SIZE`). They are used for small data and redaction.
- [SF][S:spa.h] Holes: a hole is a block that has "either 1) never been written to, or 2) is zero-filled". Holes are "represented in the blkptr_t structure by zeroed blk_dva". Logical size, level, type and birth "are all also stored for holes that were written to at some point".
- [SF][S:spa.h] Indirection fan-out: `BP_SPANB(indblkshift, level)` is the number of L0 pointers covered. For example, "an L1 block with a blocksize of 128kb could point to ... 1024 L0 block pointers".
- [SF][SPEC06] The 2006 spec describes the same 128-byte pointer with a single "birth txg" field. The split into logical and physical birth came later. In the spec's checksum table, "on" maps to fletcher2. Today "on" means fletcher4 (section 5.2).

### 2.2 dnode (`dnode_phys_t`)

- [SF][S:dnode.h] Core fields: `dn_type`, `dn_indblkshift` ("ln2(indirect block size)"), `dn_nlevels` ("1=dn_blkptr->data blocks"), `dn_nblkptr`, `dn_bonustype`, `dn_checksum`, `dn_compress`, `dn_flags`, `dn_datablkszsec` ("data block size in 512b sectors"), `dn_bonuslen`, `dn_extra_slots`, `dn_maxblkid`, `dn_used`. These are followed by a tail union holding `dn_blkptr[]`, `dn_bonus[]` and an optional `dn_spill` block pointer.
- [SF][S:dnode.h] `DNODE_SHIFT 9` ("512 bytes"). Large dnodes occupy several 512-byte slots (`dn_extra_slots`). `DN_MAX_OBJECT_SHIFT 48` ("256 trillion (zfs_fid_t limit)").
- [SF][S:dnode.h] The tail-region comment draws three layouts of a 512-byte dnode: three block pointers; one block pointer plus 320 bytes of bonus; or one block pointer, bonus, and `dn_spill`.

### 2.3 Object set (`objset_phys_t`)

- [SF][S:dmu_objset.h]

```c
typedef struct objset_phys {
	dnode_phys_t os_meta_dnode;
	zil_header_t os_zil_header;
	uint64_t os_type;
	uint64_t os_flags;
	uint8_t os_portable_mac[ZIO_OBJSET_MAC_LEN];
	uint8_t os_local_mac[ZIO_OBJSET_MAC_LEN];
	... padding ...
	dnode_phys_t os_userused_dnode;
	dnode_phys_t os_groupused_dnode;
	dnode_phys_t os_projectused_dnode;
	...
} objset_phys_t;
```

- [SF][S:dmu.h] "Object 0 is the meta-dnode." The object table of an object set is itself an object (type `DMU_OT_DNODE`). The meta-dnode is the dnode whose data blocks are arrays of `dnode_phys_t`. Object number *n* is the *n*-th 512-byte slot of that object.
- [SF][S:dmu_objset.h] The objset root also embeds the dataset's ZIL header (`os_zil_header`) and the encryption MAC roots.

### 2.4 Dataset (`dsl_dataset_phys_t`) and the MOS

- [SF][S:dsl_dataset.h] `dsl_dataset_phys_t` contains `ds_prev_snap_obj`, `ds_prev_snap_txg`, `ds_next_snap_obj`, `ds_snapnames_zapobj`, `ds_num_children`, `ds_creation_txg`, `ds_deadlist_obj`, `ds_referenced_bytes`, `ds_unique_bytes`, `ds_guid` ("a 64-bit ID that will never change"), `ds_bp` and `ds_next_clones_obj`. The field `blkptr_t ds_bp` is the root block pointer of that dataset's `objset_phys_t`.
- [SF][SPEC06][S:uberblock_impl.h] The pool's Meta Object Set (MOS) is the DSL's object set (`DMU_OST_META`). The uberblock points to it: `blkptr_t ub_rootbp; /* MOS objset_phys_t */`. Dataset records (`dsl_dataset_phys_t`) are MOS objects. Their `ds_bp` points to each dataset's objset.
- [SF][P03] "All data in the pool is part of a tree of indirect blocks, with the data blocks as the leaves of the tree. The block at the root of the tree is called the uberblock."

The resulting chain is uberblock → MOS `objset_phys_t` → MOS meta-dnode → MOS objects (DSL dirs and datasets, space maps, config...) → `ds_bp` → dataset `objset_phys_t` → meta-dnode → dnodes → indirect blocks → data blocks. Every arrow is a `blkptr_t` that carries the child's checksum. The single exception is the arrow from a dnode to its slot inside a dnode block, which is containment, not a pointer.

### 2.5 Uberblock and vdev label

- [SF][S:uberblock_impl.h]

```c
struct uberblock {
	uint64_t	ub_magic;	/* UBERBLOCK_MAGIC		*/
	uint64_t	ub_version;	/* SPA_VERSION			*/
	uint64_t	ub_txg;		/* txg of last sync		*/
	uint64_t	ub_guid_sum;	/* sum of all vdev guids	*/
	uint64_t	ub_timestamp;	/* UTC time of last sync	*/
	blkptr_t	ub_rootbp;	/* MOS objset_phys_t		*/
	uint64_t	ub_software_version;
	uint64_t	ub_mmp_magic; uint64_t ub_mmp_delay; uint64_t ub_mmp_config;
	uint64_t	ub_checkpoint_txg;
	uint64_t	ub_raidz_reflow_info;
};
```

  `UBERBLOCK_MAGIC 0x00bab10c` ("oo-ba-bloc!"); `UBERBLOCK_SHIFT 10` ("up to 1K").
- [SF][S:vdev_impl.h] Each leaf vdev has `VDEV_LABELS 4` labels, two at the front of the device and two at the end. Each label holds 8K of padding, an 8K boot environment block, a `VDEV_PHYS_SIZE (112 << 10)` nvlist, and a `VDEV_UBERBLOCK_RING (128 << 10)` array of uberblock slots.
- [SF][SPEC06] Labels are placed at the front and back of the device "Based on the assumption that corruption (or accidental disk overwrites) typically occurs in contiguous chunks". The spec also says "the vdev label does not have copy-on-write semantics like everything else in ZFS."
- [SF][S:vdev_label.c] The label nvlist holds `version`, `name`, `state`, `txg`, `pool_guid`, `vdev_tree` and `features_for_read`. Leaf labels also hold `top_guid` and `guid`.

## 3. Transactions, TXGs and the DMU (deep dive)

### 3.1 Object identity and lifecycle

- [SF][P03] "Objects are identified by 64-bit numbers, contain up to 2^64 bytes of data, and can be created, destroyed, read, and written." Also: "A dataset provides a private namespace for the objects contained by the dataset." And: "each gets its own private object number namespace."
- [SF][S:dmu.h] `dmu_object_alloc(os, ot, blocksize, bonus_type, bonus_len, tx)`: "Allocate an object from this objset. The range of object numbers available is (0, DN_MAX_OBJECT). Object 0 is the meta-dnode. The transaction must be assigned to a txg. The newly allocated object will be 'held' in the transaction". `dmu_object_claim()` "allocates a specific object number. If that number is already allocated, it fails and returns EEXIST."
- [SF][S:dmu.h] `dmu_object_free(os, object, tx)`: "The object's data will be freed as well". It fails with EBUSY "If there are any holds on this object's buffers ... or tx holds on the object", and with ENOENT if the object is not allocated.
- [SF][S:dmu_object.c] Object numbers are reused. The allocator in `dmu_object_alloc_impl` hands out per-CPU chunks of dnode slots and rescans for sparse regions after objects are freed. Its comment notes: "dmu_traverse depends on the behavior that we use multiple blocks of the dnode object before going back to reuse objects."
- [SF][S:zfs_vfsops.c (Linux)][S:zfs_znode.h] The ZPL therefore keeps a generation number per znode (`SA_ZPL_GEN`). NFS file handles carry `zf_gen`, which is compared against the znode's generation ("znode gen (%llu) != fid gen (%llu)").
- [SF][S:zvol.c][S:zvol.h] Fixed object numbers are also used. The ZVOL creates `ZVOL_OBJ 1ULL` with `dmu_object_claim` and `ZVOL_ZAP_OBJ 2ULL` with `zap_create_claim`. The ZPL master node is `MASTER_NODE_OBJ 1` [S:zfs_znode.h].

### 3.2 Buffers and holds

- [SF][S:dmu.h] `dmu_buf_hold(os, object, offset, tag, &db, flags)`: "Obtain the DMU buffer from the specified object which contains the specified offset. dmu_buf_hold() puts a 'hold' on the buffer, so that it will remain in memory. You must release the hold with dmu_buf_rele()." Also: "You must call dmu_buf_read, dmu_buf_will_dirty, or dmu_buf_will_fill on the returned buffer before reading or writing the buffer's db_data." And: "The object number must be a valid, allocated object number."
- [SF][S:dmu.h] `dmu_buf_will_dirty(db, tx)` requires that "The transaction (tx) must be assigned to a txg ... The buffer's object must be held in the tx". The bulk helpers are `dmu_write(os, object, offset, size, buf, tx)` and `dmu_read(...)`. `dmu_free_range` frees a byte range, and a size of -1 means "to end-of-file".
- [SF][S:dmu.h] Bonus buffers are held with `dmu_bonus_hold()`. The ZPL stores znode attributes there through the SA layer.

### 3.3 The transaction protocol

- [SF][S:dmu.h] The header comment states the protocol in full: "You must create a transaction, then hold the objects which you will (or might) modify as part of this transaction. Then you must assign the transaction to a transaction group. Once the transaction has been assigned, you can modify buffers which belong to held objects as part of this transaction. You can't modify buffers before the transaction has been assigned; you can't modify buffers which don't belong to objects which this transaction holds; you can't hold objects once the transaction has been assigned. ... You can abort the transaction before it has been assigned. Note that you may hold buffers (with dmu_buf_hold) at any time, regardless of transaction state."
- [SF][S:dmu.h] The API: `dmu_tx_create(os)`; `dmu_tx_hold_write`, `_append`, `_clone_by_dnode`, `_free`, `_zap(tx, object, add, name)`, `_bonus`, `_spill`, `_sa`, `_sa_create`; `dmu_tx_assign(tx, flags)`; `dmu_tx_wait`; `dmu_tx_commit`; `dmu_tx_abort`; `dmu_tx_get_txg`; and `dmu_tx_callback_register`.
- [SF][S:dmu_tx.c] Holds are declarations for sizing, not locks. `dmu_tx_hold_write` calls `dmu_tx_count_write(txh, off, len)` to estimate dirty space. `DMU_MAX_ACCESS` is `(64 * 1024 * 1024) /* 64MB */` and is asserted as an upper bound on a single hold's length [S:dmu.h].
- [SF][S:dmu_tx.c] One transaction covers one object set. `dmu_tx_create(os)` records `tx->tx_objset = os`, and every `dmu_tx_hold_*` uses `tx->tx_objset`. Line 736 asserts `dn->dn_objset == tx->tx_objset`. A separate path, `dmu_tx_create_dd(dsl_dir_t *)`, exists for DSL (MOS) changes.
- [SF][S:dmu_tx.c] The `dmu_tx_assign` comment: with `DMU_TX_WAIT`, if the open txg is full the call waits, and "will only fail if we're truly out of space (ENOSPC), over quota (EDQUOT), or required data for the transaction could not be read from disk (EIO)". Without `DMU_TX_WAIT`, it returns ERESTART, and "the caller should drop all locks, call dmu_tx_wait(), and try again." On monotonicity: "It is guaranteed that subsequent successful calls to dmu_tx_assign() will assign the tx to monotonically increasing txgs. ... This guarantee holds both for subsequent calls from one thread and for multiple threads."
- [SF][S:dmu.h] Commit callbacks: "The callback will be called after the transaction has been safely written to stable storage and will also be called if the dmu_tx is aborted." The header notes that Lustre is "the only user of commit callback currently".
- [SF][S:zfs_vnops.c] The ZPL write path follows the protocol. It takes `zfs_rangelock_enter(&zp->z_rangelock, woff, n, RL_WRITER)`, then calls `dmu_tx_create(zfsvfs->z_os)`, `dmu_tx_hold_sa(...)`, `dmu_tx_hold_write_by_dnode(...)` and `dmu_tx_assign(tx, DMU_TX_WAIT)`. It then copies the data, updates attributes with `sa_bulk_update`, and calls `zfs_log_write(zilog, tx, TX_WRITE, ...)`, `dmu_tx_commit(tx)` and, if synchronous, `zil_commit(zilog, zp->z_id)`.
- [SF][P03] "A transaction is a group of changes with the guarantee that either of all of the changes will complete (be visible on-disk) or none of the changes will complete, even in the face of hardware failure or system crash." On the ZPL: "Updates are atomic; as long as the ZPL groups related changes into transactions correctly, it will never see an inconsistent on-disk state". Also: "In ZFS, on-disk consistency is implemented exactly once for all file system operations."

### 3.4 Transaction groups

- [SF][S:txg.c] From the block comment: "ZFS asserts consistency at the granularity of these transaction groups. Each successive transaction group (txg) is assigned a 64-bit consecutive identifier. There are three active transaction group states: open, quiescing, or syncing." Also: "transactions -- operations that change in-memory structures -- are accepted into the txg in the open state, and are completed while the txg is in the open or quiescing states. The accumulated changes are written to disk in the syncing state."
- [SF][S:txg.c] On syncing: "The process of writing out modified data can, in turn modify more data. For example when we write new blocks, we need to allocate space for them; those allocations modify metadata (space maps)... ZFS iterates, writing out data until it converges". Also: "after a certain number of passes ZFS begins overwriting locations on stable storage that had been allocated earlier in the syncing state (and subsequently freed). ... Further, to hasten convergence, after a prescribed number of passes, ZFS also defers frees, and stops compressing."
- [SF][S:txg.c] On synctasks: "A synctask is the mechanism by which some administrative activities work such as creating and destroying snapshots or datasets." Also: "To complete the syncing state, ZFS writes out a new uberblock, the root of the tree of blocks that comprise all state stored on the ZFS pool."
- [SF][S:txg.c] `uint_t zfs_txg_timeout = 5; /* max seconds worth of delta per txg */`. [S:txg.h] `TXG_CONCURRENT_STATES 3 /* open, quiescing, syncing */` and `TXG_DEFER_SIZE 2`.
- [SF][S:dsl_synctask.c] Synctask check and sync functions run with `dp_config_rwlock` held for write in syncing context. "no changes can be made between the check and sync funcs". [D:zfs-snapshot] "Snapshots are created atomically." Also: "Recursive snapshots created through the -r option are all created at the same time."
- [SF][P03] The 2003 description: "Transactions are implemented by writing out all the blocks involved and then rewriting the uberblock once for the entire transaction. For efficiency, the DMU groups many transactions together".

### 3.5 What the DMU does not provide (sourced evidence)

- [SF][S:dmu.h][S:dmu_tx.c] There is no rollback after assignment. Abort is allowed only "before it has been assigned". After assignment the caller must commit, and the changes join the txg.
- [SF][S:zfs_vnops.c] Isolation is not provided by the DMU. The ZPL serialises concurrent file access itself with `z_rangelock` (`zfs_rangelock_enter`). The `dmu_tx_hold_*` calls estimate space and pin dnodes; they do not lock against other transactions. Our reading is that this is consistent with the header comment, which describes holds only as a precondition for modification.
- [SF][S:dmu_tx.c] A single transaction cannot span object sets (the assertion at line 736). Pool-wide administrative changes across datasets use synctasks in syncing context instead (section 3.4).
- [SF][P03][S:zil.c] Durability of an individual transaction is not immediate. Its changes reach disk when its txg syncs. "our implementation of transactions will lose the last few seconds of writes if the system unexpectedly crashes" [P03]. The ZIL exists to close this gap (section 4.4).

### 3.6 ZPL on the DMU

- [SF][S:zfs_znode.h] The ZPL master node is object `MASTER_NODE_OBJ 1`, a ZAP. Its keys include `"ROOT"` (root directory object), `"DELETE_QUEUE"` (the unlinked set), `"VERSION"`, `"FUID"`, `"SHARES"` and `"SA_ATTRS"`.
- [SF][S:zfs_znode.h] Directories are ZAP objects. Each entry value packs the type into the top 4 bits and the object number into the low 48 bits (`ZFS_DIRENT_TYPE(de) BF64_GET(de, 60, 4)`, `ZFS_DIRENT_OBJ(de) BF64_GET(de, 0, 48)`).
- [SF][P03] "When the file system needs a new inode, it simply allocates a new object and writes the inode data to the object." Footnote 11: "both the inode and the data could be stored in the same DMU object". In current ZFS, znode attributes live in the dnode bonus buffer or spill block through the System Attribute (SA) layer (`sa.h`, `dmu_tx_hold_sa`).
- [SF][P03] "Databases or NFS servers could use the DMU's transactional object interface directly. File systems of all sorts are easily built on top of the DMU -- two of our team members implemented the first usable prototype of the ZPL in only six weeks."

### 3.7 ZVOL on the DMU

- [SF][SPEC06] "A ZVOL object set has a very simple format consisting of two objects: a properties object and a data object". The data object is `DMU_OT_ZVOL`, object 1. The properties object is a ZAP holding `volsize`, object 2. [S:zvol.c] The ZVOL frees ranges with `dmu_free_long_range(zv->zv_objset, ZVOL_OBJ, offset, ...)`.
- [SF][S:zvol.c] There are no directories, no znodes and no per-file namespace. The DMU object's offset space is the block device's LBA space.

## 4. Copy-on-write, atomic publication and recovery

### 4.1 COW to the root

- [SF][P03] "Whenever any part of a block is written, a new block is allocated and the entire modified block is copied into it. Since the indirect block must be written in order to record the new location of the data block, it must also be copied to a new block. Newly written indirect blocks 'ripple' all the way up the tree to the uberblock."
- [SF][SPEC06] "ZFS provides a truly consistent on-disk format, but using a copy on write (COW) transaction model. This model ensures that on disk data is never overwritten and all on disk updates are done atomically."
- [SF][P03] versus [SF][SPEC06]: the 2003 paper says the DMU "rewrites [the uberblock] in place". The 2006 spec and current code say otherwise: "the active uberblock is never overwritten. Instead, all updates to an uberblock are done by writing a modified uberblock to another element of the uberblock array." [SPEC06] The paper's description therefore predates the shipped design.

### 4.2 The commit sequence (`vdev_config_sync`)

[SF][S:vdev_label.c] `vdev_config_sync(spa, svd, svdcount, txg, status)` (line 2243) runs the following steps in order:

1. "Flush the write cache of every disk that's been written to in this transaction group. This ensures that all blocks written in this txg will be committed to stable storage before any uberblock that references them." (`zio_flush` on each dirty vdev, then `zio_wait`.)
2. "Sync out the even labels (L0, L2) for every dirty vdev. If the system dies in the middle of this process, that's OK: all of the even labels that made it to disk will be newer than any uberblock, and will therefore be considered invalid. The odd labels (L1, L3), which have not yet been touched, will still be valid. We flush the new labels to disk to ensure that all even-label updates are committed to stable storage before the uberblock update."
3. "Sync the uberblocks to all vdevs in svd[]. If the system dies in the middle of this step, there are two cases to consider, and the on-disk state is consistent either way: (1) If none of the new uberblocks made it to disk, then the previous uberblock will be the newest, and the odd labels ... will be valid with respect to that uberblock. (2) If one or more new uberblocks made it to disk, then they will be the newest, and the even labels ... will be valid with respect to the new uberblocks."
4. "Sync out odd labels for every dirty vdev. ... We flush the new labels to disk to ensure that all odd-label updates are committed to stable storage before the next transaction group begins."

- [SF][S:vdev_label.c] Uberblock slot: `n = (ub->ub_txg - ...) % (VDEV_UBERBLOCK_COUNT(vd) - m)`. The same uberblock is written into that slot of all `VDEV_LABELS` labels of each chosen vdev.
- [SF][S:spa.h][S:spa.c] When the vdev config is not dirty, uberblocks go to a subset of vdevs, `SPA_SYNC_MIN_VDEVS 3` ("min vdevs to update during sync"), chosen by `spa_select_uberblock_vdevs`. When the config is dirty, they go to all top-level children (`spa_sync_rewrite_vdev_config`). If writing fails, the loop calls `zio_suspend(spa, NULL, ZIO_SUSPEND_IOERR)` and `zio_resume_wait(spa)`, then retries.
- [SF][S:vdev_label.c] The hardware assumption is stated in the RAID-Z expansion comment: "if we overwrote the same slot, and we lose power during the uberblock write, and the disk does not do single-sector overwrites atomically (even though it is required to - i.e. we should see either the old or the new uberblock), then we could lose this txg's uberblock."

### 4.3 Self-validation of the root and selection at import

- [SF][S:zio_checksum.c] Labels and uberblocks use the `"label"` checksum: SHA-256 with `ZCHECKSUM_FLAG_EMBEDDED`, stored inside the block. Its verifier is the block's own offset: "Set the external verifier for a label block based on its offset. The vdev is implicit, and the txg is unknowable at pool open time -- hence the logic in vdev_uberblock_load() to find the most recent copy." Gang headers are verified against `<vdev, offset, txg>`, "a tuple which is guaranteed to be unique for the life of the pool."
- [SF][P03] "the uberblock has an embedded checksum that detects this form of failure, and the DMU will read a backup uberblock from another location." [SF][SPEC06] "The uberblock with the highest transaction group number and valid SHA-256 checksum is the active uberblock."
- [SF][S:vdev_label.c] During `vdev_uberblock_load_done`, a candidate must have no I/O or checksum error (`zio->io_error == 0`) and pass `uberblock_verify(ub) == 0`, which checks magic and byte order. Candidates are ordered by `vdev_uberblock_compare`: `ub_txg` first, then `ub_timestamp`, then the MMP sequence number. The best candidate must also satisfy `ub->ub_txg <= spa->spa_load_max_txg`.
- [SF][S:spa.c] Rewind is implemented by `spa_load_retry`, which sets `spa->spa_load_max_txg = spa->spa_uberblock.ub_txg - 1` and loads again. `spa_load_best` bounds this. [D:zpool-import] `-F`: "Attempt to return the pool to an importable state by discarding the last few transactions. ... If successful, the data from the discarded transactions is irretrievably lost." `-X`: "This allows the pool to be rolled back to a txg which is no longer guaranteed to be consistent."
- [SF][S:metaslab_impl.h] Deferred frees make rewind safe: "a block that is freed in txg 50 will not be available for reallocation until txg 52 (50 + TXG_DEFER_SIZE). This provides a safety net for uberblock rollback. A pool could be safely rolled back TXG_DEFERS_SIZE transactions groups and ensure that no block has been reallocated."

### 4.4 The ZIL: acknowledged synchronous writes

- [SF][S:zil.c] "The ZFS Intent Log (ZIL) saves 'transaction records' (itxs) of system calls that change the file system. Each itx has enough information to be able to replay them after a system crash, power loss, or equivalent failure mode. These are stored in memory until either: 1. they are committed to the pool by the DMU transaction group (txg), at which point they can be discarded; or 2. they are committed to the on-disk ZIL for the dataset being modified (e.g. due to an fsync, O_DSYNC, or other synchronous requirement)."
- [SF][S:zil.c] "there is one ZIL per dataset". The on-disk format is "a single, per-dataset, ZIL header; which points to a chain of - zero or more ZIL blocks; each of which contains - zero or more ZIL records". Log blocks are "dynamically allocated and freed as needed from the blocks available on the pool, though they can be preferentially allocated from a dedicated 'log' vdev."
- [SF][S:zil.h] `zil_header_t` holds `zh_claim_txg`, `zh_replay_seq` ("highest replayed sequence number"), `blkptr_t zh_log`, `zh_claim_blk_seq`, `zh_flags` and `zh_claim_lr_seq`. `zil_chain_t` holds `blkptr_t zc_next_blk` ("next block in chain"), `zc_nused` and `zio_eck_t zc_eck`. "The zio_eck_t contains a zec_cksum which for the intent log is the sequence number of this log block. A seq of 0 is invalid."
- [SF][S:zil.c] Each lwb pre-computes the next block's expected checksum, with the sequence number incremented (`bp->blk_cksum.zc_word[ZIL_ZC_SEQ]++`). "zil_read_log_block() accepts this lwb only if zc_next_blk has the next block's checksum verifier". `zil_check_log_chain`: "Checksum errors are ok as they indicate the end of the chain." The end of the log is therefore detected by a checksum/sequence mismatch, not by a stored length.
- [SF][S:zil.c] Ordering and acknowledgement (comment above `zil_commit`): "any lwb cannot be considered committed to stable storage, until its 'previous' lwb is also committed to stable storage." Also: "we *must not* deem an itx as being committed to stable storage, until *all* prior itxs have also been committed". Waiters are signalled "in the zio completion callback of the root zio for the flush commands that are sent to the vdevs upon completion of the lwb zio." Ordering rules: sync itxs keep their order relative to each other; async itxs keep their order only within the same object.
- [SF][S:zil.c] Writes too large to log inline use `dmu_sync()` blocks referenced from the log record. On claim: "If the block is not readable, don't claim it. This can happen in normal operation when a log block is written to disk before some of the dmu_sync() blocks it points to. In this case, the transaction cannot have been committed to anyone (we would have waited for all writes to be stable first), so it is semantically correct to declare this the end of the log."
- [SF][S:zil.c] Fallbacks: "If there was an error writing out the ZIL blocks that this thread is waiting on, then we fallback to relying on spa_sync() to write out the data". If that also fails because the pool is suspended, the function returns EIO, unless failmode makes it block. In that case: "Block until the pool returns. We assume that the data will make it out to disk in the end, and so return success."
- [SF][S:zil.c] With `sync=disabled`, `zil_commit` returns 0 immediately (`if (zilog->zl_sync == ZFS_SYNC_DISABLED) return (0);`). [D:zfsprops] The man page calls `disabled` "very dangerous as ZFS would be ignoring the synchronous transaction demands of applications such as databases or NFS."
- [SF][S:spa.c] At import, log blocks are claimed before new allocations: "Claim log blocks that haven't been committed yet. This must all happen in a single txg. ... Price of rollback is that we abandon the log." (`spa_ld_claim_log_blocks`, about line 5841.)
- [SF][S:zil.c] Replay is idempotent through sequence numbers. During replay, `zil_replaying()` records `zl_replayed_seq[txg & TXG_MASK] = zl_replaying_seq`. `zil_sync` persists that into `zh_replay_seq` in the same txg. Records with `lr->lrc_seq <= zh->zh_replay_seq` are skipped as "already replayed".
- [SF][P03] "The intent log is not necessary for on-disk consistency, only to recover uncommitted writes and provide synchronous semantics. Placing the intent log at the level of the ZPL allows us to record entries in the more compact form of 'create the file `foo' in the directory whose inode is 27' rather than 'set these blocks to these values.'"
- [SF][D:zfsprops] `sync=standard` "is the POSIX-specified behavior of ensuring all synchronous requests are written to stable storage and all devices are flushed to ensure data is not cached by device controllers".

## 5. Hierarchical integrity

### 5.1 Checksums in parents

- [SF][P03] Figure 4 caption: "ZFS stores checksums in parent indirect blocks; the root of the tree stores its checksum in itself." On WAFL: "WAFL uses a checksum file to hold checksums for all blocks, whereas ZFS's checksums are in the indirect blocks, making checksums self-validating and eliminating an extra block read."
- [SF][P03] The failure classes it is meant to catch: "misdirected reads, misdirected writes, and phantom writes", where "Phantom writes are when the disk reports that it wrote the block but didn't actually write it." Also: "Validation at the block interface level can only catch a subset of the causes of file system corruption."
- [SF][SPEC06] "Note: The computed checksum is always of the data, even if this is a gang block. Gang blocks (see above) and zilog blocks (see Chapter 7) are self checksumming."
- [SF][S:dmu.c] `dmu_write_policy`: "Metadata always gets checksummed." If the dataset's checksum is not marked metadata-capable (`ZCHECKSUM_FLAG_METADATA`), metadata falls back to `ZIO_CHECKSUM_FLETCHER_4`. Setting `checksum=off` therefore turns off checksums for user data only.
- [SF][S:zio_impl.h] Pipeline position: `ZIO_STAGE_WRITE_COMPRESS` → `ZIO_STAGE_ENCRYPT` → `ZIO_STAGE_CHECKSUM_GENERATE` on write, and `ZIO_STAGE_CHECKSUM_VERIFY` on read. The checksum covers the physical bytes after compression and encryption.

### 5.2 Algorithms and what they give

- [SF][S:zio_checksum.c] The `zio_checksum_table` entries are inherit, on, off, label (sha256, embedded), gang_header (sha256, embedded), zilog (fletcher2, embedded), fletcher2, fletcher4, sha256, zilog2 (fletcher4, embedded), noparity, sha512, skein, edonr and blake3. Only the cryptographic hashes carry `ZCHECKSUM_FLAG_DEDUP` and `ZCHECKSUM_FLAG_NOPWRITE`. Fletcher4 carries only `ZCHECKSUM_FLAG_METADATA`.
- [SF][S:zio_checksum.c] "In the SPA, everything is checksummed." Also: "we store the checksum *function* in eight bits of the bp." And: "When writing a block, we always checksum it with the latest-and-greatest checksum function of the appropriate strength."
- [SF][S:zio_checksum.c] Salted checksums: "To enable the use of less secure hash algorithms with dedup, we introduce the notion of salted checksums (MACs, really). A salted checksum is fed both a random 256-bit value (the salt) ... Thus even if an attacker knew of collision weaknesses in the hash algorithm, they won't be able to mount a known plaintext attack on the DDT".
- [SF][D:zfsprops] For `checksum`, the default `on` currently selects fletcher4, "but this may change in future releases". `dedup=verify` makes "ZFS ... do a byte-to-byte comparison in case of two blocks having the same signature". The default dedup checksum is sha256. Verify is "mandatory for the edonr algorithm." [S:zio.c] `zio_ddt_collision` performs `abd_cmp` of the candidate and stored data.
- [SF][D:checksums] "`on` is a short hand for `fletcher4` for non-deduped datasets and `sha256` for deduped datasets." The table marks fletcher4 as not OK for dedup/nopwrite and sha256 as OK.

### 5.3 Correction (self-healing) and redundancy

- [SF][P03] The paper demonstrates a mirror repairing itself: "The child disk passed the error up to the parent mirror vdev, which then reissued the read request to its second child. The checksums on the data returned by the second child were correct, so the mirror vdev returned the good data and also rewrote the bad copy of the data on the first child".
- [SF][D:checksums] "blocks that are detected as corrupt are automatically repaired if possible".
- [SF][S:vdev_raidz.c] RAID-Z supports single, double and triple parity: XOR for P, and a Reed–Solomon variant over GF(2^8) for Q and R. Each block is its own variable-width stripe. Reconstruction (`vdev_raidz_reconstruct_p/q/pq/general`) can try combinations of columns until the block checksum verifies ("when we perform the combinatorial reconstruction").
- [SF][S:dmu.c][D:zfsprops] Ditto blocks: `copies` (1–3) applies per dataset. `redundant_metadata=all|most|some|none` adds one copy for metadata. The `all` setting means "If a single on-disk block is corrupt, at worst a single block of user data (which is recordsize bytes long) can be lost." [S:dmu_objset.c] The MOS uses `os_copies = spa_max_replication(spa)`. [D:zfsprops] "Do _NOT_ create, for example a two-disk striped pool and set copies=2 on some datasets thinking you have setup redundancy for them. ... ZFS will not import a pool with a missing top-level vdev."
- [SF][Z10] Fault-injection results: "ZFS detects all corruptions due to the use of checksums." Also: "ZFS successfully detects all corruptions and recovers from them as long as one correct copy exists." And: "For user data, ZFS does not keep redundant copies and is unable to recover from corruptions" (in their single-disk configuration with default `copies=1`).

### 5.4 Authentication (native encryption)

- [SF][S:zio_crypt.c] The suite is AES-GCM or AES-CCM with 128/192/256-bit keys. "All authentication is currently done with SHA512-HMAC." The MAC "is a checksum that can not be reproduced by an attacker. We store the MAC in the second 128 bits of blk_cksum, leaving the first 128 bits for a truncated regular checksum of the ciphertext which can be used for scrubbing."
- [SF][S:zio_crypt.c] Above level 0: "Ideally, the cleanest solution would be to maintain a tree of authentication MACs going up the bp tree. However, this presents a problem for raw sends. ... Instead, for the indirect levels of the bp tree, we use a regular SHA512 of the MACs from the level below." Also: "At the objset level, we maintain 2 separate 256 bit MACs in the objset_phys_t. The first one is 'portable' and is the logical root of the MAC tree ... The second, is 'local' and is used as the root MAC for the user accounting objects".
- [SF][S:zio_crypt.c] Plaintext-but-authenticated parts: "Some object types, such as DMU_OT_MASTER_NODE cannot be encrypted because they contain some info that always needs to be readable. To prevent this data from being altered, we authenticate this data using SHA512-HMAC." The core of each `dnode_phys_t` stays plaintext "for scrubbing and claiming". The ZIL is handled specially, and "the ZIL is not protected at the objset level".
- [SF][D:zfs-load-key] "ZFS will not encrypt metadata related to the pool structure, including dataset and snapshot names, dataset hierarchy, properties, file size, file holes, and deduplication tables". Also: "for encrypted data the checksum is 128 bits of the user-chosen checksum and 128 bits of MAC from the encryption suite, which provides additional protection against maliciously altered data."
- [SF][S:zio_crypt.c] Encrypted dedup uses "an HMAC of the plaintext" to derive the IV and salt. "As a result of this mechanism, dedup will only work within a clone family". Key rotation happens after 400,000,000 blocks to bound the probability of a 96-bit IV collision.

## 6. Snapshots, clones, birth time, dead lists and send/receive

### 6.1 Birth-time rule on free

- [SF][S:dsl_dataset.c] `dsl_dataset_block_kill(ds, bp, tx, async)` (line 264) decides whether a block that a dataset no longer references is free or still owned by a snapshot. It does this with one comparison against the dataset's most recent snapshot:

```c
if (BP_GET_BIRTH(bp) > dsl_dataset_phys(ds)->ds_prev_snap_txg) {
	/* born after the last snapshot: free it (or enqueue on dp_free_bpobj) */
	...
} else {
	/* still referenced by a snapshot: put on this dataset's dead list */
	dsl_deadlist_insert(&ds->ds_deadlist, bp, B_FALSE, tx);
}
```

  Gang, dedup and possibly cloned (BRT) blocks are deferred to the pool's `dp_free_bpobj` rather than freed inline.
- [SF][S:dsl_deadlist.h][S:dsl_deadlist.c] A dead list is an AVL tree of `dsl_deadlist_entry_t { dle_mintxg; bpobj_t dle_bpobj; }`. `dsl_deadlist_insert` buckets a block by `BP_GET_BIRTH(bp)`, using the entry with the greatest `mintxg` not above the birth (`avl_nearest(..., AVL_BEFORE)`). The list is therefore partitioned by birth-time range, one sub-list per earlier snapshot interval. "Deadlists can only be modified from the syncing thread."

### 6.2 Snapshot deletion

- [SF][S:dsl_destroy.c] To destroy snapshot S with successor N (new deadlist format), the code does the following. (a) It adjusts the previous snapshot's unique space using `dsl_deadlist_space_range(&N->ds_deadlist, prev->ds_prev_snap_txg, S->ds_prev_snap_txg, ...)`. (b) It moves N's dead blocks born after S's previous snapshot to the pool free list: `dsl_deadlist_move_bpobj(&ds_next->ds_deadlist, &dp->dp_free_bpobj, dsl_dataset_phys(ds)->ds_prev_snap_txg, tx)`. These blocks were born after the previous snapshot and died before N, so S was their only owner. (c) It merges S's own deadlist into N's (`dsl_deadlist_merge`). The legacy callback `process_old_cb` encodes the same rule: blocks with birth `<= ds_prev_snap_txg` go back on a deadlist, and the others are `dsl_free_sync`'d.
- [SF][T19] Ahrens' BSDCan 2019 talk "How ZFS snapshots really work" calls snapshot deletion "the most performance-critical snapshot operation". (Only the abstract was verified. The slides were unreachable on the access date.)
- [SF][S:dsl_deadlist.c] Clones use livelists, which track blocks "born after the clone's creation". Each entry is marked FREE or ALLOC, so the clone can be deleted without traversing the tree. Livelists are disabled when "the shared space between the clone and its origin is so small that it doesn't make sense". `zfs_livelist_min_percent_shared = 75`.
- [SF][SPEC06] "Once a clone is created, the snapshot in which it originated can not be deleted unless the clone is also deleted."

### 6.3 Incremental traversal and send

- [SF][S:dmu_traverse.c] `traverse_dataset(ds, txg_start, ...)` prunes whole subtrees: `if (BP_IS_HOLE(bp) || get_birth_time(td, bp) <= td->td_min_txg)` skips the block. The comment reads: "We visit blocks born after (exclusive) td_min_txg."
- [SF][S:dmu_send.c] Incremental send skips blocks with `BP_GET_LOGICAL_BIRTH(bp) <= dscp->dsc_fromtxg`. The spill block of a dnode is skipped by the same test.
- [SF][D:zfs-send] An incremental stream goes "from the first snapshot (the incremental source)" and "The incremental source must be an earlier snapshot in the destination's history". Bookmarks can serve as incremental sources. `-w/--raw`: "For encrypted datasets, send data exactly as it exists on disk. This allows backups to be taken even if encryption keys are not currently loaded."
- [SF][S:spa.h] Hole birth: for holes "that were written to at some point (i.e. were punched after having been filled)", birth times are kept. This lets incremental traversal detect punched holes (`td_hole_birth_enabled_txg` in `dmu_traverse.c`).

### 6.4 Space maps and metaslabs

- [SF][S:metaslab_impl.h] Each metaslab keeps in-core range trees: `ms_allocatable` (free and eligible), `ms_allocating` (per txg), `ms_freeing`, `ms_freed` and `ms_defer[TXG_DEFER_SIZE]`. "These trees allow us to process all allocations and frees in syncing context where it is safe to update the on-disk space maps."
- [SF][S:space_map.h] A space map is an on-disk object holding a log of alloc/free entries over a region. One- and two-word entry formats are defined. "These members may only be updated in syncing context." "the space_map may not be accessed concurrently; consumers must provide external locking if required."

## 7. The ZIO pipeline (summary)

- [SF][S:zio_impl.h] "The ZFS I/O pipeline is comprised of various stages which are defined in the zio_stage enum below. The individual stages are used to construct these basic I/O operations: Read, Write, Free, Claim, Flush and Trim." The stages, in bit order, are: OPEN, READ_BP_INIT, WRITE_BP_INIT, FREE_BP_INIT, ISSUE_ASYNC, WRITE_COMPRESS, ENCRYPT, CHECKSUM_GENERATE, NOP_WRITE, DDT_READ_START, DDT_READ_DONE, DDT_WRITE, DDT_FREE, BRT_FREE, GANG_ASSEMBLE, GANG_ISSUE, DVA_THROTTLE, DVA_ALLOCATE, DVA_FREE, DVA_CLAIM, READY, VDEV_IO_START, VDEV_IO_DONE, VDEV_IO_ASSESS, CHECKSUM_VERIFY, DIO_CHECKSUM_VERIFY and DONE.
- [SF][S:zio_impl.h] "The interlock pipeline ... does not perform any I/O and is used to coordinate the dependencies between I/Os that are being issued (i.e. the parent/child relationship)." NOP write "will compare the checksums of the current data on-disk (level-0 blocks only) and the data that is currently being written. If the checksum values are identical then the pipeline is converted to an interlock pipeline skipping block allocation". NOP write requires a cryptographic checksum. "Encryption is mutually exclusive with nopwrite".
- [SF][S:zil.c] Parent/child zio dependencies enforce ZIL block ordering: "The 'previous' lwb is a child of the 'current' lwb (leveraging the zio parent-child dependency graph)".

## 8. Hardware and environment assumptions (documented)

- [SF][D:hw] "ZFS only expects storage to protect flushed data." Also: "Protection of unflushed data is irrelevant and therefore not a requirement." And: "Adequate power loss protection means that the drive must protect both its own internal metadata and all flushed data."
- [SF][S:vdev_label.c] Single-sector overwrite atomicity is assumed ("even though it is required to - i.e. we should see either the old or the new uberblock"). Correctness also depends on cache flushes completing before the uberblock write (section 4.2).
- [SF][D:hw] "No technique used in ZFS (or any other filesystem) is capable of protecting against bit flips." Also: "If the bit flip occurs before ZFS' checksum calculation, ZFS will not realize that the data is corrupt."
- [SF][D:hw] "Hardware RAID controllers should not be used with ZFS." Also: "Hardware RAID will limit opportunities for ZFS to perform self healing on checksum failures."
- [SF][Z10] "ZFS is less resilient to memory corruption, which can lead to corrupt data being returned to applications or system crashes." Also: "Our fault injection experiments indicate that ZFS has no precautions for memory corruptions: bad data blocks are returned to the user or written to disk, file system operations fail, and many times the whole system crashes." In the other direction: "an active storage pool is likely to tolerate more serious disk corruptions than an inactive one" (in-memory copies of metadata get rewritten at the next txg).

## 9. Known limitations and failure modes (documented)

| Limitation | Source |
|---|---|
| Memory corruption before checksumming or while cached goes undetected; bad data can be written or returned | [D:hw], [Z10] |
| Requires honest flush semantics and sector-atomic uberblock writes. Firmware that drops flushes breaks the ordering argument | [D:hw], [S:vdev_label.c] |
| `sync=disabled` silently drops synchronous guarantees | [D:zfsprops], [S:zil.c] |
| Durability without the ZIL is per-txg (default timeout 5 s); asynchronous writes in the open/quiescing/syncing txgs are lost on crash | [P03], [S:txg.c] |
| Rewind import (`-F`) discards recent txgs "irretrievably". `-X` may yield an inconsistent pool. Claiming during rewind abandons the ZIL ("Price of rollback is that we abandon the log"), so acknowledged fsyncs can be lost | [D:zpool-import], [S:spa.c] |
| Safe rewind depth is bounded by `TXG_DEFER_SIZE` (2 txgs) | [S:metaslab_impl.h] |
| A missing top-level vdev prevents import. `copies` is not a substitute for vdev redundancy | [D:zfsprops] |
| Without redundancy, user-data corruption is detected but not corrected | [Z10], [D:checksums] |
| Default fletcher4 is non-cryptographic: it detects accidental corruption, not adversarial substitution. Dedup and nopwrite need cryptographic hashes or verify | [S:zio_checksum.c], [D:zfsprops] |
| Encryption leaves pool structure, names, properties, sizes, holes and DDT unencrypted. Indirect levels use SHA512-of-MACs (not keyed), with the root MAC in the objset. The ZIL is outside objset-level MAC protection | [D:zfs-load-key], [S:zio_crypt.c] |
| Encrypted blocks have at most 2 DVAs (copies=3 not allowed) | [S:spa.h], [D:zfsprops] |
| Catastrophic device loss suspends the pool (`failmode=wait` by default). `continue` returns EIO to writes | [D:zpoolprops], [S:spa.c] |
| Copy-on-write "may cause nonintuitive out-of-space errors when the disk is nearly full" | [P03] |
| Dedup: "Unless necessary, deduplication should not be enabled on a system." | [D:zfsprops] |
| Transactions are single-objset. There is no DMU-level isolation or rollback after assign. Callers must lock | [S:dmu_tx.c], [S:dmu.h], [S:zfs_vnops.c] |
| Raw and redacted sends cannot be combined | [D:zfs-send] |

---

# Part II: Analysis

## 10. Fundamental abstractions vs implementation mechanisms

- [IA] **Fundamental (the guarantees depend on them):**
  1. *A content-verified pointer.* `blkptr_t` binds location (DVA), interpretation (type, level, compression, sizes), provenance (birth txg) and verification (checksum) into one parent-held value. Integrity, structural sharing, incremental send and snapshot accounting all read this one record.
  2. *An immutable tree with a single mutable root slot.* Everything except labels and uberblocks is write-once until freed. The whole state is a function of one root pointer.
  3. *A totally ordered version counter (txg)* that is stamped into every block at birth and into the root. It serves as the commit order, the snapshot boundary and the "changed since" predicate.
  4. *Publication by root replacement after a durability barrier.* The order is flush data, then write root, then flush. Recovery is "the maximal verified root".
  5. *An object abstraction* (objset × object number → byte-addressed, sparse, typed container with a bonus area). It sits between the tree and any semantic layer.
- [IA] **Mechanisms (replaceable without changing the guarantees):** metaslabs and space maps (any allocator that defers reuse would do), the RAID-Z/mirror/dRAID geometries, compression algorithms, the ARC, the ZIO stage layout, ZAP hashing, SA layouts, gang blocks, the specific uberblock ring size, MMP, livelists, and the BRT/DDT.
- [IA] **Hybrid:** the ZIL is a mechanism for latency, but it is semantically essential to the fsync contract. It is a second durability path with its own commit rule (a chained, sequence-checksummed log), separate from the txg path. Dead lists are an optimisation. Birth-time comparison is the fundamental rule, and dead lists make it cheap.

## 11. Separation of concerns: identity, structure, representation, storage

| Concern | ZFS realisation | Notes |
|---|---|---|
| Logical identity | (pool guid, dataset `ds_guid`, object number, [ZPL gen]) | [IA] Object numbers are reused, so identity across time needs the generation number. That is a ZPL patch, not a DMU guarantee. `ds_guid` is stable across send/receive. |
| Structural semantics | DMU object type + ZAP/SA/ZPL conventions | [IA] Types are 8-bit tags in the dnode and bp, and their meaning lives in code. Nothing on disk constrains a ZAP to be a valid directory tree, so invariants such as link counts and directory acyclicity are the ZPL's job inside transactions. |
| Physical representation | Indirect-block tree, LSIZE/PSIZE, compression, encryption, embedded BPs, gang blocks | [IA] Logical size and checksum-of-physical are separated. Dedup and nopwrite compare physical checksums. |
| Durable storage | DVAs on vdevs, labels, uberblock rings, space maps | [IA] DVAs are physical addresses inside the pointer. Device removal therefore needs an indirection layer (remap, `ds_remap_deadlist`), and physical birth can differ from logical birth. This is the price of not separating logical block identity from physical location. |

- [IA] ZFS merges identity and location at the block level: a block "is" its DVA. Content addressing is optional (dedup) and secondary. A different design point, used by content-addressed stores, makes the checksum the identity. ZFS rejected that for performance, and because birth time, not the hash, drives snapshot logic.
- [IA] The DMU is strongly independent of filesystem semantics. The ZPL, ZVOL, Lustre (via commit callbacks) and the DSL's own MOS objects all use the same object/transaction interface. This is the strongest evidence that the object layer is a genuine foundation and not an accident of the filesystem.

## 12. What is essential to ZFS's guarantees (informal arguments)

- [IA] **Crash consistency** follows from three premises: (P1) COW, so no live block is overwritten; (P2) a flush barrier before the root write; (P3) an atomic, self-verifying root selected by maximum txg. Given these, every verified root names a tree whose blocks were all durable before the root was written. Deferred frees (`TXG_DEFER_SIZE`) extend this to "the last *k* roots remain valid", which is what makes rewind possible. Drop P2 (lying caches) or P3 (non-atomic sectors with no embedded checksum) and the argument fails. The source comments make exactly these assumptions.
- [IA] **Integrity (detection)** follows by induction from the root. The root is self-checksummed and verified against its offset. Every other block is verified by a checksum held in an already-verified parent. A misdirected or phantom write therefore produces a mismatch at the parent. The induction covers only bytes that went through `CHECKSUM_GENERATE` after the in-memory state was correct. It says nothing about corruption that happened before checksumming [Z10][D:hw].
- [IA] **Integrity (authentication)** needs keyed MACs. With fletcher4 or plain SHA-256, an attacker with disk write access can rewrite a whole path to the root consistently. Only the encryption MAC tree (keyed at L0, hashed above, root MAC in the objset) resists this, and only for encrypted datasets and their authenticated objects. Pool-level metadata (MOS, labels, uberblocks) is not keyed.
- [IA] **Snapshots** need (a) immutability of shared blocks, guaranteed by COW, and (b) a monotone birth stamp in the pointer. Freeing then becomes a local decision, birth > last-snapshot txg, with no reference counts. This works because snapshots of a dataset form a linear chain in txg order. Clones break linearity, which is why they need origin txgs, livelists and the "cannot delete origin" rule.
- [IA] **Synchronous durability** needs a commit path shorter than a txg. The ZIL provides it with its own atomicity unit (a log block validated by a chained, sequence-carrying checksum) and an ordering rule (an itx is acknowledged only after all previous lwbs are flushed). Replay is made idempotent by persisting `zh_replay_seq` in the same txg as the replayed effect.
- [IA] **The transaction model is "atomic grouping without isolation".** All changes in a txg become durable together, and a single `dmu_tx`'s changes are never split across txgs. Concurrency control, invariant enforcement and rollback are all left to the consumer. This is a deliberate minimality, and it is the same split FoundationDB makes in the other direction (it gives isolation, but no structure).

## 13. Hypotheses for Quintessence

- [H] A minimal persistent foundation can be stated as: (i) an immutable, content-verified DAG of typed nodes; (ii) a monotone version counter stamped on node creation; (iii) one atomically replaceable root slot, behind a durability barrier, with recovery defined as the maximal verified root; (iv) deferred reuse for *k* versions. ZFS is an existence proof that (i)–(iv) support filesystem, block device, DSL metadata and replication layers.
- [H] The birth-stamp rule (free iff birth > prev-snapshot version) generalises to any linear chain of immutable versions over a shared DAG. It could be proved once, for example in Lean, as: "a block is reachable from snapshot S_i iff birth ≤ txg(S_i) and it is on S_i's tree". Dead-list partitioning by birth interval would then be a derived index, not a primitive.
- [H] Object identity should be stable and non-reused (or versioned) in the foundation itself. ZFS's reuse of object numbers, patched with ZPL generation numbers, suggests that reuse leaks into every consumer that exports handles.
- [H] Separating the content-verification pointer from physical location (logical block id → DVA indirection) would remove the remap/physical-birth complexity. It would cost an extra lookup, which ZFS deliberately avoided.
- [H] The two durability paths (txg tree commit and intent log) could be unified as two instances of one abstraction: "append-only verified chain, publish by root/tail, recover by maximal verified prefix". The uberblock ring and the ZIL chain have the same shape.

## 14. Unresolved questions

- [UQ] Can isolation (serializable transactions across objects) be added to a ZFS-style COW tree without giving up "consistency implemented exactly once"? Or does it have to live in a layer above, as with the ZPL's range locks?
- [UQ] What is the minimal hardware contract? ZFS needs flush ordering plus single-sector atomicity. Could per-slot embedded checksums with a monotone counter remove the atomicity requirement, so that a torn uberblock is simply invalid and the previous slot wins? ZFS's design appears to do this already, except in the RAID-Z expansion same-slot case.
- [UQ] Can authentication (keyed MAC tree to the root) be made a foundation property, not a per-dataset option, while keeping raw replication? ZFS's compromise (SHA512-of-MACs above L0) was driven by raw send.
- [UQ] How should a foundation express cross-object-set atomic operations? ZFS handles them with synctasks in syncing context under a global config lock, which is outside the normal transaction API.
- [UQ] Is the 8-bit type tag in pointers (with code-defined semantics) enough for "accommodating future data structures"? Or do we need self-describing schemas in the tree, as ZFS partially has with `DMU_OTN_*` "new-style" types that encode byteswap, metadata and encryption flags?
- [UQ] What exact refinement relation connects the ZPL's POSIX state to the DMU object state? Bonwick et al. assert consistency "as long as the ZPL groups related changes into transactions correctly". Nothing in ZFS checks that premise.

---

## 15. References (accessed 2026-12-10)

Source files are cited as `[S:<file>]`. They resolve to `https://github.com/openzfs/zfs/blob/f8d02e59dc5aad5c4fb5f6df5f13a5647822b621/<path>`.

| Tag | Source | URL | Status |
|---|---|---|---|
| S:spa.h | `include/sys/spa.h` (blkptr_t, dva_t, layout comments, BP_SPANB, holes) | https://github.com/openzfs/zfs/blob/f8d02e59dc5aad5c4fb5f6df5f13a5647822b621/include/sys/spa.h | VERIFIED (raw file read) |
| S:dnode.h | `include/sys/dnode.h` (dnode_phys_t, DNODE_SHIFT, DN_MAX_OBJECT_SHIFT) | …/include/sys/dnode.h | VERIFIED |
| S:dmu.h | `include/sys/dmu.h` (DMU API and comments, dmu_tx_flag_t, DMU_MAX_ACCESS) | …/include/sys/dmu.h | VERIFIED |
| S:dmu_objset.h | `include/sys/dmu_objset.h` (objset_phys_t) | …/include/sys/dmu_objset.h | VERIFIED |
| S:uberblock_impl.h | `include/sys/uberblock_impl.h` (struct uberblock, UBERBLOCK_MAGIC) | …/include/sys/uberblock_impl.h | VERIFIED |
| S:vdev_impl.h | `include/sys/vdev_impl.h` (label layout, VDEV_LABELS) | …/include/sys/vdev_impl.h | VERIFIED |
| S:zil.h | `include/sys/zil.h` (zil_header_t, zil_chain_t) | …/include/sys/zil.h | VERIFIED |
| S:zio_impl.h | `include/sys/zio_impl.h` (pipeline comment, enum zio_stage) | …/include/sys/zio_impl.h | VERIFIED |
| S:txg.h | `include/sys/txg.h` (TXG_CONCURRENT_STATES, TXG_DEFER_SIZE) | …/include/sys/txg.h | VERIFIED |
| S:metaslab_impl.h | `include/sys/metaslab_impl.h` (range trees, deferred frees) | …/include/sys/metaslab_impl.h | VERIFIED |
| S:space_map.h | `include/sys/space_map.h` | …/include/sys/space_map.h | VERIFIED |
| S:dsl_dataset.h | `include/sys/dsl_dataset.h` (dsl_dataset_phys_t) | …/include/sys/dsl_dataset.h | VERIFIED |
| S:dsl_deadlist.h | `include/sys/dsl_deadlist.h` (dsl_deadlist_entry_t) | …/include/sys/dsl_deadlist.h | VERIFIED |
| S:zfs_znode.h | `include/sys/zfs_znode.h` (MASTER_NODE_OBJ, dirent encoding, SA_ZPL_GEN) | …/include/sys/zfs_znode.h | VERIFIED |
| S:zvol.h | `include/sys/zvol.h` (ZVOL_OBJ, ZVOL_ZAP_OBJ) | …/include/sys/zvol.h | VERIFIED |
| S:txg.c | `module/zfs/txg.c` (TXG block comment, zfs_txg_timeout) | …/module/zfs/txg.c | VERIFIED |
| S:dmu_tx.c | `module/zfs/dmu_tx.c` (dmu_tx_create, holds, dmu_tx_assign comment, objset assertion l.736) | …/module/zfs/dmu_tx.c | VERIFIED |
| S:dmu.c | `module/zfs/dmu.c` (dmu_write_policy, ditto/redundant_metadata) | …/module/zfs/dmu.c | VERIFIED |
| S:dmu_object.c | `module/zfs/dmu_object.c` (allocation, reuse comment) | …/module/zfs/dmu_object.c | VERIFIED |
| S:dmu_objset.c | `module/zfs/dmu_objset.c` (MOS write policy) | …/module/zfs/dmu_objset.c | VERIFIED |
| S:vdev_label.c | `module/zfs/vdev_label.c` (label comment, vdev_config_sync, uberblock compare/load, slot choice) | …/module/zfs/vdev_label.c | VERIFIED |
| S:uberblock.c | `module/zfs/uberblock.c` (uberblock_verify) | …/module/zfs/uberblock.c | VERIFIED |
| S:spa.c | `module/zfs/spa.c` (spa_sync_rewrite_vdev_config, spa_load_retry/best, log claim) | …/module/zfs/spa.c | VERIFIED |
| S:zil.c | `module/zfs/zil.c` (ZIL design comment, zil_commit, claim, replay) | …/module/zfs/zil.c | VERIFIED |
| S:zio.c | `module/zfs/zio.c` (zio_ddt_collision) | …/module/zfs/zio.c | VERIFIED |
| S:zio_checksum.c | `module/zfs/zio_checksum.c` (checksum table, salted checksums, label/gang verifiers) | …/module/zfs/zio_checksum.c | VERIFIED |
| S:zio_crypt.c | `module/zfs/zio_crypt.c` (encryption/authentication design comment) | …/module/zfs/zio_crypt.c | VERIFIED |
| S:vdev_raidz.c | `module/zfs/vdev_raidz.c` (parity math, reconstruction) | …/module/zfs/vdev_raidz.c | VERIFIED |
| S:dsl_dataset.c | `module/zfs/dsl_dataset.c` (dsl_dataset_block_kill) | …/module/zfs/dsl_dataset.c | VERIFIED |
| S:dsl_deadlist.c | `module/zfs/dsl_deadlist.c` (concurrency, livelists, insert) | …/module/zfs/dsl_deadlist.c | VERIFIED |
| S:dsl_destroy.c | `module/zfs/dsl_destroy.c` (snapshot destroy deadlist processing) | …/module/zfs/dsl_destroy.c | VERIFIED |
| S:dsl_synctask.c | `module/zfs/dsl_synctask.c` | …/module/zfs/dsl_synctask.c | VERIFIED |
| S:dmu_traverse.c | `module/zfs/dmu_traverse.c` (birth-time pruning) | …/module/zfs/dmu_traverse.c | VERIFIED |
| S:dmu_send.c | `module/zfs/dmu_send.c` (fromtxg skip) | …/module/zfs/dmu_send.c | VERIFIED |
| S:zfs_vnops.c | `module/zfs/zfs_vnops.c` (write path, range locks, zil_commit) | …/module/zfs/zfs_vnops.c | VERIFIED |
| S:zvol.c | `module/zfs/zvol.c` | …/module/zfs/zvol.c | VERIFIED |
| S:zfs_vfsops.c (Linux) | `module/os/linux/zfs/zfs_vfsops.c` (fid generation check) | …/module/os/linux/zfs/zfs_vfsops.c | VERIFIED (grep of fetched file) |
| P03 | J. Bonwick, M. Ahrens, V. Henson, M. Maybee, M. Shellenbaum. "The Zettabyte File System." 2003. | https://web.mit.edu/6.033/www/papers/zfs.pdf | VERIFIED (full text read). Venue: the MIT 6.033 recitation page (https://web.mit.edu/6.033/www/recitations/17-zfs.shtml) says "published in the Usenix Symposium on File and Storage Technologies in 2003"; listing in FAST '03 proceedings UNVERIFIED. The URL web.mit.edu/6.1800/www/papers/zfs.pdf returned 404. |
| SPEC06 | Sun Microsystems. "ZFS On-Disk Specification, Draft." ©2006. | https://people.cs.umass.edu/~liberato/courses/2020-spring-compsci590k/files/ondiskformat0822.pdf (mirror; also https://people.freebsd.org/~markj/Zfs_ondiskformat.pdf) | VERIFIED (full text of UMass mirror read; no Sun-hosted original located). Exact month (August 2006) UNVERIFIED. |
| Z10 | Y. Zhang, A. Rajimwale, A. C. Arpaci-Dusseau, R. H. Arpaci-Dusseau. "End-to-end Data Integrity for File Systems: A ZFS Case Study." USENIX FAST 2010. | https://www.usenix.org/legacy/event/fast10/tech/full_papers/zhang.pdf | VERIFIED (full text read) |
| T19 | M. Ahrens. "How ZFS snapshots really work (And why they perform well (usually))." BSDCan 2019, 17 May 2019. | https://www.bsdcan.org/2019/schedule/events/1073.en.html | VERIFIED (abstract only). Slides at papers.freebsd.org returned HTTP 502; slide content UNVERIFIED and not relied on. |
| D:hw | OpenZFS docs: Hardware (Performance and Tuning) | https://openzfs.github.io/openzfs-docs/Performance%20and%20Tuning/Hardware.html | VERIFIED |
| D:checksums | OpenZFS docs: Checksums and Their Use in ZFS | https://openzfs.readthedocs.io/en/latest/Basic%20Concepts/Checksums.html (also https://openzfs.github.io/openzfs-docs/Basic%20Concepts/Checksums.html, redirect) | VERIFIED |
| D:zfsprops | zfsprops(7), OpenZFS master man pages (sync, logbias, copies, redundant_metadata, checksum, dedup, encryption) | https://openzfs.github.io/openzfs-docs/man/master/7/zfsprops.7.html | VERIFIED |
| D:zfs-load-key | zfs-load-key(8), Encryption section | https://openzfs.github.io/openzfs-docs/man/master/8/zfs-load-key.8.html | VERIFIED |
| D:zpoolprops | zpoolprops(7), failmode | https://openzfs.github.io/openzfs-docs/man/master/7/zpoolprops.7.html | VERIFIED |
| D:zpool-import | zpool-import(8), -F/-X/-T | https://openzfs.github.io/openzfs-docs/man/master/8/zpool-import.8.html | VERIFIED |
| D:zfs-snapshot | zfs-snapshot(8) | https://openzfs.github.io/openzfs-docs/man/master/8/zfs-snapshot.8.html | VERIFIED |
| D:zfs-send | zfs-send(8) | https://openzfs.github.io/openzfs-docs/man/master/8/zfs-send.8.html | VERIFIED |
| — | A. Kadav, A. Rajimwale. "Reliability Analysis of ZFS." UW-Madison course report. | https://pages.cs.wisc.edu/~kadav/software/zfs-analysis/zfsrel.pdf | Fetched; not relied on (superseded by Z10) |
| — | M. Ahrens, "OpenZFS novel algorithms: snapshots, space allocation, RAID-Z" (2017 lecture slides, SlideShare) | https://www.slideshare.net/MatthewAhrens/openzfs-novel-algorithms-snapshots-space-allocation-raidz-matt-ahrens | UNVERIFIED (seen only in search results; not relied on) |
| — | J. Bonwick blog posts (e.g. on RAID-Z, ZFS end-to-end integrity) | — | UNVERIFIED (not fetched; not relied on) |

Notes on verification: OpenZFS source was fetched from `raw.githubusercontent.com` at the pinned commit (the master head reported by the GitHub API on the access date). Quotations were checked against the fetched text. Line numbers are approximate pointers for that commit. Paper text was extracted with `pdftotext`. Hyphenation and ligatures were normalised, and the 2003 paper's "2^64" is rendered from "264" in the extraction. Man-page quotes come from the rendered `master` pages and may differ from release-branch pages.
