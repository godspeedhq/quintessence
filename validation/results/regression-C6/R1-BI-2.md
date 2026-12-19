# R1-BI-2: Bisimulation-canonical store BC(L), regression on C-6 v1

| Item | Value |
|---|---|
| Kind | **Regression re-run** (PROTOCOL Stage E; `validation/regression/README.md`). The case is disclosed, so this is **not** independent validation |
| Frozen version | C-6 v1, `foundations/frozen/C-6-v1/C-6.md`, tag `freeze/C-6-v1`; SHA-256 `4ab39b3e4c6fe7e2524e06275e78516753c9cc3a9529ae86ad6474e51005c278` (re-hashed for this result). It incorporates frozen C-5.6 v1 and C-4.12 v1 by reference (§0.0). Not modified |
| Pre-registration | `validation/regression/C-6/PREDICTION.md` (commit 1369940). Not modified |
| Baseline | `validation/results/regression-C5/R1-BI-2.md`; unchanged by F-028 (D-4 accepts the term-graph presentation): **Accommodated (informal)** |
| **C-6 verdict** | **Accommodated (informal), unchanged** |
| PREDICTION row | §4.9.3 blanket row (BI-2) |
| Prediction | **hit** |
| Lean | none (no affected part needs a kernel check) |

**Labels.** [Text] read from a cited file · [IA] informal argument · [as reported] another file's claim, not re-run · [Hyp] prediction.

## 1. Which C-6 changes touch the case

C-6 changes only the base clauses listed in its §0.0 table: FS-0 (declared boundaries), FS-12.1 (run length), FS-12.5 (newly live output blocks), FS-12.6/FS-12.9 (`probe_𝔅`, χ stated, induced step), FS-12.12, FS-16.1/3/4/5/6/7 (failure model), §7 and §8 [Text, C-6 §0.0]. Β₆ = Β₅ and E₆ = E₅: Δ-A1 (`div`/`mod`), K1 (semi-naive IFP), K4 (ordered index), K5, A2 (`iser`) and the volatile class are **ledger items, not part of C-6** [Text, §0.2, §0.3, A3, A8]. Check against this case:
- **FS-0** lists boundaries "by design"; it removes no C-5.6 mechanism, so it can only re-label a limitation the baseline already records [Text, A10].
- **FS-12.1** requires a reference to give exactly one step charge per induced step. The baseline's references are classical per-operation algorithms, one step per operation [IA].
- **FS-12.5 (Fix 96)** drops from `wlive_R` only blocks that become live solely to hold R's canonical output [Text, A14]. No A6-w or grade argument of this case rests on such blocks [IA; see §2].
- **FS-12.6/12.9 `probe_𝔅`** applies only to templates that declare device heads `𝔅`; this case states no device-I/O bound [IA].
- **χ stated (Δ-K3)**: the baseline's grades are stated at χ = coop (or carry no grade claim), so the rule changes no reading [Text].
- **Induced step (Fix 98)** agrees with the old reading for every template meeting A2's τ-clause, which every accommodation requires [Text, A19].
- **FS-16 (Δ-P1..P6)**: the case makes no persistence or crash claim through FS-16 [IA; see §2 for any exception].

## 2. Case-specific check

Rests on `Seq` arguments (R-ARG), the IFP `sat` observer over a term-graph argument (U-3, accepted by F-028 D-4), and a polynomial grade from the naive IFP row [Text, R1-BI-2 §1–§2]. C-6 keeps R-ARG, IFP and the IFP cost row (K1 in the ledger); FS-0's B2 concerns **function-valued** arguments, not term-graph presentations of flat collections [Text, A10]. No C-6 change touches it.

## 3. Verdict

**Accommodated (informal), unchanged.** Blanket row: hit. **Regression: none.**
