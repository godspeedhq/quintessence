"""Verify that validation/PROTOCOL.md == HEAD's PROTOCOL.md with every item of
validation/amendments/P2.md applied, parsed from P2.md's quoted blocks.
Usage: python verify_p2.py <repo root>"""
import re, subprocess, sys

root = sys.argv[1] if len(sys.argv) > 1 else '.'
base = subprocess.run(['git', '-C', root, 'show', 'c104d33:validation/PROTOCOL.md'],
                      capture_output=True, check=True).stdout.decode('utf-8')
p2 = open(root + '/validation/amendments/P2.md', encoding='utf-8', newline='').read()
work = subprocess.run(['git', '-C', root, 'show', '2057b6c:validation/PROTOCOL.md'], capture_output=True, text=True, encoding='utf-8').stdout
base_lines = base.split('\n')

def fences(s):
    """Return list of (start offset, content) for ``` fenced blocks."""
    return [(m.start(), m.group(1)) for m in re.finditer(r'^```\n(.*?)^```$', s, re.M | re.S)]

# split P2.md into item sections "## P2-k."
secs = re.split(r'^(?=## P2-\d\. )', p2, flags=re.M)[1:]
items = []
for s in secs:
    s = re.split(r'^## (?!P2-)', s, flags=re.M)[0]  # cut trailing non-item sections
    name = re.match(r'## (P2-\d)\.', s).group(1)
    fs = fences(s)
    if '- **Replace**' in s:
        old = [c for o, c in fs if o > s.index('- **Replace**')][0]
        new = [c for o, c in fs if o > s.index('- **with:**')][0]
        items.append((name, 'replace', old, new, None, None))
    else:
        where = re.search(r'^- \*\*Where:\*\*(.*)$', s, re.M).group(1)
        m = re.search(r'after line (\d+) \("(.+?)"\)', where)
        line_no, anchor = int(m.group(1)), m.group(2)
        ins_pos = s.index('- **Insert')
        label = s[ins_pos:s.index('\n', ins_pos)]
        blank = 'preceded by a blank line' in label
        block = [c for o, c in fs if o > ins_pos][0]
        assert base_lines[line_no - 1].strip() == anchor, (name, line_no, base_lines[line_no - 1])
        items.append((name, 'insert', anchor, block, line_no, blank))

print(f'parsed {len(items)} items from P2.md:', ', '.join(f'{n} ({k})' for n, k, *_ in items))
assert [n for n, *_ in items] == [f'P2-{i}' for i in range(9)], 'expected items P2-0..P2-8'

out = base
for name, kind, a, b, line_no, blank in sorted(items, key=lambda x: -(x[4] or 0)):
    if kind == 'replace':
        assert out.count(a) == 1, (name, 'old text not unique/absent', out.count(a))
        out = out.replace(a, b)
    else:
        ls = out.split('\n')
        hits = [i for i, l in enumerate(ls) if l.strip() == a]
        assert len(hits) == 1, (name, 'anchor not unique', hits)
        i = hits[0] + 1
        ls[i:i] = ([''] if blank else []) + b.rstrip('\n').split('\n')
        out = '\n'.join(ls)
    print(f'  applied {name}: {kind}' + (f' after HEAD line {line_no}' + (' (+blank line)' if blank else '') if kind == 'insert' else ''))

assert out.encode('utf-8') == work.encode('utf-8'), 'MISMATCH between applied P2 and working PROTOCOL.md'
print(f'OK: HEAD PROTOCOL ({len(base_lines)-1} lines) + P2 == working PROTOCOL.md byte for byte '
      f'({len(work.encode("utf-8"))} bytes, {work.count(chr(10))} lines)')
for fname, txt in [('validation/PROTOCOL.md', work), ('validation/amendments/P2.md', p2)]:
    for bad in ('OPEN-', '‹'):
        assert bad not in txt, (fname, bad)
    print(f'OK: no "OPEN-" or "‹" in {fname}')
