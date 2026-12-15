import re
raw = open(r'L:\Erdos 142\04_Research_Campaigns\10_HighStrangeness_Frontier\03_post_szekeres_echo\scripts\fixpoint_tables.txt', encoding='utf-8').read()
blocks = re.findall(r'\("([a-z0-9_]+)",\s*(\[[\s\S]*?\])\)', raw)
assert len(blocks) == 6, f'Expected 6 blocks, got {len(blocks)}'
out = [
    '-- SPDX-License-Identifier: Apache-2.0',
    'module',
    '',
    'public import PostSzekeres.BoundaryEcho',
    '',
    'set_option autoImplicit false',
    '',
    'namespace PostSzekeres',
    '',
]
for name, lst in blocks:
    out.append(f'@[expose] public def {name} : List (Sig × Nat) :=')
    out.append('  ' + ' '.join(lst.split()))
    out.append('')
out.append('end PostSzekeres')
p = r'L:\Erdos 142\04_Research_Campaigns\10_HighStrangeness_Frontier\03_post_szekeres_echo\PostSzekeres\FixpointTables.lean'
open(p, 'w', encoding='utf-8').write('\n'.join(out) + '\n')
print('Wrote FixpointTables.lean:', [(n, len(l)) for n, l in blocks])
