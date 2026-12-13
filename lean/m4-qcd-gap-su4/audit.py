from pathlib import Path
import re
names = []
for p in sorted(Path('Sun').glob('*.lean')):
    ns = []
    for line in p.read_text().splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        elif line.startswith('end '):
            ns.pop()
        elif m := re.match(r'^theorem (\S+)',line):
            names.append('.'.join([*ns,m[1]]))
Path('Audit.lean').write_text('import Sun\n'+''.join(f'#print axioms {n}\n' for n in names))
print(len(names))
