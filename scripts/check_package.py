"""Check the standalone source closure and dependency pins without invoking Lean."""
from pathlib import Path
import importlib.util
import json
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('lecam_audit', ROOT / 'scripts/check_certified_lecam.py')
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)
modules = {'OptimalQuadrature.' + name for name in audit.MODULES}
assert len(modules) == len(audit.MODULES), 'Duplicate audit module'
seen = set()


def visit(name):
    if name in seen:
        return
    path = ROOT / (name.replace('.', '/') + '.lean')
    assert path.is_file(), f'Missing local source: {name}'
    seen.add(name)
    for match in re.finditer(r'^import\s+([^\n]+)', path.read_text(), re.MULTILINE):
        for dependency in match[1].split():
            if dependency.startswith(('Mathlib', 'Lean', 'Std', 'Init')):
                continue
            assert dependency in modules, f'Unaudited local dependency: {dependency}'
            visit(dependency)


visit('CertifiedLeCam')
for name in modules:
    visit(name)
assert seen == modules | {'CertifiedLeCam'}
actual = {'OptimalQuadrature.' + p.stem for p in (ROOT / 'OptimalQuadrature').glob('*.lean')}
assert actual - {'OptimalQuadrature.CertifiedLeCamAudit'} == modules, 'Unexpected or missing proof module'
config = tomllib.loads((ROOT / 'lakefile.toml').read_text())
manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
assert config['name'] == manifest['name']
mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
assert config['require'][0]['rev'] == mathlib['rev'] == mathlib['inputRev']
assert mathlib['rev'] == '5450b53e5ddc75d46418fabb605edbf36bd0beb6'
print(f'PASS: {len(modules)} audited local modules; complete source closure; consistent dependency pins.')
