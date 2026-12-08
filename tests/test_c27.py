import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def test_zero_float_suite_and_certificate():
    script = os.path.join(ROOT, "verify", "verify_zero_float.py")
    res = subprocess.run([sys.executable, script], capture_output=True, text=True, check=True)
    assert "ALL 6/6 ZERO-FLOAT Q(i) SUITES PASSED!" in res.stdout
    assert "ZERO_FLOAT_AST_CLEAN" in res.stdout
    cert_path = os.path.join(ROOT, "verify", "c27_exact_certificate.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    assert cert["arr_id"] == "ARR-2026-7DPYW2H7K49S9RB2"
    assert cert["suite6_ast_audit"]["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert cert["suite5_direct_24x24_qutrit_R6_diode"]["direct_24x24_R_exact"] == 6
    assert cert["suite4_KN_goldilocks"]["K_2"]["c2_coh_exact"] == "8/9"
    assert cert["suite4_KN_goldilocks"]["K_3"]["c2_coh_exact"] == "135/128"
