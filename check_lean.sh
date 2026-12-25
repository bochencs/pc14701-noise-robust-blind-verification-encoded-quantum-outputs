#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")" && pwd)"
LEAN_DIR="$ROOT_DIR/lean"
export PATH="$HOME/.elan/bin:$PATH"

cd "$LEAN_DIR"
echo "=== Lean toolchain ==="
lean --version | sed -E 's/, [a-z0-9_]+-[a-z0-9_]+-[a-z0-9._]+,/,/'
echo "=== Building PC14701 (warningAsError=true, zero external deps) ==="
lake clean
lake build

echo "=== Axiom audit (#print axioms) ==="
lake env lean --stdin <<'EOF'
import PC14701

#print axioms PC14701.DummylessObstructions.server_measured_dummyless_blindspot
#print axioms PC14701.DummylessObstructions.dummyless_odd_degree_parity_even
#print axioms PC14701.DummylessObstructions.local_z_output_test_odd_reflection_parity
#print axioms PC14701.DummylessObstructions.fourPhaseSum_filter
#print axioms PC14701.DummylessObstructions.four_phase_degree_two_unique
#print axioms PC14701.DummylessObstructions.dicke1_combiner_linear_coeff
#print axioms PC14701.DummylessObstructions.cut_and_choose_inv_poly_floor
#print axioms PC14701.DummylessObstructions.brickwork_max_degree_le_three

#print axioms PC14701.ReedMullerAndSafeRSP.rm15_css_orthogonal
#print axioms PC14701.ReedMullerAndSafeRSP.rm15_codeword_weights_mod8
#print axioms PC14701.ReedMullerAndSafeRSP.rm15_dx_hzperp_distance_seven
#print axioms PC14701.ReedMullerAndSafeRSP.rm15_dz_hxperp_distance_three
#print axioms PC14701.ReedMullerAndSafeRSP.rm15_single_wire_decoupling
#print axioms PC14701.ReedMullerAndSafeRSP.safe_bool_split_accuracy_and_privacy
#print axioms PC14701.ReedMullerAndSafeRSP.safe_z8_split_accuracy_and_privacy
#print axioms PC14701.ReedMullerAndSafeRSP.full_safe_rsp_covers_all_ten_states
#print axioms PC14701.ReedMullerAndSafeRSP.s3_safeswap_network_surjective
#print axioms PC14701.ReedMullerAndSafeRSP.rm15_full_coset_leader_recovery_P0_P1

#print axioms PC14701.ThresholdAndVerification.explicit_gadget_location_counts
#print axioms PC14701.ThresholdAndVerification.doubly_exponential_threshold_recursion
#print axioms PC14701.ThresholdAndVerification.inner_fault_tree_min_weight
#print axioms PC14701.ThresholdAndVerification.brickwork_token_fault_tree_min_base_locations
#print axioms PC14701.ThresholdAndVerification.dtg_icl_brickwork_threshold
#print axioms PC14701.ThresholdAndVerification.dtg_output_triple_survival_bounds
#print axioms PC14701.ThresholdAndVerification.adaptive_t_angle_qotp_perfect_uniformity
EOF

echo "=== Prohibited token scan across Lean modules ==="
if grep -rnE '\b(sorry|admit|native_decide)\b' PC14701.lean PC14701/; then
  echo "ERROR: prohibited proof token found!" >&2
  exit 1
else
  echo "OK: 0 prohibited tokens across all Lean modules."
fi
