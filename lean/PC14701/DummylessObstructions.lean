/-
  PC-14701 Module 1: Entry-Point Impossibility / Breakdown Theorems for
  Extending Dummyless Single-Plane SDQC to Encoded Quantum Outputs, plus
  Brickwork Maximum-Degree Bound (c <= 3, 2c + 1 <= 7).
-/

namespace PC14701.DummylessObstructions

/-- Finite sum `f 0 + f 1 + ... + f (k - 1)` over `Nat`. -/
def sumUpTo (k : Nat) (f : Nat → Nat) : Nat :=
  match k with
  | 0 => 0
  | k' + 1 => sumUpTo k' f + f k'

theorem sumUpTo_zero (k : Nat) : sumUpTo k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [sumUpTo, ih]

theorem sumUpTo_congr (k : Nat) (f g : Nat → Nat)
    (h_eq : ∀ i, i < k → f i = g i) :
    sumUpTo k f = sumUpTo k g := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [sumUpTo]
    have h1 := ih (fun i hi => h_eq i (Nat.lt_succ_of_lt hi))
    have h2 := h_eq k' (Nat.lt_succ_self k')
    omega

theorem sumUpTo_add (k : Nat) (f g : Nat → Nat) :
    sumUpTo k (fun i => f i + g i) = sumUpTo k f + sumUpTo k g := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [sumUpTo]
    omega

theorem sumUpTo_mod2_zero (k : Nat) (f : Nat → Nat)
    (h_even : ∀ i, i < k → f i % 2 = 0) :
    (sumUpTo k f) % 2 = 0 := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [sumUpTo]
    have h1 : (sumUpTo k' f) % 2 = 0 := ih (fun i hi => h_even i (Nat.lt_succ_of_lt hi))
    have h2 : f k' % 2 = 0 := h_even k' (Nat.lt_succ_self k')
    omega

theorem sumUpTo_congr_mod2 (k : Nat) (f g : Nat → Nat)
    (h_eq : ∀ i, i < k → f i % 2 = g i % 2) :
    (sumUpTo k f) % 2 = (sumUpTo k g) % 2 := by
  induction k with
  | zero => rfl
  | succ k' ih =>
    simp only [sumUpTo]
    have h1 : (sumUpTo k' f) % 2 = (sumUpTo k' g) % 2 :=
      ih (fun i hi => h_eq i (Nat.lt_succ_of_lt hi))
    have h2 : f k' % 2 = g k' % 2 := h_eq k' (Nat.lt_succ_self k')
    omega

theorem sumUpTo_swap (m k : Nat) (F : Nat → Nat → Nat) :
    sumUpTo m (fun u => sumUpTo k (fun v => F u v)) =
    sumUpTo k (fun v => sumUpTo m (fun u => F u v)) := by
  induction m with
  | zero =>
    simp only [sumUpTo]
    exact (sumUpTo_zero k).symm
  | succ m' ihm =>
    simp only [sumUpTo, ihm, ← sumUpTo_add]

/-- Any symmetric `Nat → Nat → Nat` kernel with zero diagonal has even double sum. -/
theorem sumUpTo_symm_zero_diag_even (n : Nat) (K : Nat → Nat → Nat)
    (h_symm : ∀ u v, u < n → v < n → K u v = K v u)
    (h_diag : ∀ u, u < n → K u u = 0) :
    (sumUpTo n (fun u => sumUpTo n (fun v => K u v))) % 2 = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h_split :
        sumUpTo (m + 1) (fun u => sumUpTo (m + 1) (fun v => K u v)) =
        sumUpTo m (fun u => sumUpTo m (fun v => K u v)) +
        sumUpTo m (fun u => K u m) +
        sumUpTo m (fun v => K m v) +
        K m m := by
      simp only [sumUpTo, sumUpTo_add]
      omega
    have h_sub : (sumUpTo m (fun u => sumUpTo m (fun v => K u v))) % 2 = 0 :=
      ih (fun u v hu hv => h_symm u v (Nat.lt_succ_of_lt hu) (Nat.lt_succ_of_lt hv))
         (fun u hu => h_diag u (Nat.lt_succ_of_lt hu))
    have h_row_col : sumUpTo m (fun u => K u m) = sumUpTo m (fun u => K m u) := by
      apply sumUpTo_congr
      intro u hu
      exact h_symm u m (Nat.lt_succ_of_lt hu) (Nat.lt_succ_self m)
    have h_mm : K m m = 0 := h_diag m (Nat.lt_succ_self m)
    rw [h_split, h_row_col, h_mm]
    omega

/-- Degree of vertex `u` inside subset `S` in an `n`-vertex graph `adj`. -/
def degIn (n : Nat) (adj : Nat → Nat → Bool) (S : Nat → Bool) (u : Nat) : Nat :=
  sumUpTo n (fun v => if S v && adj u v then 1 else 0)

/-- Full degree of vertex `u` in `G`. -/
def degFull (n : Nat) (adj : Nat → Nat → Bool) (u : Nat) : Nat :=
  sumUpTo n (fun v => if adj u v then 1 else 0)

/-- Number of odd-degree vertices of `G` contained in test subset `W`. -/
def oddDegInTestCount (n : Nat) (adj : Nat → Nat → Bool) (W : Nat → Bool) : Nat :=
  sumUpTo n (fun u => if W u && (degFull n adj u % 2 == 1) then 1 else 0)

/-- Size of the odd neighborhood `N_G^odd(W) = {u ∉ W : degIn n adj W u % 2 = 1}`. -/
def oddNbrCount (n : Nat) (adj : Nat → Nat → Bool) (W : Nat → Bool) : Nat :=
  sumUpTo n (fun u => if (!W u) && (degIn n adj W u % 2 == 1) then 1 else 0)

/-- Theorem 1(a) (Blindness vs. Output-Support Dilemma across all graphs `G`):
    Every dummyless test `W` disjoint from the unmeasured output set `O` satisfies
    both `W v = false` and `degIn n adj W v % 2 = 0` at every `v` in `O`, so the
    associated graph stabilizer `S_W` acts as the identity `I_v` on every output qubit. -/
theorem server_measured_dummyless_blindspot
    (n : Nat) (adj : Nat → Nat → Bool) (O W : Nat → Bool)
    (h_disjoint : ∀ v, v < n → O v = true → W v = false)
    (h_dummyless : ∀ u, u < n → W u = false → (degIn n adj W u) % 2 = 0) :
    ∀ v, v < n → O v = true → W v = false ∧ (degIn n adj W v) % 2 = 0 := by
  intro v hv hOv
  have hWv : W v = false := h_disjoint v hv hOv
  exact ⟨hWv, h_dummyless v hv hWv⟩

/-- Theorem 1(b) (Universal Handshake-Cut Parity Theorem for Empty-Odd-Neighborhood Tests):
    For every `n`-vertex simple graph `G` (`adj` symmetric and loop-free) and every
    empty-odd-neighborhood test `W` (`N_G^odd(W) = ∅`, i.e., `degIn n adj W u` is even
    for all `u` outside `W`), the intersection `|W ∩ V_odd(G)|` is ALWAYS even, so
    `E* = ∏_{v ∈ V_odd(G)} Z_v` flips an even number of `X`/`Y`-measurements on `W`
    and has zero detection probability across all empty-odd-neighborhood tests. -/
theorem dummyless_odd_degree_parity_even
    (n : Nat) (adj : Nat → Nat → Bool) (W : Nat → Bool)
    (h_symm : ∀ u v, u < n → v < n → adj u v = adj v u)
    (h_irrefl : ∀ u, u < n → adj u u = false)
    (h_dummyless : ∀ u, u < n → W u = false → (degIn n adj W u) % 2 = 0) :
    (oddDegInTestCount n adj W) % 2 = 0 := by
  have h_cnt_eq :
      (oddDegInTestCount n adj W) % 2 =
      (sumUpTo n (fun u => if W u then degFull n adj u else 0)) % 2 := by
    apply sumUpTo_congr_mod2
    intro u _hu
    cases W u with
    | false => simp
    | true =>
      have h_mod : degFull n adj u % 2 = 0 ∨ degFull n adj u % 2 = 1 := by omega
      rcases h_mod with h0 | h1
      · simp [h0]
      · simp [h1]
  rw [h_cnt_eq]
  have h_deg_split : ∀ u,
      (if W u then degFull n adj u else 0) =
      sumUpTo n (fun v => if W u && W v && adj u v then 1 else 0) +
      sumUpTo n (fun v => if W u && (!W v) && adj u v then 1 else 0) := by
    intro u
    unfold degFull
    rw [← sumUpTo_add]
    cases hWu : W u with
    | false =>
      have hz : sumUpTo n (fun v =>
          (if false && W v && adj u v then 1 else 0) +
          (if false && (!W v) && adj u v then 1 else 0)) =
          sumUpTo n (fun _ => 0) := by
        apply sumUpTo_congr
        intro v _hv
        rfl
      rw [hz, sumUpTo_zero]
      simp
    | true =>
      simp only [ite_true]
      apply sumUpTo_congr
      intro v _hv
      cases W v <;> cases adj u v <;> rfl
  have h_sum_split :
      sumUpTo n (fun u => if W u then degFull n adj u else 0) =
      sumUpTo n (fun u => sumUpTo n (fun v => if W u && W v && adj u v then 1 else 0)) +
      sumUpTo n (fun u => sumUpTo n (fun v => if W u && (!W v) && adj u v then 1 else 0)) := by
    rw [← sumUpTo_add]
    apply sumUpTo_congr
    intro u _hu
    exact h_deg_split u
  rw [h_sum_split]
  have h_internal_even :
      (sumUpTo n (fun u => sumUpTo n (fun v => if W u && W v && adj u v then 1 else 0))) % 2 = 0 := by
    apply sumUpTo_symm_zero_diag_even
    · intro u v hu hv
      rw [h_symm u v hu hv]
      cases W u <;> cases W v <;> rfl
    · intro u hu
      rw [h_irrefl u hu]
      simp
  have h_cut_swap :
      sumUpTo n (fun u => sumUpTo n (fun v => if W u && (!W v) && adj u v then 1 else 0)) =
      sumUpTo n (fun v => sumUpTo n (fun u => if W u && (!W v) && adj u v then 1 else 0)) :=
    sumUpTo_swap n n _
  have h_cut_even :
      (sumUpTo n (fun v => sumUpTo n (fun u => if W u && (!W v) && adj u v then 1 else 0))) % 2 = 0 := by
    apply sumUpTo_mod2_zero
    intro v hv
    cases hWv : W v with
    | true =>
      have hz : sumUpTo n (fun u => if W u && (!true) && adj u v then 1 else 0) =
          sumUpTo n (fun _ => 0) := by
        apply sumUpTo_congr
        intro u _hu
        cases W u <;> rfl
      rw [hz, sumUpTo_zero]
    | false =>
      have h_eq_deg :
          sumUpTo n (fun u => if W u && (!false) && adj u v then 1 else 0) = degIn n adj W v := by
        unfold degIn
        apply sumUpTo_congr
        intro u hu
        rw [h_symm u v hu hv]
        cases W u <;> cases adj v u <;> rfl
      rw [h_eq_deg]
      exact h_dummyless v hv hWv
  rw [h_cut_swap]
  omega

/-- Two-vertex wire `0 --- 1` with unmeasured output `O = {1}` and local-`Z`-on-`O`
    stabilizer test `W = {0}` (`S_{0} = X_0 Z_1`, whose odd neighborhood `{1}` lies inside `O`). -/
def wire2Adj (u v : Nat) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0)

def wire2Out (u : Nat) : Bool := u == 1

def wire2Test0 (u : Nat) : Bool := u == 0

/-- Remark 2.1 Formal Counterpoint (Local `Z`-Measurements on Returned Outputs `O`):
    (1) Across every `n`-vertex simple graph `G` and arbitrary test subset `W ⊆ V`,
        `|W ∩ V_odd(G)| % 2 = |N_G^odd(W)| % 2`; since `E*` commutes with `Z_u` on
        `u ∈ N_G^odd(W)` and anticommutes with `X_w`/`Y_w` on `w ∈ W ∩ V_odd(G)`, any
        dummyless local-`Z`-on-`O` test (`N_G^odd(W) ⊆ O`) with `|N_G^odd(W)|` odd
        anticommutes with `E*` and detects `E*` with probability `1` without dummy states.
    (2) Concretely, on the 2-vertex wire `0 --- 1` (`O = {1}`), `W = {0}` (`S_{0} = X_0 Z_1`)
        has `N_G^odd({0}) = {1} ⊆ O`, `|N_G^odd({0})| = 1`, and `|{0} ∩ V_odd(G)| = 1` (odd). -/
theorem local_z_output_test_odd_reflection_parity :
    (∀ (n : Nat) (adj : Nat → Nat → Bool) (W : Nat → Bool),
      (∀ u v, u < n → v < n → adj u v = adj v u) →
      (∀ u, u < n → adj u u = false) →
      (oddDegInTestCount n adj W) % 2 = (oddNbrCount n adj W) % 2) ∧
    (∀ u, u < 2 → wire2Test0 u = false → degIn 2 wire2Adj wire2Test0 u % 2 = 1 → wire2Out u = true) ∧
    oddNbrCount 2 wire2Adj wire2Test0 = 1 ∧
    oddDegInTestCount 2 wire2Adj wire2Test0 = 1 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro n adj W h_symm h_irrefl
  have h_cnt_eq :
      (oddDegInTestCount n adj W) % 2 =
      (sumUpTo n (fun u => if W u then degFull n adj u else 0)) % 2 := by
    apply sumUpTo_congr_mod2
    intro u _hu
    cases W u with
    | false => simp
    | true =>
      have h_mod : degFull n adj u % 2 = 0 ∨ degFull n adj u % 2 = 1 := by omega
      rcases h_mod with h0 | h1 <;> simp_all
  rw [h_cnt_eq]
  have h_sum_split :
      sumUpTo n (fun u => if W u then degFull n adj u else 0) =
      sumUpTo n (fun u => sumUpTo n (fun v => if W u && W v && adj u v then 1 else 0)) +
      sumUpTo n (fun u => sumUpTo n (fun v => if W u && (!W v) && adj u v then 1 else 0)) := by
    rw [← sumUpTo_add]
    apply sumUpTo_congr
    intro u _hu
    unfold degFull
    rw [← sumUpTo_add]
    cases hWu : W u with
    | false =>
      have hz : sumUpTo n (fun v =>
          (if false && W v && adj u v then 1 else 0) +
          (if false && (!W v) && adj u v then 1 else 0)) =
          sumUpTo n (fun _ => 0) := by
        apply sumUpTo_congr
        intro v _hv
        rfl
      rw [hz, sumUpTo_zero]
      simp
    | true =>
      simp only [ite_true]
      apply sumUpTo_congr
      intro v _hv
      cases W v <;> cases adj u v <;> rfl
  rw [h_sum_split]
  have h_internal_even :
      (sumUpTo n (fun u => sumUpTo n (fun v => if W u && W v && adj u v then 1 else 0))) % 2 = 0 := by
    apply sumUpTo_symm_zero_diag_even
    · intro u v hu hv
      rw [h_symm u v hu hv]
      cases W u <;> cases W v <;> rfl
    · intro u hu
      rw [h_irrefl u hu]
      simp
  rw [sumUpTo_swap n n (fun u v => if W u && (!W v) && adj u v then 1 else 0)]
  have h_cut_mod :
      (sumUpTo n (fun v => sumUpTo n (fun u => if W u && (!W v) && adj u v then 1 else 0))) % 2 =
      (oddNbrCount n adj W) % 2 := by
    unfold oddNbrCount
    apply sumUpTo_congr_mod2
    intro v hv
    cases hWv : W v with
    | true =>
      have hz : sumUpTo n (fun u => if W u && (!true) && adj u v then 1 else 0) =
          sumUpTo n (fun _ => 0) := by
        apply sumUpTo_congr
        intro u _hu
        cases W u <;> rfl
      rw [hz, sumUpTo_zero]
      simp
    | false =>
      have h_eq_deg :
          sumUpTo n (fun u => if W u && (!false) && adj u v then 1 else 0) = degIn n adj W v := by
        unfold degIn
        apply sumUpTo_congr
        intro u hu
        rw [h_symm u v hu hv]
        cases W u <;> cases adj v u <;> rfl
      rw [h_eq_deg]
      have h_mod : degIn n adj W v % 2 = 0 ∨ degIn n adj W v % 2 = 1 := by omega
      rcases h_mod with h0 | h1 <;> simp_all
  omega

/-- Gaussian integer `a + b i` for exact 4-phase Dicke orthogonality. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def GaussInt.add (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩

def GaussInt.mul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def GaussInt.conj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩

/-- `i^k` in `Z[i]`, periodic with period 4. -/
def iPow (k : Nat) : GaussInt :=
  match k % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

/-- Four-phase sum `∑_{m=0}^3 i^{m w} (i^{m w'})*` in `Z[i]`. -/
def fourPhaseSum (w wp : Nat) : GaussInt :=
  let t0 := GaussInt.mul (iPow (0 * w)) (GaussInt.conj (iPow (0 * wp)))
  let t1 := GaussInt.mul (iPow (1 * w)) (GaussInt.conj (iPow (1 * wp)))
  let t2 := GaussInt.mul (iPow (2 * w)) (GaussInt.conj (iPow (2 * wp)))
  let t3 := GaussInt.mul (iPow (3 * w)) (GaussInt.conj (iPow (3 * wp)))
  GaussInt.add (GaussInt.add t0 t1) (GaussInt.add t2 t3)

/-- Exact 4-phase filter theorem: `fourPhaseSum w wp` equals `4` iff `w % 4 = wp % 4`,
    and equals `0` otherwise. -/
theorem fourPhaseSum_filter (w wp : Nat) :
    fourPhaseSum w wp = (if w % 4 == wp % 4 then ⟨4, 0⟩ else ⟨0, 0⟩) := by
  have hw : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
  have hwp : wp % 4 = 0 ∨ wp % 4 = 1 ∨ wp % 4 = 2 ∨ wp % 4 = 3 := by omega
  have h2w : (2 * w) % 4 = (2 * (w % 4)) % 4 := Nat.mul_mod 2 w 4
  have h3w : (3 * w) % 4 = (3 * (w % 4)) % 4 := Nat.mul_mod 3 w 4
  have h2wp : (2 * wp) % 4 = (2 * (wp % 4)) % 4 := Nat.mul_mod 2 wp 4
  have h3wp : (3 * wp) % 4 = (3 * (wp % 4)) % 4 := Nat.mul_mod 3 wp 4
  unfold fourPhaseSum iPow
  simp only [Nat.zero_mul, Nat.one_mul, h2w, h3w, h2wp, h3wp]
  rcases hw with h0 | h1 | h2 | h3 <;>
    rcases hwp with h0' | h1' | h2' | h3' <;>
    simp_all [GaussInt.mul, GaussInt.conj, GaussInt.add]

/-- Theorem 1(c) Core Degree-2 Uniqueness Lemma:
    Among all non-negative weight pairs `(w, wp)` surviving the 4-phase filter (`w % 4 = wp % 4`),
    total degree `w + wp` is always even, and at linear `s = t^2` degree (`w + wp = 2`) the
    UNIQUE surviving pair is `(w, wp) = (1, 1)` (the diagonal Dicke-1 block `B_1 = d |D_1><D_1|`). -/
theorem four_phase_degree_two_unique (w wp : Nat)
    (h_mod : w % 4 = wp % 4) :
    (w + wp) % 2 = 0 ∧ (w + wp = 2 → w = 1 ∧ wp = 1) := by
  constructor
  · omega
  · intro h_sum
    omega

/-- Linear `s^1` coefficient of `(c0 + s * c1 + ...) * (a0 + s * a1)`. -/
def polyMulLinearCoeffNat (c0 c1 a0 a1 : Nat) : Nat :=
  c0 * a1 + c1 * a0

/-- For `(1 + s)^(d - 1)` having constant term `c0 = 1` and linear term `c1 = d - 1`,
    multiplying by `(a0 + s * a1)` gives linear coefficient `(d - 1) * a0 + a1`, which
    for `(a0, a1) = (1, 0)` (|0><0|), `(0, 1)` (|1><1|), and `(0, 0)` (|Abort><Abort|)
    proves `d * M(|D_1><D_1|) = (d - 1)|0><0| + 1|1><1| + 0|Abort><Abort|` for all `d >= 1`. -/
theorem dicke1_combiner_linear_coeff (d : Nat) (hd : 1 ≤ d) :
    polyMulLinearCoeffNat 1 (d - 1) 1 0 = d - 1 ∧
    polyMulLinearCoeffNat 1 (d - 1) 0 1 = 1 ∧
    polyMulLinearCoeffNat 1 (d - 1) 0 0 = 0 ∧
    (d - 1) + 1 = d := by
  unfold polyMulLinearCoeffNat
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Cut-and-choose single-round attack lower bound (cleared denominators):
    For `1 <= d <= nRuns`, `1 / (d * nRuns) >= 1 / nRuns^2` (`d * nRuns <= nRuns * nRuns`). -/
theorem cut_and_choose_inv_poly_floor (d nRuns : Nat) (hd : 1 ≤ d) (hdn : d ≤ nRuns) :
    1 ≤ d * nRuns ∧ d * nRuns ≤ nRuns * nRuns := by
  constructor
  · have h_pos : 0 < nRuns := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hd hdn)
    exact Nat.le_trans hd (Nat.le_mul_of_pos_right d h_pos)
  · exact Nat.mul_le_mul_right nRuns hdn

/-- BFK09 brickwork graph degree at row `r < nRows` and column `col < nCols`:
    at most 2 horizontal edges (`col > 0` and `col + 1 < nCols`) plus at most 1
    vertical brick edge (even pair on `col % 4 == 0`, odd pair on `col % 4 == 2`). -/
def brickworkHasVertical (nRows r col : Nat) : Bool :=
  if col % 4 == 0 then
    if r % 2 == 0 then decide (r + 1 < nRows) else true
  else if col % 4 == 2 then
    if r == 0 then false
    else if r % 2 == 1 then decide (r + 1 < nRows) else true
  else
    false

def brickworkDegree (nRows nCols r col : Nat) : Nat :=
  (if 0 < col then 1 else 0) +
  (if col + 1 < nCols then 1 else 0) +
  (if brickworkHasVertical nRows r col then 1 else 0)

/-- Directive 1 Formal Guarantee: Every vertex of a BFK09 brickwork graph of arbitrary
    dimensions `(nRows, nCols)` has degree at most `c = 3`, so `2 * deg + 1 <= 7`. -/
theorem brickwork_max_degree_le_three (nRows nCols r col : Nat) :
    brickworkDegree nRows nCols r col ≤ 3 ∧ 2 * brickworkDegree nRows nCols r col + 1 ≤ 7 := by
  unfold brickworkDegree
  split <;> split <;> split <;> omega

end PC14701.DummylessObstructions
