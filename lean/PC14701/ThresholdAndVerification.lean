/-
  PC-14701 Module 3: Constructive Rational Threshold p_* = 1 / 44,703,240,
  Doubly-Exponential Recursive Suppression A * p^{(k)} <= (A * p_c)^(2^k),
  Inner Concatenated Fault-Tree 2^r Minimum Adversarial Weight,
  Dotted-Triple-Graph Pigeonhole ICL Bound, Output-Triple Survival 5/6 < 8/9,
  and Adaptive T-Layer Classical Pauli-Frame Angle Privacy (Directive 1).
-/

import PC14701.ReedMullerAndSafeRSP

namespace PC14701.ThresholdAndVerification

/-- Constructive location counts for the explicit [[15, 1, 3]] gadget suite:
    - Encoder: 15 state preps + 34 CNOTs (2 locations each) = 83 locations.
    - 1-EC round: 2 encoders + 15 CNOT(V,A) + 15 Meas_V + 15 CNOT(D,A) + 15 Meas_A = 256 locations.
    - Full 3-round two-half non-postselected 1-EC: 2 * (3 * 256 + 15) = 1,566 locations.
    - Server 1-H exSafeRec: 3 * 1,566 + 527 = 5,225 locations.
    - Maximum 1-exSafeRec (`1-SafeSWAP`): 6 * 1,566 + 60 = 9,456 locations.
    - Pair count `A = binom(9456, 2) = 44,703,240` (`p_* = 1 / 44,703,240`). -/
def nEncLocs : Nat := 15 + 2 * 34
def nRoundLocs : Nat := 2 * nEncLocs + 30 + 15 + 30 + 15
def n1ECLocs : Nat := 2 * (3 * nRoundLocs + 15)
def n1HExSafeRecLocs : Nat := 3 * n1ECLocs + (2 * (2 * nEncLocs + 30 + 15) + 15 + 30 + 15 + 15 + 30)
def nMaxExSafeRecLocs : Nat := 6 * n1ECLocs + 60
def pairCountA : Nat := nMaxExSafeRecLocs * (nMaxExSafeRecLocs - 1) / 2

theorem explicit_gadget_location_counts :
    nEncLocs = 83 ∧
    n1ECLocs = 1566 ∧
    n1HExSafeRecLocs = 5225 ∧
    nMaxExSafeRecLocs = 9456 ∧
    n1HExSafeRecLocs < nMaxExSafeRecLocs ∧
    pairCountA = 44703240 ∧
    0 < pairCountA := by
  decide

/-- Exact doubly-exponential recursion over cleared-denominator rationals `p_k = num_k / den_k`:
    If `p_0 = num / den` and at each concatenation step `k -> k + 1` we have
    `p_{k+1} <= A * p_k^2` (written without division as `num_{k+1} * den_k^2 <= A * num_k^2 * den_{k+1}`),
    then `A * p_k <= (A * p_0)^(2^k)` for every level `k : Nat`. -/
theorem sq_eq_mul (x : Nat) : x ^ 2 = x * x := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

theorem pow_two_succ (k : Nat) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [Nat.pow_succ]
  omega

theorem pow_add_eq (base a b : Nat) : base ^ (a + b) = base ^ a * base ^ b :=
  Nat.pow_add base a b

theorem doubly_exponential_threshold_recursion
    (A num den : Nat)
    (pNum pDen : Nat → Nat)
    (h_pos : ∀ k, 0 < pDen k)
    (h_base : pNum 0 = num ∧ pDen 0 = den)
    (h_step : ∀ k, pNum (k + 1) * (pDen k) ^ 2 ≤ A * (pNum k) ^ 2 * pDen (k + 1)) :
    ∀ k, A * pNum k * den ^ (2 ^ k) ≤ (A * num) ^ (2 ^ k) * pDen k := by
  intro k
  induction k with
  | zero =>
    rcases h_base with ⟨h0n, h0d⟩
    simp [h0n, h0d]
  | succ k' ih =>
    have h_sq :
        (A * pNum k' * den ^ (2 ^ k')) * (A * pNum k' * den ^ (2 ^ k')) ≤
        ((A * num) ^ (2 ^ k') * pDen k') * ((A * num) ^ (2 ^ k') * pDen k') :=
      Nat.mul_le_mul ih ih
    have h_st := h_step k'
    have h_mul1 :
        A * den ^ (2 ^ (k' + 1)) * (pNum (k' + 1) * (pDen k') ^ 2) ≤
        A * den ^ (2 ^ (k' + 1)) * (A * (pNum k') ^ 2 * pDen (k' + 1)) :=
      Nat.mul_le_mul_left (A * den ^ (2 ^ (k' + 1))) h_st
    have h_den_pow : den ^ (2 ^ (k' + 1)) = den ^ (2 ^ k') * den ^ (2 ^ k') := by
      rw [pow_two_succ, pow_add_eq]
    have h_anum_pow : (A * num) ^ (2 ^ (k' + 1)) = (A * num) ^ (2 ^ k') * (A * num) ^ (2 ^ k') := by
      rw [pow_two_succ, pow_add_eq]
    have h_lhs_id :
        A * den ^ (2 ^ (k' + 1)) * (pNum (k' + 1) * (pDen k') ^ 2) =
        (A * pNum (k' + 1) * den ^ (2 ^ (k' + 1))) * ((pDen k') * (pDen k')) := by
      rw [sq_eq_mul]
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have h_mid_id :
        A * den ^ (2 ^ (k' + 1)) * (A * (pNum k') ^ 2 * pDen (k' + 1)) =
        ((A * pNum k' * den ^ (2 ^ k')) * (A * pNum k' * den ^ (2 ^ k'))) * pDen (k' + 1) := by
      rw [h_den_pow, sq_eq_mul]
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have h_rhs_id :
        (((A * num) ^ (2 ^ k') * pDen k') * ((A * num) ^ (2 ^ k') * pDen k')) * pDen (k' + 1) =
        ((A * num) ^ (2 ^ (k' + 1)) * pDen (k' + 1)) * ((pDen k') * (pDen k')) := by
      rw [h_anum_pow]
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [h_lhs_id, h_mid_id] at h_mul1
    have h_mul2 :
        ((A * pNum k' * den ^ (2 ^ k')) * (A * pNum k' * den ^ (2 ^ k'))) * pDen (k' + 1) ≤
        (((A * num) ^ (2 ^ k') * pDen k') * ((A * num) ^ (2 ^ k') * pDen k')) * pDen (k' + 1) :=
      Nat.mul_le_mul_right (pDen (k' + 1)) h_sq
    rw [h_rhs_id] at h_mul2
    have h_comb := Nat.le_trans h_mul1 h_mul2
    have h_pd_pos : 0 < pDen k' * pDen k' := Nat.mul_pos (h_pos k') (h_pos k')
    exact Nat.le_of_mul_le_mul_right h_comb h_pd_pos

/-- Recursive fault-tree witness for a bad level-`r` extended rectangle (`AGP06` / Definition 4.11):
    a bad `0-exRec` contains at least 1 fault; a bad `(r+1)-exRec` contains two disjoint
    (independent) bad `r-exRec` sub-witnesses. -/
inductive BadExRecTree : Nat → Type where
  | levelZero : (faultCount : Nat) → (1 ≤ faultCount) → BadExRecTree 0
  | levelSucc : {r : Nat} → BadExRecTree r → BadExRecTree r → (extraFaults : Nat) → BadExRecTree (r + 1)

def BadExRecTree.totalFaults : {r : Nat} → BadExRecTree r → Nat
  | 0, BadExRecTree.levelZero c _ => c
  | _ + 1, BadExRecTree.levelSucc t1 t2 extra => t1.totalFaults + t2.totalFaults + extra

/-- Theorem 3.2a (Abstract Binary Fault-Tree Recursion):
    Assuming the recursive disjoint bad sub-rectangle decomposition (`BadExRecTree`), every
    level-`r` fault tree has total fault weight at least `2^r`. For the explicit coordinate-fiber
    2D brickwork compilation where shared inter-block routing `SWAP` cells can touch two distinct
    level-1 blocks, see `brickwork_token_fault_tree_min_base_locations` below. -/
theorem inner_fault_tree_min_weight {r : Nat} (t : BadExRecTree r) :
    2 ^ r ≤ t.totalFaults := by
  induction t with
  | levelZero c hc =>
    simp [BadExRecTree.totalFaults]
    exact hc
  | @levelSucc r' t1 t2 extra ih1 ih2 =>
    simp only [BadExRecTree.totalFaults, pow_two_succ]
    omega

/-- Count elements of a list satisfying a Boolean predicate. -/
def listCountP {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + listCountP p xs

/-- Sum a `Nat`-valued function over a list. -/
def listSumMap {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listSumMap f xs

theorem listSumMap_le_mul_length {α : Type} (f : α → Nat) (bound : Nat) :
    ∀ (xs : List α), (∀ x, x ∈ xs → f x ≤ bound) → listSumMap f xs ≤ bound * xs.length
  | [], _ => by simp [listSumMap]
  | x :: xs, h => by
    have hx : f x ≤ bound := h x (List.Mem.head xs)
    have hxs : listSumMap f xs ≤ bound * xs.length :=
      listSumMap_le_mul_length f bound xs (fun y hy => h y (List.Mem.tail x hy))
    simp only [listSumMap, List.length_cons]
    have hmul : bound * (xs.length + 1) = bound + bound * xs.length := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hmul]
    exact Nat.add_le_add hx hxs

theorem mul_length_le_listSumMap {α : Type} (f : α → Nat) (low : Nat) :
    ∀ (xs : List α), (∀ x, x ∈ xs → low ≤ f x) → low * xs.length ≤ listSumMap f xs
  | [], _ => by simp [listSumMap]
  | x :: xs, h => by
    have hx : low ≤ f x := h x (List.Mem.head xs)
    have hxs : low * xs.length ≤ listSumMap f xs :=
      mul_length_le_listSumMap f low xs (fun y hy => h y (List.Mem.tail x hy))
    simp only [listSumMap, List.length_cons]
    have hmul : low * (xs.length + 1) = low + low * xs.length := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hmul]
    exact Nat.add_le_add hx hxs

theorem listSumMap_add {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), listSumMap (fun x => f x + g x) xs = listSumMap f xs + listSumMap g xs
  | [] => rfl
  | x :: xs => by
    simp only [listSumMap, listSumMap_add f g xs]
    omega

theorem listCountP_eq_listSumMap {α : Type} (p : α → Bool) :
    ∀ (xs : List α), listCountP p xs = listSumMap (fun x => if p x then 1 else 0) xs
  | [] => rfl
  | _ :: xs => by
    simp only [listCountP, listSumMap, listCountP_eq_listSumMap p xs]

/-- Exact discrete Fubini identity for a Boolean bipartite cell-to-rectangle incidence relation
    `touches : β → γ → Bool` over finite lists `vs : List β` and `es : List γ`. -/
theorem bipartite_incidence_sum_swap {β γ : Type} (touches : β → γ → Bool) :
    ∀ (vs : List β) (es : List γ),
      listSumMap (fun v => listCountP (fun e => touches v e) es) vs =
      listSumMap (fun e => listCountP (fun v => touches v e) vs) es
  | [], es => by
    induction es with
    | nil => rfl
    | cons _ es' ih =>
      simp [listSumMap, listCountP]
      exact ih
  | v :: vs, es => by
    have h_head :
        listSumMap (fun e => listCountP (fun u => touches u e) (v :: vs)) es =
        listSumMap (fun e => (if touches v e then 1 else 0) + listCountP (fun u => touches u e) vs) es := rfl
    simp only [listSumMap]
    rw [bipartite_incidence_sum_swap touches vs es, h_head, listSumMap_add, listCountP_eq_listSumMap]

/-- Recursive level-1 bad-rectangle decomposition witness (`AGP06` Lemma 5) at inner level
    `r = m + 1 >= 1`: a bad `1-exRec` yields one level-1 rectangle, while a bad `(m + 2)-exRec`
    decomposes into two sub-forests of mutually disjoint bad level-1 rectangles. -/
inductive Bad1ExRecForest (γ : Type) : Nat → Type where
  | levelOne : γ → Bad1ExRecForest γ 0
  | levelSucc : {m : Nat} → Bad1ExRecForest γ m → Bad1ExRecForest γ m → Bad1ExRecForest γ (m + 1)

def Bad1ExRecForest.exRecs {γ : Type} : {m : Nat} → Bad1ExRecForest γ m → List γ
  | 0, Bad1ExRecForest.levelOne e => [e]
  | _ + 1, Bad1ExRecForest.levelSucc f1 f2 => f1.exRecs ++ f2.exRecs

theorem bad1_exrec_forest_min_count {γ : Type} {m : Nat} (f : Bad1ExRecForest γ m) :
    2 ^ m ≤ f.exRecs.length := by
  induction f with
  | levelOne _ =>
    simp [Bad1ExRecForest.exRecs]
  | @levelSucc m' f1 f2 ih1 ih2 =>
    simp only [Bad1ExRecForest.exRecs, List.length_append, pow_two_succ]
    omega

/-- Theorem 3.2b (Brickwork Coordinate-Fiber Token-Weighted Fault-Tree & Base-Location Bound):
    Given a level-`r` (`r >= 2`) disjoint bad-`1-exRec` decomposition `f : Bad1ExRecForest γ (r - 1)`,
    if every faulty primary vertex `v ∈ primFaults` on `G` lies in a two-wire brickwork cell
    touching at most `2` mutually disjoint bad `1-exRec`s in `f.exRecs`, every bad `1-exRec`
    in `f.exRecs` must be touched by at least `2` faulty primary vertices (single-vertex `1-exRec`
    correctness under coordinate-fiber routing without intra-block data `SWAP`s), and each
    attacked base-location in `baseLocs` on `D(G)` induces at most `2` faulty primary vertices
    on `G`, then:
    (1) `2 ^ (r - 1) <= primFaults.length` (`>= 2^(r-1)` faulty primary vertices on `G`),
    (2) `2 ^ (r - 2) <= baseLocs.length` (`>= 2^(r-2)` attacked base-locations on `D(G)`), and
    (3) for `c <= 3` and `112 * eta <= 2 ^ (r - 2)` (`r = ceil(log_2(14 * eta)) + 5`),
        any greedy ICL cover `sIcl` satisfies `16 * eta <= sIcl`. -/
theorem brickwork_token_fault_tree_min_base_locations
    {α β γ : Type}
    (r c sIcl eta : Nat)
    (hr : 2 ≤ r)
    (hc : c ≤ 3)
    (h_r_scale : 112 * eta ≤ 2 ^ (r - 2))
    (baseLocs : List α)
    (primFaults : List β)
    (f : Bad1ExRecForest γ (r - 1))
    (touches : β → γ → Bool)
    (h_dtg_edge : primFaults.length ≤ 2 * baseLocs.length)
    (h_cell_two_wires : ∀ v, v ∈ primFaults → listCountP (fun e => touches v e) f.exRecs ≤ 2)
    (h_1good_single_vertex : ∀ e, e ∈ f.exRecs → 2 ≤ listCountP (fun v => touches v e) primFaults)
    (h_icl_cover : baseLocs.length ≤ (2 * c + 1) * sIcl) :
    2 ^ (r - 1) ≤ primFaults.length ∧
    2 ^ (r - 2) ≤ baseLocs.length ∧
    16 * eta ≤ sIcl := by
  have h_forest : 2 ^ (r - 1) ≤ f.exRecs.length := bad1_exrec_forest_min_count f
  have h_low : 2 * f.exRecs.length ≤ listSumMap (fun e => listCountP (fun v => touches v e) primFaults) f.exRecs :=
    mul_length_le_listSumMap _ 2 f.exRecs h_1good_single_vertex
  have h_up : listSumMap (fun v => listCountP (fun e => touches v e) f.exRecs) primFaults ≤ 2 * primFaults.length :=
    listSumMap_le_mul_length _ 2 primFaults h_cell_two_wires
  have h_swap := bipartite_incidence_sum_swap touches primFaults f.exRecs
  rw [← h_swap] at h_low
  have h_two_prim : 2 * (2 ^ (r - 1)) ≤ 2 * primFaults.length :=
    Nat.le_trans (Nat.mul_le_mul_left 2 h_forest) (Nat.le_trans h_low h_up)
  have h_prim : 2 ^ (r - 1) ≤ primFaults.length := by omega
  have h_r_split : r - 1 = (r - 2) + 1 := by omega
  have h_pow_split : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
    rw [h_r_split, pow_two_succ]
    omega
  have h_two_base : 2 * 2 ^ (r - 2) ≤ 2 * baseLocs.length := by
    rw [← h_pow_split]
    exact Nat.le_trans h_prim h_dtg_edge
  have h_base : 2 ^ (r - 2) ≤ baseLocs.length := by omega
  have h7 : (2 * c + 1) * sIcl ≤ 7 * sIcl := Nat.mul_le_mul_right sIcl (by omega)
  have h_icl_7 : 112 * eta ≤ 7 * sIcl :=
    Nat.le_trans h_r_scale (Nat.le_trans h_base (Nat.le_trans h_icl_cover h7))
  refine ⟨h_prim, h_base, by omega⟩

/-- Greedy Independently Colourable Location (ICL) Pigeonhole Lemma (Kashefi-Wallden Theorem 1):
    If selecting each independent location eliminates at most `2c + 1` attacked locations
    (itself plus at most `2c` conflicting neighbors in the dependency graph), then any greedy
    selection `sIcl` exhausting an attacked set of size `sAttack` satisfies `(2c + 1) * sIcl >= sAttack`.
    At `c = 3` (brickwork graph) and `sAttack >= 112 * eta`, `sIcl >= 16 * eta`. -/
theorem dtg_icl_brickwork_threshold (c sAttack sIcl eta : Nat)
    (hc : c ≤ 3)
    (h_cover : sAttack ≤ (2 * c + 1) * sIcl)
    (h_attack : 112 * eta ≤ sAttack) :
    16 * eta ≤ sIcl := by
  have h7 : (2 * c + 1) * sIcl ≤ 7 * sIcl := Nat.mul_le_mul_right sIcl (by omega)
  have h_le : 112 * eta ≤ 7 * sIcl := Nat.le_trans h_attack (Nat.le_trans h_cover h7)
  omega

/-- Exact rational scaled survival numerator (`48 * survival_prob`, where denominator is `48`)
    for a single Pauli attack `sigma ∈ {X, Y, Z}` on slot 0 of an unmeasured output primary
    triple `P_v^O` (`|P_v^O| = 3`, `theta_t ∈ Fin 8`, `r_t ∈ Bool`).
    Note `2 * |<+_{j*pi/4 + r*pi} | X | +_{j*pi/4 + r*pi}>|^2 = 2 * cos^2(j*pi/4) ∈ {2, 1, 0, 1, 2, 1, 0, 1}`. -/
def twoCosSqPiOver4 (j : Fin 8) : Nat :=
  match j.val % 4 with
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | _ => 1

def twoSinSqPiOver4 (j : Fin 8) : Nat :=
  match j.val % 4 with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 1

inductive NonIdPauli where
  | pauliX
  | pauliY
  | pauliZ
  deriving DecidableEq, Repr

/-- Scaled sum `2 * ∑_{trapSlot ∈ Fin 3, theta ∈ Fin 8, r ∈ Bool} survival` (total weight `2 * 48 = 96`).
    `5/6` corresponds to `80 / 96`, while `8/9` corresponds to `(8 * 96) / 9` (`80 * 9 < 8 * 96`). -/
def outputTripleScaledSurvival96 (sigma : NonIdPauli) : Nat :=
  let rec sumTrap (t : Nat) (ht : t ≤ 3) : Nat :=
    match t with
    | 0 => 0
    | t' + 1 =>
      let perSlot :=
        ReedMullerAndSafeRSP.count8 (fun _ => true) * 0 +
        (let rec sumJ (j : Nat) (hj : j ≤ 8) : Nat :=
          match j with
          | 0 => 0
          | j' + 1 =>
            let jf : Fin 8 := ⟨j', Nat.lt_of_succ_le hj⟩
            let twoProb :=
              if t' != 0 then 2
              else match sigma with
                | NonIdPauli.pauliX => twoCosSqPiOver4 jf
                | NonIdPauli.pauliY => twoSinSqPiOver4 jf
                | NonIdPauli.pauliZ => 0
            -- Factor of 2 for `r_t ∈ {false, true}`:
            sumJ j' (Nat.le_of_succ_le hj) + 2 * twoProb
         sumJ 8 (Nat.le_refl 8))
      sumTrap t' (Nat.le_of_succ_le ht) + perSlot
  sumTrap 3 (Nat.le_refl 3)

/-- Theorem 3.3: On every output primary triple `P_v^O`, `X` and `Y` survive with probability
    `80 / 96 = 5 / 6`, `Z` survives with probability `64 / 96 = 2 / 3`, and every non-identity
    Pauli satisfies `survival <= 5/6 < 8/9` (`9 * survival_96 < 8 * 96`). -/
theorem dtg_output_triple_survival_bounds :
    outputTripleScaledSurvival96 NonIdPauli.pauliX = 80 ∧
    outputTripleScaledSurvival96 NonIdPauli.pauliY = 80 ∧
    outputTripleScaledSurvival96 NonIdPauli.pauliZ = 64 ∧
    (∀ s : NonIdPauli, outputTripleScaledSurvival96 s ≤ 80) ∧
    (∀ s : NonIdPauli, 9 * outputTripleScaledSurvival96 s < 8 * 96) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro s; cases s <;> decide
  · intro s; cases s <;> decide

/-- Directive 1 Formal Guarantee (Adaptive Classical Pauli-Frame Update Across Inner `T` Layers):
    For ANY base angle `phi ∈ Z_8`, ANY decoded inner QECC + MBQC-flow Pauli-frame bits
    `(sX, sZ) ∈ {false, true}^2`, the adapted angle `phi' = ((-1)^{sX} phi + 4 sZ) mod 8`
    encrypted as `delta = (phi' + theta + 4 r) mod 8` hits every target angle `deltaTarget ∈ Z_8`
    with exact multiplicity `2` out of `16` uniform keys `(theta, r) ∈ Fin 8 × Bool`,
    100% independent of `(phi, sX, sZ)`. -/
def adaptedEncryptedAngle (phi : Fin 8) (sX sZ : Bool) (theta : Fin 8) (rBit : Bool) : Fin 8 :=
  let signedPhi := if sX then (8 - phi.val) % 8 else phi.val
  let phiPrime := (signedPhi + (if sZ then 4 else 0)) % 8
  ⟨(phiPrime + theta.val + (if rBit then 4 else 0)) % 8, Nat.mod_lt _ (by decide)⟩

def countKeyHits (phi : Fin 8) (sX sZ : Bool) (deltaTarget : Fin 8) : Nat :=
  ReedMullerAndSafeRSP.count8 (fun th => adaptedEncryptedAngle phi sX sZ th false == deltaTarget) +
  ReedMullerAndSafeRSP.count8 (fun th => adaptedEncryptedAngle phi sX sZ th true == deltaTarget)

theorem adaptive_t_angle_qotp_perfect_uniformity :
    ∀ (phi : Fin 8) (sX sZ : Bool) (deltaTarget : Fin 8),
      countKeyHits phi sX sZ deltaTarget = 2 := by
  decide

end PC14701.ThresholdAndVerification
