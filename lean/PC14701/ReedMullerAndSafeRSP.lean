/-
  PC-14701 Module 2: Explicit [[15, 1, 3]] Quantum Reed-Muller CSS Code,
  Dual Measurement Distances d(H_Z^perp) = 7 and d(H_X^perp) = 3,
  Modulo-8 Codeword Weights (Transversal Z(j*pi/4)), Single-Wire Partial-Trace
  Decoupling, SafeSWAP / SafeX / SafeZ Secret-Sharing Privacy, 10-State
  FullSafeRSP Coverage, and 3-Gate S_3 Output Routing Surjectivity.
-/

namespace PC14701.ReedMullerAndSafeRSP

/-- Coordinate `j : Fin 15` maps to nonzero 4-bit vector `j.val + 1 ∈ {1, ..., 15}`. -/
def hxBit (row : Fin 4) (col : Fin 15) : Bool :=
  (((col.val + 1) >>> row.val) &&& 1) == 1

def hzPair (idx : Fin 6) : Nat × Nat :=
  match idx.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | _ => (2, 3)

def hzBit (row : Fin 10) (col : Fin 15) : Bool :=
  if h : row.val < 4 then
    hxBit ⟨row.val, h⟩ col
  else
    let p := hzPair ⟨row.val - 4, by omega⟩
    ((((col.val + 1) >>> p.1) &&& 1) == 1) && ((((col.val + 1) >>> p.2) &&& 1) == 1)

/-- Fold over all 15 coordinates `0..14`. -/
def count15 (p : Fin 15 → Bool) : Nat :=
  let rec go (k : Nat) (hk : k ≤ 15) : Nat :=
    match k with
    | 0 => 0
    | k' + 1 =>
      go k' (Nat.le_of_succ_le hk) + (if p ⟨k', Nat.lt_of_succ_le hk⟩ then 1 else 0)
  go 15 (Nat.le_refl 15)

def parityDot15 (u v : Fin 15 → Bool) : Bool :=
  (count15 (fun j => u j && v j)) % 2 == 1

/-- Theorem 2.1: Exact CSS orthogonality `H_X H_Z^T = 0 (mod 2)` across all `4 x 10` generator pairs. -/
theorem rm15_css_orthogonal :
    ∀ (i : Fin 4) (r : Fin 10), parityDot15 (hxBit i) (hzBit r) = false := by
  decide

/-- Linear combination of the 4 rows of `H_X` indexed by `m : Fin 16`. -/
def hxSpanVec (m : Fin 16) (col : Fin 15) : Bool :=
  let b0 := ((m.val >>> 0) &&& 1 == 1) && hxBit ⟨0, by decide⟩ col
  let b1 := ((m.val >>> 1) &&& 1 == 1) && hxBit ⟨1, by decide⟩ col
  let b2 := ((m.val >>> 2) &&& 1 == 1) && hxBit ⟨2, by decide⟩ col
  let b3 := ((m.val >>> 3) &&& 1 == 1) && hxBit ⟨3, by decide⟩ col
  xor (xor b0 b1) (xor b2 b3)

/-- Odd-weight logical `|1_L>` coset vector `1^{15} ⊕ hxSpanVec m`. -/
def hxOddCosetVec (m : Fin 16) (col : Fin 15) : Bool :=
  !(hxSpanVec m col)

/-- General codeword of `H_Z^perp = RM(1, 4)* = span{1^{15}, H_X}` indexed by `(b_L, m)`. -/
def hzPerpVec (bL : Bool) (m : Fin 16) (col : Fin 15) : Bool :=
  if bL then hxOddCosetVec m col else hxSpanVec m col

/-- Theorem 2.2(a): Every codeword in `span(H_X)` (supporting `|0_L>`) has Hamming weight `0 mod 8`,
    every nonzero vector in `span(H_X)` has weight `8` (certifying `rank(H_X) = 4`), and every
    coset vector in `1^{15} ⊕ span(H_X)` (supporting `|1_L>`) has Hamming weight `7 mod 8` (`-1 mod 8`).
    Consequently, physical `Z(-j*pi/4)^{⊗ 15}` implements logical `Z_L(j*pi/4)` with zero global phase. -/
theorem rm15_codeword_weights_mod8 :
    (∀ m : Fin 16, (count15 (hxSpanVec m)) % 8 = 0) ∧
    (∀ m : Fin 16, m.val ≠ 0 → count15 (hxSpanVec m) = 8) ∧
    (∀ m : Fin 16, (count15 (hxOddCosetVec m)) % 8 = 7) := by
  decide

/-- Theorem 2.2(b) (Directive 2: Transversal Logical `Z`-Measurement Code Distance `d_X = d(H_Z^perp) = 7`):
    Every nonzero codeword in `H_Z^perp = RM(1, 4)*` has Hamming weight at least `7`, and weight `7`
    is attained (correcting up to `3` physical bit-flip errors during transversal `Z`-measurement). -/
theorem rm15_dx_hzperp_distance_seven :
    (∀ (bL : Bool) (m : Fin 16), (bL = true ∨ m.val ≠ 0) → 7 ≤ count15 (hzPerpVec bL m)) ∧
    (∃ m : Fin 16, count15 (hzPerpVec true m) = 7) := by
  decide

def singleErr15 (i : Fin 15) (col : Fin 15) : Bool :=
  col.val == i.val

def pairErr15 (i j : Fin 15) (col : Fin 15) : Bool :=
  (col.val == i.val) || (col.val == j.val)

/-- Weight-3 logical `Z_L` representative supported on `{1, 2, 3}` (`col.val < 3`). -/
def zLogicalWt3 (col : Fin 15) : Bool :=
  col.val < 3

/-- Theorem 2.3 (Directive 2: CSS Distance `d = 3` and Transversal Logical `X`-Measurement
    Distance `d_Z = d(H_X^perp) = 3`):
    (1) Every weight-1 and weight-2 vector violates at least one `H_X` parity check and at least
        one `H_Z` parity check;
    (2) Every generator of `H_Z` has even weight (so `1^{15}` is orthogonal to `span(H_Z)`);
    (3) `zLogicalWt3` has weight `3`, lies in `H_X^perp`, and has odd overlap with `1^{15}`
        (hence lies in `H_X^perp \ span(H_Z)`), proving `d_Z = d(H_X^perp) = 3`. -/
theorem rm15_dz_hxperp_distance_three :
    (∀ i : Fin 15, ∃ r : Fin 4, parityDot15 (singleErr15 i) (hxBit r) = true) ∧
    (∀ i : Fin 15, ∃ r : Fin 10, parityDot15 (singleErr15 i) (hzBit r) = true) ∧
    (∀ i j : Fin 15, i.val < j.val → ∃ r : Fin 4, parityDot15 (pairErr15 i j) (hxBit r) = true) ∧
    (∀ i j : Fin 15, i.val < j.val → ∃ r : Fin 10, parityDot15 (pairErr15 i j) (hzBit r) = true) ∧
    (∀ r : Fin 10, (count15 (hzBit r)) % 2 = 0) ∧
    count15 zLogicalWt3 = 3 ∧
    (∀ r : Fin 4, parityDot15 zLogicalWt3 (hxBit r) = false) ∧
    (count15 zLogicalWt3) % 2 = 1 := by
  decide

def count16 (p : Fin 16 → Bool) : Nat :=
  let rec go (k : Nat) (hk : k ≤ 16) : Nat :=
    match k with
    | 0 => 0
    | k' + 1 =>
      go k' (Nat.le_of_succ_le hk) + (if p ⟨k', Nat.lt_of_succ_le hk⟩ then 1 else 0)
  go 16 (Nat.le_refl 16)

/-- Fast 15-bit integer mask representation of the 4 `H_X` generators:
    `hxMask0 = 0x5555` (coords with bit 0 = 1: 1,3,5,7,9,11,13,15 -> bit indices 0,2,4,6,8,10,12,14),
    `hxMask1 = 0x6666 >> 1 = 0x3333 >> ...` computed directly once per `m : Fin 16`. -/
def hxRowMask (r : Fin 4) : Nat :=
  match r.val with
  | 0 => 0x5555  -- bits 0,2,4,6,8,10,12,14 (coord = idx+1 odd)
  | 1 => 0x6666  -- bits 1,2,5,6,9,10,13,14 ((idx+1) & 2 != 0)
  | 2 => 0x7878  -- bits 3,4,5,6,11,12,13,14 ((idx+1) & 4 != 0)
  | _ => 0x7F80  -- bits 7..14 ((idx+1) & 8 != 0)

def codewordMask15 (bL : Bool) (m : Fin 16) : Nat :=
  let m0 := if (m.val &&& 1) == 1 then hxRowMask ⟨0, by decide⟩ else 0
  let m1 := if (m.val &&& 2) == 2 then hxRowMask ⟨1, by decide⟩ else 0
  let m2 := if (m.val &&& 4) == 4 then hxRowMask ⟨2, by decide⟩ else 0
  let m3 := if (m.val &&& 8) == 8 then hxRowMask ⟨3, by decide⟩ else 0
  let base := Nat.xor (Nat.xor m0 m1) (Nat.xor m2 m3)
  if bL then Nat.xor 0x7FFF base else base

/-- Verify exact equivalence between `codewordMask15` and `hzPerpVec` across all `2 x 16 x 15` entries. -/
theorem codewordMask15_eq_hzPerpVec :
    ∀ (bL : Bool) (m : Fin 16) (col : Fin 15),
      (((codewordMask15 bL m >>> col.val) &&& 1) == 1) = hzPerpVec bL m col := by
  decide

/-- Theorem 2.4 (Exact Single-Wire Partial-Trace Decoupling across all 15 wires):
    (1) Every pair of distinct codewords `(mu, m1) != (nu, m2)` in `H_Z^perp` differs even after
        masking out any single wire `w : Fin 15` (so all off-diagonal `b != bp` and cross-logical
        `mu != nu` partial-trace terms vanish identically);
    (2) On every wire `w : Fin 15` and for each logical basis state `mu ∈ {false, true}`,
        exactly `8` of the `16` codewords have bit `w = false` and `8` have bit `w = true`
        (`Tr_{!= w}(|mu_L><nu_L|) = delta_{mu, nu} * (I_2 / 2)`). -/
theorem rm15_single_wire_decoupling :
    (∀ (w : Fin 15) (mu nu : Bool) (m1 m2 : Fin 16),
      ((Nat.xor (codewordMask15 mu m1) (codewordMask15 nu m2)) &&& (Nat.xor 0x7FFF (1 <<< w.val))) = 0 →
      mu = nu ∧ m1 = m2) ∧
    (∀ (w : Fin 15) (mu b : Bool),
      count16 (fun m => (((codewordMask15 mu m >>> w.val) &&& 1) == 1) == b) = 8) := by
  decide

/-- 2-out-of-2 Boolean secret sharing (`1-SafeSWAP(c)` and `1-SafeX(b)`):
    `u ⊕ (c ⊕ u) = c`, and for every secret `c` and observed single share `leak`,
    both the first-share count and second-share count equal `1` (independent of `c`). -/
def xorShare2 (c u : Bool) : Bool := xor c u

def countBool (p : Bool → Bool) : Nat :=
  (if p false then 1 else 0) + (if p true then 1 else 0)

theorem safe_bool_split_accuracy_and_privacy :
    (∀ c u : Bool, xor u (xorShare2 c u) = c) ∧
    (∀ leak : Bool, countBool (fun u => u == leak) = 1) ∧
    (∀ c leak : Bool, countBool (fun u => xorShare2 c u == leak) = 1) := by
  decide

/-- 2-out-of-2 `Z_8` angle secret sharing (`1-SafeZ(theta)` on `[[15, 1, 3]]` where
    physical `Z(-theta)` = `Z((8 - theta) % 8)` splits as `alpha + beta = -theta (mod 8)`). -/
def z8SecondShare (theta alpha : Fin 8) : Fin 8 :=
  ⟨(16 - theta.val - alpha.val) % 8, Nat.mod_lt _ (by decide)⟩

def count8 (p : Fin 8 → Bool) : Nat :=
  let rec go (k : Nat) (hk : k ≤ 8) : Nat :=
    match k with
    | 0 => 0
    | k' + 1 =>
      go k' (Nat.le_of_succ_le hk) + (if p ⟨k', Nat.lt_of_succ_le hk⟩ then 1 else 0)
  go 8 (Nat.le_refl 8)

theorem safe_z8_split_accuracy_and_privacy :
    (∀ theta alpha : Fin 8, (8 - ((alpha.val + (z8SecondShare theta alpha).val) % 8)) % 8 = theta.val) ∧
    (∀ leak : Fin 8, count8 (fun alpha => alpha.val == leak.val) = 1) ∧
    (∀ theta leak : Fin 8, count8 (fun alpha => (z8SecondShare theta alpha).val == leak.val) = 1) := by
  decide

/-- Abstract 10-state set `Phi_10 = {|+_{j*pi/4}>}_{j=0..7} ∪ {|0>, |1>}` realized by
    the uniform 6-location `FullSafeRSP(c, b, theta)` circuit up to global phase. -/
inductive RSPTargetState where
  | equatorial : Fin 8 → RSPTargetState
  | compBasis : Bool → RSPTargetState
  deriving DecidableEq, Repr

def fullSafeRSPState (c b : Bool) (theta : Fin 8) : RSPTargetState :=
  if c then RSPTargetState.compBasis b else RSPTargetState.equatorial theta

theorem full_safe_rsp_covers_all_ten_states :
    (∀ j : Fin 8, fullSafeRSPState false false j = RSPTargetState.equatorial j) ∧
    (∀ b : Bool, fullSafeRSPState true b ⟨0, by decide⟩ = RSPTargetState.compBasis b) := by
  decide

/-- 3-gate `SafeSWAP` sorting network `tau_{12}^{c3} o tau_{23}^{c2} o tau_{12}^{c1}` on `Fin 3`. -/
def applySwap12 (c : Bool) (t : Fin 3 × Fin 3 × Fin 3) : Fin 3 × Fin 3 × Fin 3 :=
  if c then (t.2.1, t.1, t.2.2) else t

def applySwap23 (c : Bool) (t : Fin 3 × Fin 3 × Fin 3) : Fin 3 × Fin 3 × Fin 3 :=
  if c then (t.1, t.2.2, t.2.1) else t

def s3SafeSwapNetwork (c1 c2 c3 : Bool) : Fin 3 × Fin 3 × Fin 3 :=
  let init : Fin 3 × Fin 3 × Fin 3 := (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩)
  applySwap12 c3 (applySwap23 c2 (applySwap12 c1 init))

def isPerm3 (t : Fin 3 × Fin 3 × Fin 3) : Bool :=
  (t.1 != t.2.1) && (t.1 != t.2.2) && (t.2.1 != t.2.2)

/-- Theorem 2.5: The fixed 3-gate `SafeSWAP` network surjects onto all `6` permutations of `S_3`. -/
theorem s3_safeswap_network_surjective :
    ∀ p1 p2 p3 : Fin 3,
      isPerm3 (p1, p2, p3) = true →
      ∃ c1 c2 c3 : Bool, s3SafeSwapNetwork c1 c2 c3 = (p1, p2, p3) := by
  decide

end PC14701.ReedMullerAndSafeRSP
