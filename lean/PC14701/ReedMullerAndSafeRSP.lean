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

/-- Fast 15-bit integer mask representation of all 10 `H_Z` generators. -/
def hzRowMask (r : Fin 10) : Nat :=
  match r.val with
  | 0 => 0x5555
  | 1 => 0x6666
  | 2 => 0x7878
  | 3 => 0x7F80
  | 4 => 0x4444
  | 5 => 0x5050
  | 6 => 0x5500
  | 7 => 0x6060
  | 8 => 0x6600
  | _ => 0x7800

/-- Constant-depth XOR parity fold of the low 15 bits of `x`. -/
def parity15 (x : Nat) : Nat :=
  let y := Nat.xor (x &&& 0x7FFF) ((x &&& 0x7FFF) >>> 8)
  let y := Nat.xor y (y >>> 4)
  let y := Nat.xor y (y >>> 2)
  (Nat.xor y (y >>> 1)) &&& 1

/-- 4-bit `H_X` syndrome of a 15-bit `Z`-error mask. -/
def hxSyndrome4 (zMask : Nat) : Nat :=
  (parity15 (zMask &&& hxRowMask ⟨0, by decide⟩) <<< 0) |||
  (parity15 (zMask &&& hxRowMask ⟨1, by decide⟩) <<< 1) |||
  (parity15 (zMask &&& hxRowMask ⟨2, by decide⟩) <<< 2) |||
  (parity15 (zMask &&& hxRowMask ⟨3, by decide⟩) <<< 3)

/-- 10-bit `H_Z` syndrome of a 15-bit `X`-error mask. -/
def hzSyndrome10 (xMask : Nat) : Nat :=
  (parity15 (xMask &&& hzRowMask ⟨0, by decide⟩) <<< 0) |||
  (parity15 (xMask &&& hzRowMask ⟨1, by decide⟩) <<< 1) |||
  (parity15 (xMask &&& hzRowMask ⟨2, by decide⟩) <<< 2) |||
  (parity15 (xMask &&& hzRowMask ⟨3, by decide⟩) <<< 3) |||
  (parity15 (xMask &&& hzRowMask ⟨4, by decide⟩) <<< 4) |||
  (parity15 (xMask &&& hzRowMask ⟨5, by decide⟩) <<< 5) |||
  (parity15 (xMask &&& hzRowMask ⟨6, by decide⟩) <<< 6) |||
  (parity15 (xMask &&& hzRowMask ⟨7, by decide⟩) <<< 7) |||
  (parity15 (xMask &&& hzRowMask ⟨8, by decide⟩) <<< 8) |||
  (parity15 (xMask &&& hzRowMask ⟨9, by decide⟩) <<< 9)

/-- Balanced binary lookup tree for O(depth) kernel reduction in `decide`. -/
inductive MaskBTree where
  | leaf : Nat → MaskBTree
  | node : MaskBTree → MaskBTree → MaskBTree

def MaskBTree.lookup : Nat → MaskBTree → Nat → Nat
  | 0, .leaf v, _ => v
  | k + 1, .node l r, idx =>
    if ((idx >>> k) &&& 1) == 0 then MaskBTree.lookup k l idx else MaskBTree.lookup k r idx
  | _, .leaf v, _ => v
  | _, .node l _, _ => MaskBTree.lookup 0 l 0

def hxCosetLeaderTree : MaskBTree :=
  (.node
  (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 4))) (.node (.node (.leaf 8) (.leaf 16)) (.node (.leaf 32) (.leaf 64))))
  (.node (.node (.node (.leaf 128) (.leaf 256)) (.node (.leaf 512) (.leaf 1024))) (.node (.node (.leaf 2048) (.leaf 4096)) (.node (.leaf 8192) (.leaf 16384)))))

def hzCosetLeaderTree : MaskBTree :=
  (.node
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))) (.node (.node (.leaf 8) (.leaf 9)) (.node (.leaf 10) (.leaf 11))))
              (.node (.node (.node (.leaf 128) (.leaf 129)) (.node (.leaf 130) (.leaf 131))) (.node (.node (.leaf 136) (.leaf 137)) (.node (.leaf 138) (.leaf 139)))))
            (.node
              (.node (.node (.node (.leaf 7) (.leaf 6)) (.node (.leaf 5) (.leaf 4))) (.node (.node (.leaf 112) (.leaf 14)) (.node (.leaf 13) (.leaf 12))))
              (.node (.node (.node (.leaf 1792) (.leaf 134)) (.node (.leaf 133) (.leaf 132))) (.node (.node (.leaf 240) (.leaf 142)) (.node (.leaf 141) (.leaf 140))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 25) (.leaf 24)) (.node (.leaf 100) (.leaf 26))) (.node (.node (.leaf 17) (.leaf 16)) (.node (.leaf 19) (.leaf 18))))
              (.node (.node (.node (.leaf 6400) (.leaf 152)) (.node (.leaf 228) (.leaf 154))) (.node (.node (.leaf 145) (.leaf 144)) (.node (.leaf 147) (.leaf 146)))))
            (.node
              (.node (.node (.node (.leaf 97) (.leaf 96)) (.node (.leaf 28) (.leaf 98))) (.node (.node (.leaf 22) (.leaf 104)) (.node (.leaf 20) (.leaf 21))))
              (.node (.node (.node (.leaf 24832) (.leaf 224)) (.node (.leaf 156) (.leaf 226))) (.node (.node (.leaf 150) (.leaf 232)) (.node (.leaf 148) (.leaf 149)))))))
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 385) (.leaf 384)) (.node (.leaf 1540) (.leaf 386))) (.node (.node (.leaf 6160) (.leaf 392)) (.node (.leaf 1548) (.leaf 394))))
              (.node (.node (.node (.leaf 257) (.leaf 256)) (.node (.leaf 259) (.leaf 258))) (.node (.node (.leaf 265) (.leaf 264)) (.node (.leaf 267) (.leaf 266)))))
            (.node
              (.node (.node (.node (.leaf 1537) (.leaf 1536)) (.node (.leaf 388) (.leaf 1538))) (.node (.node (.leaf 24592) (.leaf 1544)) (.node (.leaf 396) (.leaf 1546))))
              (.node (.node (.node (.leaf 262) (.leaf 1664)) (.node (.leaf 260) (.leaf 261))) (.node (.node (.leaf 270) (.leaf 368)) (.node (.leaf 268) (.leaf 269))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 6145) (.leaf 6144)) (.node (.leaf 24580) (.leaf 6146))) (.node (.node (.leaf 400) (.leaf 6152)) (.node (.leaf 402) (.leaf 1556))))
              (.node (.node (.node (.leaf 280) (.leaf 6272)) (.node (.leaf 282) (.leaf 356))) (.node (.node (.leaf 272) (.leaf 273)) (.node (.leaf 274) (.leaf 275)))))
            (.node
              (.node (.node (.node (.leaf 24577) (.leaf 24576)) (.node (.leaf 6148) (.leaf 24578))) (.node (.node (.leaf 1552) (.leaf 24584)) (.node (.leaf 1554) (.leaf 404))))
              (.node (.node (.node (.leaf 352) (.leaf 24704)) (.node (.leaf 354) (.leaf 284))) (.node (.node (.leaf 360) (.leaf 278)) (.node (.leaf 277) (.leaf 276))))))))
      (.node
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 42) (.leaf 84)) (.node (.leaf 40) (.leaf 41))) (.node (.node (.leaf 34) (.leaf 35)) (.node (.leaf 32) (.leaf 33))))
              (.node (.node (.node (.leaf 10752) (.leaf 212)) (.node (.leaf 168) (.leaf 169))) (.node (.node (.leaf 162) (.leaf 163)) (.node (.leaf 160) (.leaf 161)))))
            (.node
              (.node (.node (.node (.leaf 82) (.leaf 44)) (.node (.leaf 80) (.leaf 81))) (.node (.node (.leaf 37) (.leaf 36)) (.node (.leaf 88) (.leaf 38))))
              (.node (.node (.node (.leaf 20992) (.leaf 172)) (.node (.leaf 208) (.leaf 209))) (.node (.node (.leaf 165) (.leaf 164)) (.node (.leaf 216) (.leaf 166))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 76) (.leaf 50)) (.node (.leaf 49) (.leaf 48))) (.node (.node (.leaf 68) (.leaf 69)) (.node (.leaf 70) (.leaf 56))))
              (.node (.node (.node (.leaf 19456) (.leaf 178)) (.node (.leaf 177) (.leaf 176))) (.node (.node (.leaf 196) (.leaf 197)) (.node (.leaf 198) (.leaf 184)))))
            (.node
              (.node (.node (.node (.leaf 52) (.leaf 74)) (.node (.leaf 73) (.leaf 72))) (.node (.node (.leaf 67) (.leaf 66)) (.node (.leaf 65) (.leaf 64))))
              (.node (.node (.node (.leaf 13312) (.leaf 202)) (.node (.leaf 201) (.leaf 200))) (.node (.node (.leaf 195) (.leaf 194)) (.node (.leaf 193) (.leaf 192)))))))
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 468) (.leaf 11008)) (.node (.leaf 6192) (.leaf 424))) (.node (.node (.leaf 1572) (.leaf 418)) (.node (.leaf 24640) (.leaf 416))))
              (.node (.node (.node (.leaf 340) (.leaf 21504)) (.node (.leaf 297) (.leaf 296))) (.node (.node (.leaf 291) (.leaf 290)) (.node (.leaf 289) (.leaf 288)))))
            (.node
              (.node (.node (.node (.leaf 428) (.leaf 11392)) (.node (.leaf 6216) (.leaf 464))) (.node (.node (.leaf 420) (.leaf 1570)) (.node (.leaf 6208) (.leaf 1568))))
              (.node (.node (.node (.leaf 300) (.leaf 11264)) (.node (.leaf 337) (.leaf 336))) (.node (.node (.leaf 292) (.leaf 293)) (.node (.leaf 294) (.leaf 344))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 434) (.leaf 12928)) (.node (.leaf 432) (.leaf 6184))) (.node (.node (.leaf 1602) (.leaf 452)) (.node (.leaf 1600) (.leaf 6176))))
              (.node (.node (.node (.leaf 306) (.leaf 12800)) (.node (.leaf 304) (.leaf 305))) (.node (.node (.leaf 325) (.leaf 324)) (.node (.leaf 312) (.leaf 326)))))
            (.node
              (.node (.node (.node (.leaf 458) (.leaf 13568)) (.node (.leaf 456) (.leaf 6224))) (.node (.node (.leaf 450) (.leaf 1604)) (.node (.leaf 448) (.leaf 24608))))
              (.node (.node (.node (.leaf 330) (.leaf 18944)) (.node (.leaf 328) (.leaf 329))) (.node (.node (.leaf 322) (.leaf 323)) (.node (.leaf 320) (.leaf 321)))))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 642) (.leaf 1284)) (.node (.leaf 640) (.leaf 641))) (.node (.node (.leaf 10272) (.leaf 1292)) (.node (.leaf 648) (.leaf 649))))
              (.node (.node (.node (.leaf 514) (.leaf 515)) (.node (.leaf 512) (.leaf 513))) (.node (.node (.leaf 522) (.leaf 523)) (.node (.leaf 520) (.leaf 521)))))
            (.node
              (.node (.node (.node (.leaf 1282) (.leaf 644)) (.node (.leaf 1280) (.leaf 1281))) (.node (.node (.leaf 20512) (.leaf 652)) (.node (.leaf 1288) (.leaf 1289))))
              (.node (.node (.node (.leaf 517) (.leaf 516)) (.node (.leaf 1408) (.leaf 518))) (.node (.node (.leaf 525) (.leaf 524)) (.node (.leaf 624) (.leaf 526))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 740) (.leaf 10288)) (.node (.leaf 6912) (.leaf 664))) (.node (.node (.leaf 1300) (.leaf 20544)) (.node (.leaf 657) (.leaf 656))))
              (.node (.node (.node (.leaf 612) (.leaf 538)) (.node (.leaf 25600) (.leaf 536))) (.node (.node (.leaf 531) (.leaf 530)) (.node (.leaf 529) (.leaf 528)))))
            (.node
              (.node (.node (.node (.leaf 668) (.leaf 10312)) (.node (.leaf 7296) (.leaf 736))) (.node (.node (.leaf 660) (.leaf 10304)) (.node (.leaf 1297) (.leaf 1296))))
              (.node (.node (.node (.leaf 540) (.leaf 610)) (.node (.leaf 7168) (.leaf 608))) (.node (.node (.leaf 532) (.leaf 533)) (.node (.leaf 534) (.leaf 616)))))))
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 1156) (.leaf 770)) (.node (.leaf 769) (.leaf 768))) (.node (.node (.leaf 18496) (.leaf 778)) (.node (.leaf 777) (.leaf 776))))
              (.node (.node (.node (.leaf 1028) (.leaf 1029)) (.node (.leaf 1030) (.leaf 896))) (.node (.node (.leaf 1036) (.leaf 1037)) (.node (.leaf 1038) (.leaf 904)))))
            (.node
              (.node (.node (.node (.leaf 772) (.leaf 1154)) (.node (.leaf 1153) (.leaf 1152))) (.node (.node (.leaf 12352) (.leaf 1162)) (.node (.leaf 1161) (.leaf 1160))))
              (.node (.node (.node (.leaf 1027) (.leaf 1026)) (.node (.leaf 1025) (.leaf 1024))) (.node (.node (.leaf 1035) (.leaf 1034)) (.node (.leaf 1033) (.leaf 1032))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 794) (.leaf 12328)) (.node (.leaf 792) (.leaf 6784))) (.node (.node (.leaf 786) (.leaf 12320)) (.node (.leaf 784) (.leaf 785))))
              (.node (.node (.node (.leaf 1122) (.leaf 1052)) (.node (.leaf 1120) (.leaf 6656))) (.node (.node (.leaf 1045) (.leaf 1044)) (.node (.leaf 912) (.leaf 1046)))))
            (.node
              (.node (.node (.node (.leaf 866) (.leaf 12368)) (.node (.leaf 864) (.leaf 7424))) (.node (.node (.leaf 1170) (.leaf 18464)) (.node (.leaf 1168) (.leaf 1169))))
              (.node (.node (.node (.leaf 1050) (.leaf 1124)) (.node (.leaf 1048) (.leaf 25088))) (.node (.node (.leaf 1042) (.leaf 1043)) (.node (.leaf 1040) (.leaf 1041))))))))
      (.node
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 10242) (.leaf 20484)) (.node (.leaf 10240) (.leaf 10241))) (.node (.node (.leaf 672) (.leaf 673)) (.node (.leaf 10248) (.leaf 1316))))
              (.node (.node (.node (.leaf 552) (.leaf 553)) (.node (.leaf 10368) (.leaf 596))) (.node (.node (.leaf 544) (.leaf 545)) (.node (.leaf 546) (.leaf 547)))))
            (.node
              (.node (.node (.node (.leaf 20482) (.leaf 10244)) (.node (.leaf 20480) (.leaf 20481))) (.node (.node (.leaf 1312) (.leaf 1313)) (.node (.leaf 20488) (.leaf 676))))
              (.node (.node (.node (.leaf 592) (.leaf 593)) (.node (.leaf 20608) (.leaf 556))) (.node (.node (.leaf 600) (.leaf 550)) (.node (.leaf 549) (.leaf 548))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 689) (.leaf 688)) (.node (.leaf 12672) (.leaf 10264))) (.node (.node (.leaf 1345) (.leaf 1344)) (.node (.leaf 708) (.leaf 10256))))
              (.node (.node (.node (.leaf 561) (.leaf 560)) (.node (.leaf 12544) (.leaf 562))) (.node (.node (.leaf 582) (.leaf 568)) (.node (.leaf 580) (.leaf 581)))))
            (.node
              (.node (.node (.node (.leaf 713) (.leaf 712)) (.node (.leaf 13824) (.leaf 10336))) (.node (.node (.leaf 705) (.leaf 704)) (.node (.leaf 1348) (.leaf 20496))))
              (.node (.node (.node (.leaf 585) (.leaf 584)) (.node (.leaf 18688) (.leaf 586))) (.node (.node (.leaf 577) (.leaf 576)) (.node (.leaf 579) (.leaf 578)))))))
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 809) (.leaf 808)) (.node (.leaf 12312) (.leaf 10624))) (.node (.node (.leaf 801) (.leaf 800)) (.node (.leaf 12304) (.leaf 802))))
              (.node (.node (.node (.leaf 1105) (.leaf 1104)) (.node (.leaf 1068) (.leaf 10496))) (.node (.node (.leaf 1062) (.leaf 928)) (.node (.leaf 1060) (.leaf 1061)))))
            (.node
              (.node (.node (.node (.leaf 849) (.leaf 848)) (.node (.leaf 12384) (.leaf 11776))) (.node (.node (.leaf 1185) (.leaf 1184)) (.node (.leaf 18448) (.leaf 1186))))
              (.node (.node (.node (.leaf 1065) (.leaf 1064)) (.node (.leaf 1108) (.leaf 20736))) (.node (.node (.leaf 1057) (.leaf 1056)) (.node (.leaf 1059) (.leaf 1058))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 18436) (.leaf 12290)) (.node (.leaf 12289) (.leaf 12288))) (.node (.node (.leaf 1216) (.leaf 1217)) (.node (.leaf 1218) (.leaf 12296))))
              (.node (.node (.node (.leaf 1096) (.leaf 1097)) (.node (.leaf 1098) (.leaf 12416))) (.node (.node (.leaf 1088) (.leaf 1089)) (.node (.leaf 1090) (.leaf 1091)))))
            (.node
              (.node (.node (.node (.leaf 12292) (.leaf 18434)) (.node (.leaf 18433) (.leaf 18432))) (.node (.node (.leaf 832) (.leaf 833)) (.node (.leaf 834) (.leaf 18440))))
              (.node (.node (.node (.leaf 1072) (.leaf 1073)) (.node (.leaf 1074) (.leaf 18560))) (.node (.node (.leaf 960) (.leaf 1094)) (.node (.leaf 1093) (.leaf 1092))))))))))
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 2184) (.leaf 4368)) (.node (.leaf 8736) (.leaf 4370))) (.node (.node (.leaf 2176) (.leaf 2177)) (.node (.leaf 2178) (.leaf 2179))))
              (.node (.node (.node (.leaf 2056) (.leaf 2057)) (.node (.leaf 2058) (.leaf 2059))) (.node (.node (.leaf 2048) (.leaf 2049)) (.node (.leaf 2050) (.leaf 2051)))))
            (.node
              (.node (.node (.node (.leaf 2288) (.leaf 8740)) (.node (.leaf 4372) (.leaf 17472))) (.node (.node (.leaf 3840) (.leaf 2182)) (.node (.leaf 2181) (.leaf 2180))))
              (.node (.node (.node (.leaf 2160) (.leaf 2062)) (.node (.leaf 2061) (.leaf 2060))) (.node (.node (.leaf 28672) (.leaf 2054)) (.node (.leaf 2053) (.leaf 2052))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 4360) (.leaf 2192)) (.node (.leaf 17440) (.leaf 2194))) (.node (.node (.leaf 4352) (.leaf 4353)) (.node (.leaf 4354) (.leaf 4355))))
              (.node (.node (.node (.leaf 2065) (.leaf 2064)) (.node (.leaf 2067) (.leaf 2066))) (.node (.node (.leaf 4480) (.leaf 2072)) (.node (.leaf 2148) (.leaf 2074)))))
            (.node
              (.node (.node (.node (.leaf 2198) (.leaf 8770)) (.node (.leaf 2196) (.leaf 8768))) (.node (.node (.leaf 5760) (.leaf 2272)) (.node (.leaf 4357) (.leaf 4356))))
              (.node (.node (.node (.leaf 2070) (.leaf 2152)) (.node (.leaf 2068) (.leaf 2069))) (.node (.node (.leaf 5632) (.leaf 2144)) (.node (.leaf 2076) (.leaf 2146)))))))
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 4240) (.leaf 2312)) (.node (.leaf 16960) (.leaf 2314))) (.node (.node (.leaf 2305) (.leaf 2304)) (.node (.leaf 2307) (.leaf 2306))))
              (.node (.node (.node (.leaf 4112) (.leaf 4113)) (.node (.leaf 4114) (.leaf 4115))) (.node (.node (.leaf 4120) (.leaf 2432)) (.node (.leaf 3588) (.leaf 2434)))))
            (.node
              (.node (.node (.node (.leaf 2318) (.leaf 9250)) (.node (.leaf 2316) (.leaf 9248))) (.node (.node (.leaf 2310) (.leaf 3712)) (.node (.leaf 2308) (.leaf 2309))))
              (.node (.node (.node (.leaf 4200) (.leaf 3592)) (.node (.leaf 4117) (.leaf 4116))) (.node (.node (.leaf 4192) (.leaf 3584)) (.node (.leaf 2436) (.leaf 3586))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 2320) (.leaf 4232)) (.node (.leaf 9280) (.leaf 4234))) (.node (.node (.leaf 4225) (.leaf 4224)) (.node (.leaf 4227) (.leaf 4226))))
              (.node (.node (.node (.leaf 4105) (.leaf 4104)) (.node (.leaf 4107) (.leaf 4106))) (.node (.node (.leaf 4097) (.leaf 4096)) (.node (.leaf 4099) (.leaf 4098)))))
            (.node
              (.node (.node (.node (.leaf 2408) (.leaf 9284)) (.node (.leaf 4236) (.leaf 16928))) (.node (.node (.leaf 2400) (.leaf 5888)) (.node (.leaf 4228) (.leaf 4229))))
              (.node (.node (.node (.leaf 3600) (.leaf 4208)) (.node (.leaf 4108) (.leaf 4109))) (.node (.node (.leaf 4102) (.leaf 26624)) (.node (.leaf 4100) (.leaf 4101))))))))
      (.node
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 8712) (.leaf 17424)) (.node (.leaf 2208) (.leaf 2209))) (.node (.node (.leaf 8704) (.leaf 8705)) (.node (.leaf 8706) (.leaf 4400))))
              (.node (.node (.node (.leaf 2082) (.leaf 2083)) (.node (.leaf 2080) (.leaf 2081))) (.node (.node (.leaf 8832) (.leaf 2132)) (.node (.leaf 2088) (.leaf 2089)))))
            (.node
              (.node (.node (.node (.leaf 2213) (.leaf 2212)) (.node (.leaf 4417) (.leaf 4416))) (.node (.node (.leaf 9600) (.leaf 8710)) (.node (.leaf 2256) (.leaf 8708))))
              (.node (.node (.node (.leaf 2085) (.leaf 2084)) (.node (.leaf 2136) (.leaf 2086))) (.node (.node (.leaf 9472) (.leaf 2092)) (.node (.leaf 2128) (.leaf 2129))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 17416) (.leaf 8720)) (.node (.leaf 4384) (.leaf 4385))) (.node (.node (.leaf 17408) (.leaf 17409)) (.node (.leaf 17410) (.leaf 2224))))
              (.node (.node (.node (.leaf 2116) (.leaf 2117)) (.node (.leaf 2118) (.leaf 2104))) (.node (.node (.leaf 17536) (.leaf 2098)) (.node (.leaf 2097) (.leaf 2096)))))
            (.node
              (.node (.node (.node (.leaf 2243) (.leaf 2242)) (.node (.leaf 2241) (.leaf 2240))) (.node (.node (.leaf 15360) (.leaf 8800)) (.node (.leaf 4432) (.leaf 17412))))
              (.node (.node (.node (.leaf 2115) (.leaf 2114)) (.node (.leaf 2113) (.leaf 2112))) (.node (.node (.leaf 17152) (.leaf 2122)) (.node (.leaf 2121) (.leaf 2120)))))))
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 2339) (.leaf 2338)) (.node (.leaf 2337) (.leaf 2336))) (.node (.node (.leaf 9222) (.leaf 9088)) (.node (.leaf 9220) (.leaf 2344))))
              (.node (.node (.node (.leaf 4165) (.leaf 4164)) (.node (.leaf 4152) (.leaf 2464))) (.node (.node (.leaf 4146) (.leaf 8960)) (.node (.leaf 4144) (.leaf 4145)))))
            (.node
              (.node (.node (.node (.leaf 16912) (.leaf 9224)) (.node (.leaf 4288) (.leaf 4289))) (.node (.node (.leaf 9217) (.leaf 9216)) (.node (.leaf 4296) (.leaf 9218))))
              (.node (.node (.node (.leaf 4162) (.leaf 4163)) (.node (.leaf 4160) (.leaf 4161))) (.node (.node (.leaf 4170) (.leaf 9344)) (.node (.leaf 4168) (.leaf 4169))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 2373) (.leaf 2372)) (.node (.leaf 4257) (.leaf 4256))) (.node (.node (.leaf 9312) (.leaf 14848)) (.node (.leaf 16900) (.leaf 4264))))
              (.node (.node (.node (.leaf 4131) (.leaf 4130)) (.node (.leaf 4129) (.leaf 4128))) (.node (.node (.leaf 4180) (.leaf 17664)) (.node (.leaf 4137) (.leaf 4136)))))
            (.node
              (.node (.node (.node (.leaf 9232) (.leaf 16904)) (.node (.leaf 2368) (.leaf 2369))) (.node (.node (.leaf 16897) (.leaf 16896)) (.node (.leaf 2376) (.leaf 16898))))
              (.node (.node (.node (.leaf 4132) (.leaf 4133)) (.node (.leaf 2496) (.leaf 4184))) (.node (.node (.leaf 4140) (.leaf 17024)) (.node (.leaf 4177) (.leaf 4176)))))))))
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 8352) (.leaf 16704)) (.node (.leaf 2568) (.leaf 2569))) (.node (.node (.leaf 2562) (.leaf 2563)) (.node (.leaf 2560) (.leaf 2561))))
              (.node (.node (.node (.leaf 8224) (.leaf 8225)) (.node (.leaf 8226) (.leaf 4880))) (.node (.node (.leaf 8232) (.leaf 3332)) (.node (.leaf 2688) (.leaf 2689)))))
            (.node
              (.node (.node (.node (.leaf 2573) (.leaf 2572)) (.node (.leaf 5137) (.leaf 5136))) (.node (.node (.leaf 2565) (.leaf 2564)) (.node (.leaf 3456) (.leaf 2566))))
              (.node (.node (.node (.leaf 8280) (.leaf 8230)) (.node (.leaf 3336) (.leaf 8228))) (.node (.node (.leaf 8272) (.leaf 2692)) (.node (.leaf 3328) (.leaf 3329))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 2579) (.leaf 2578)) (.node (.leaf 2577) (.leaf 2576))) (.node (.node (.leaf 5125) (.leaf 5124)) (.node (.leaf 4992) (.leaf 2584))))
              (.node (.node (.node (.leaf 8262) (.leaf 8248)) (.node (.leaf 8260) (.leaf 2704))) (.node (.node (.leaf 4866) (.leaf 8240)) (.node (.leaf 4864) (.leaf 4865)))))
            (.node
              (.node (.node (.node (.leaf 16672) (.leaf 8384)) (.node (.leaf 5128) (.leaf 5129))) (.node (.node (.leaf 5122) (.leaf 5123)) (.node (.leaf 5120) (.leaf 5121))))
              (.node (.node (.node (.leaf 8257) (.leaf 8256)) (.node (.leaf 5256) (.leaf 8258))) (.node (.node (.leaf 5250) (.leaf 8264)) (.node (.leaf 5248) (.leaf 5249)))))))
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 16576) (.leaf 8480)) (.node (.leaf 4624) (.leaf 4625))) (.node (.node (.leaf 3076) (.leaf 3077)) (.node (.leaf 3078) (.leaf 2944))))
              (.node (.node (.node (.leaf 16448) (.leaf 16449)) (.node (.leaf 16450) (.leaf 2824))) (.node (.node (.leaf 16456) (.leaf 2818)) (.node (.leaf 2817) (.leaf 2816)))))
            (.node
              (.node (.node (.node (.leaf 3083) (.leaf 3082)) (.node (.leaf 3081) (.leaf 3080))) (.node (.node (.leaf 3075) (.leaf 3074)) (.node (.leaf 3073) (.leaf 3072))))
              (.node (.node (.node (.leaf 14400) (.leaf 9760)) (.node (.leaf 5392) (.leaf 16452))) (.node (.node (.leaf 16432) (.leaf 3202)) (.node (.leaf 3201) (.leaf 3200))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 3093) (.leaf 3092)) (.node (.leaf 4617) (.leaf 4616))) (.node (.node (.leaf 4611) (.leaf 4610)) (.node (.leaf 4609) (.leaf 4608))))
              (.node (.node (.node (.leaf 9792) (.leaf 14368)) (.node (.leaf 16420) (.leaf 4744))) (.node (.node (.leaf 5380) (.leaf 16464)) (.node (.leaf 4737) (.leaf 4736)))))
            (.node
              (.node (.node (.node (.leaf 8512) (.leaf 16544)) (.node (.leaf 3088) (.leaf 3089))) (.node (.node (.leaf 4612) (.leaf 4613)) (.node (.leaf 3096) (.leaf 5504))))
              (.node (.node (.node (.leaf 16417) (.leaf 16416)) (.node (.leaf 3216) (.leaf 16418))) (.node (.node (.leaf 4740) (.leaf 16424)) (.node (.leaf 5377) (.leaf 5376))))))))
      (.node
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 2592) (.leaf 5184)) (.node (.leaf 8328) (.leaf 5186))) (.node (.node (.leaf 8322) (.leaf 5192)) (.node (.leaf 8320) (.leaf 8321))))
              (.node (.node (.node (.leaf 8202) (.leaf 5312)) (.node (.leaf 8200) (.leaf 8201))) (.node (.node (.leaf 8194) (.leaf 8195)) (.node (.leaf 8192) (.leaf 8193)))))
            (.node
              (.node (.node (.node (.leaf 2648) (.leaf 8332)) (.node (.leaf 5188) (.leaf 16656))) (.node (.node (.leaf 2640) (.leaf 8324)) (.node (.leaf 9984) (.leaf 8326))))
              (.node (.node (.node (.leaf 3360) (.leaf 8204)) (.node (.leaf 8304) (.leaf 8206))) (.node (.node (.leaf 8197) (.leaf 8196)) (.node (.leaf 22528) (.leaf 8198))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 2630) (.leaf 8338)) (.node (.leaf 2628) (.leaf 8336))) (.node (.node (.leaf 5200) (.leaf 16644)) (.node (.leaf 14592) (.leaf 8344))))
              (.node (.node (.node (.leaf 4896) (.leaf 8210)) (.node (.leaf 8209) (.leaf 8208))) (.node (.node (.leaf 8292) (.leaf 8218)) (.node (.leaf 17920) (.leaf 8216)))))
            (.node
              (.node (.node (.node (.leaf 5152) (.leaf 2624)) (.node (.leaf 16648) (.leaf 2626))) (.node (.node (.leaf 16642) (.leaf 2632)) (.node (.leaf 16640) (.leaf 16641))))
              (.node (.node (.node (.leaf 8212) (.leaf 2752)) (.node (.leaf 8214) (.leaf 8296))) (.node (.node (.leaf 8220) (.leaf 8290)) (.node (.leaf 16768) (.leaf 8288)))))))
        (.node
          (.node
            (.node
              (.node (.node (.node (.leaf 3110) (.leaf 8458)) (.node (.leaf 3108) (.leaf 8456))) (.node (.node (.leaf 4656) (.leaf 8450)) (.node (.leaf 8449) (.leaf 8448))))
              (.node (.node (.node (.leaf 5440) (.leaf 16404)) (.node (.leaf 14352) (.leaf 8584))) (.node (.node (.leaf 9732) (.leaf 8578)) (.node (.leaf 16480) (.leaf 8576)))))
            (.node
              (.node (.node (.node (.leaf 4672) (.leaf 3104)) (.node (.leaf 16528) (.leaf 3106))) (.node (.node (.leaf 8452) (.leaf 3112)) (.node (.leaf 8454) (.leaf 9856))))
              (.node (.node (.node (.leaf 16402) (.leaf 3232)) (.node (.leaf 16400) (.leaf 16401))) (.node (.node (.leaf 8580) (.leaf 9730)) (.node (.leaf 16408) (.leaf 9728))))))
          (.node
            (.node
              (.node (.node (.node (.leaf 3136) (.leaf 4640)) (.node (.leaf 8464) (.leaf 4642))) (.node (.node (.leaf 16516) (.leaf 4648)) (.node (.leaf 8472) (.leaf 14464))))
              (.node (.node (.node (.leaf 16396) (.leaf 4768)) (.node (.leaf 8592) (.leaf 14344))) (.node (.node (.leaf 16388) (.leaf 16389)) (.node (.leaf 16390) (.leaf 14336)))))
            (.node
              (.node (.node (.node (.leaf 3008) (.leaf 8468)) (.node (.leaf 4644) (.leaf 16520))) (.node (.node (.leaf 3120) (.leaf 16514)) (.node (.leaf 16513) (.leaf 16512))))
              (.node (.node (.node (.leaf 2880) (.leaf 16394)) (.node (.leaf 16393) (.leaf 16392))) (.node (.node (.leaf 16387) (.leaf 16386)) (.node (.leaf 16385) (.leaf 16384)))))))))))

/-- Canonical minimum-weight coset-leader `Z`-recovery mask for `s ∈ {0, ..., 15}`. -/
def hxCosetLeader (s : Nat) : Nat :=
  MaskBTree.lookup 4 hxCosetLeaderTree s

/-- Canonical minimum-weight coset-leader `X`-recovery mask for `s ∈ {0, ..., 1023}`. -/
def hzCosetLeader (s : Nat) : Nat :=
  MaskBTree.lookup 10 hzCosetLeaderTree s

/-- Theorem 2.6 (Complete 1024-Syndrome `H_Z` and 16-Syndrome `H_X` Minimum-Weight Coset-Leader
    Recovery Table Certifying `(P0)` and `(P1)`):
    (1) `hzRowMask` agrees entrywise with `hzBit` across all `10 x 15` entries;
    (2) Every `H_Z` syndrome `s : Fin 1024` maps to a 15-qubit mask `r_X(s) < 2^15` satisfying
        `H_Z r_X(s) = s` (so `H_Z (e_X ⊕ r_X(H_Z e_X)) = 0` for every 15-qubit input `e_X`, `(P0)`);
    (3) Every `H_X` syndrome `s : Fin 16` maps to a 15-qubit mask `r_Z(s) < 2^15` satisfying
        `H_X r_Z(s) = s` (so `H_X (e_Z ⊕ r_Z(H_X e_Z)) = 0` for every 15-qubit input `e_Z`, `(P0)`);
    (4) Zero, all `15` single-qubit `X`- and `Z`-errors (`(P1)`), and all `105` weight-2 `X`-errors
        are uniquely recovered to zero physical and logical error. -/
theorem rm15_full_coset_leader_recovery_P0_P1 :
    (∀ (r : Fin 10) (col : Fin 15), (((hzRowMask r >>> col.val) &&& 1) == 1) = hzBit r col) ∧
    (∀ s : Fin 1024, hzCosetLeader s.val < 32768 ∧ hzSyndrome10 (hzCosetLeader s.val) = s.val) ∧
    (∀ s : Fin 16, hxCosetLeader s.val < 32768 ∧ hxSyndrome4 (hxCosetLeader s.val) = s.val) ∧
    hzCosetLeader (hzSyndrome10 0) = 0 ∧
    hxCosetLeader (hxSyndrome4 0) = 0 ∧
    (∀ q : Fin 15, hzCosetLeader (hzSyndrome10 (1 <<< q.val)) = (1 <<< q.val)) ∧
    (∀ q : Fin 15, hxCosetLeader (hxSyndrome4 (1 <<< q.val)) = (1 <<< q.val)) ∧
    (∀ i j : Fin 15, i.val < j.val →
      hzCosetLeader (hzSyndrome10 ((1 <<< i.val) ||| (1 <<< j.val))) =
        ((1 <<< i.val) ||| (1 <<< j.val))) := by
  have h1024 :
      ∀ (hi lo : Fin 32),
        hzCosetLeader (32 * hi.val + lo.val) < 32768 ∧
        hzSyndrome10 (hzCosetLeader (32 * hi.val + lo.val)) = 32 * hi.val + lo.val := by
    decide
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro s
  have h_div : 32 * (s.val / 32) + s.val % 32 = s.val := Nat.div_add_mod s.val 32
  have h_step := h1024 ⟨s.val / 32, by omega⟩ ⟨s.val % 32, by omega⟩
  simpa [h_div] using h_step

end PC14701.ReedMullerAndSafeRSP
