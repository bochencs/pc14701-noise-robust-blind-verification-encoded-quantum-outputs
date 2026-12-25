# PC-14701: Noise-Robust Blind Verification with Encoded Quantum Outputs

**Author:** Bo Chen (University of Hong Kong)  
**Claim:** `full solution` (resolving both the official dummyless-extension entry point and the open positive-threshold composable encoded-quantum-output question of `PC-14701` / `PC-014701`, posed from Kapourniotis, Leichtle, Music, and Ollivier, `arXiv:2510.03227`, and Ollivier, `arXiv:2607.03983`).

## Summary of Results

1. **Three-Part Breakdown of Dummyless Single-Plane SDQC for Quantum Outputs (Theorem 1 — Official Entry Point):**
   - *Theorem 1(a) (Server-Measured Blindness vs. Output-Support Dilemma):* Across all open MBQC graphs $G = (V, E, I, O)$ with $O \neq \emptyset$, leaving $O$ unmeasured in computation rounds restricts blind server-measured dummyless tests to $\mathcal{W}_{V \setminus O} = \{W \subseteq V \setminus O : N_G^{\mathrm{odd}}(W) = \emptyset\}$, every element of which acts as $I_O$ on $O$ and detects output-supported deviations with probability $0$.
   - *Theorem 1(b) (Collapse of the Odd-Degree Reflection Invariance $E^*$ Across Empty-Odd-Neighborhood Tests):* Restricting to empty-odd-neighborhood ($I/X/Y$-only) stabilizer tests $W \in \mathcal{W} = \{W \subseteq V : N_G^{\mathrm{odd}}(W) = \emptyset\}$, universal simple-graph handshake-cut parity forces $|W \cap V_{\mathrm{odd}(G)}| \equiv 0 \pmod 2$. Consequently, the odd-degree Pauli operator $E^* = \prod_{v \in V_{\mathrm{odd}(G)}} Z_v$—harmless in classical-output MBQC (`arXiv:2303.08865`, Lemma 3)—passes $100\%$ of empty-odd-neighborhood tests $W \in \mathcal{W}$ with probability $1$ while inflicting an undetected logical $\bar{Z}$ phase error ($|+_L\rangle \mapsto |-_L\rangle$, trace distance $1$) on odd-degree wires and odd-length CSS output blocks (`[[7, 1, 3]]`, `[[15, 1, 3]]`). As noted in Remark 2.1, when the verifier measures returned outputs $O$ locally (allowing local $Z$-basis measurements on $O$), tests with $\emptyset \neq N_G^{\mathrm{odd}}(W) \subseteq O$ obey $S_W E^* = (-1)^{|N_G^{\mathrm{odd}}(W)|} E^* S_W$ and need no dummy states (for instance, $S_{\{0\}} = X_0 Z_1$ on the 2-vertex wire $|+\rangle^{\otimes 2}$ detects $E^* = Z_0 Z_1$ with probability $1$), but destructive testing on $O$ still forces multi-round cut-and-choose subject to Theorem 1(c).
   - *Theorem 1(c) (Universal Vandermonde–Dicke Lower Bound Against Multi-Round Quantum Combiners):* Even on Eulerian graphs ($V_{\mathrm{odd}(G)} = \emptyset$), an exact four-phase Vandermonde identity proves that every circuit-oblivious linear CPTP combiner $\mathcal{M}$ satisfying $\mathcal{M}(|\psi\rangle\langle\psi|^{\otimes d}) = |\psi\rangle\langle\psi|$ maps the weight-$1$ Dicke state $|D_1^{(d)}\rangle\langle D_1^{(d)}|$ to $(1 - 1/d)|0\rangle\langle 0| + (1/d)|1\rangle\langle 1| \oplus 0_{\mathrm{Abort}}$, forcing $\ge \frac{1}{dN} \ge \frac{1}{N^2}$ erroneous accepted output weight under a single-round guess even at $w = 0$ and $\Omega(N^{-1/2})$ trace error under i.i.d. $1/\sqrt{N}$ rotations.
2. **Leak- and Fault-Tolerant 10-State `k-FullSafeRSP`, $S_3$ Routing, Complete $1024$-Syndrome Coset-Leader `1-EC`, and Constructive Threshold $p_* = 1 / 44{,}703{,}240$ on `[[15, 1, 3]]` (Theorem 2):**
   - Bypassing the Eastin–Knill transversal gate obstruction on `[[15, 1, 3]]` via 2-out-of-2 Boolean secret-shared `1-SafeSWAP(c)` and `1-SafeX(b)` paired with `1-SafeZ(θ)` ($Z(-\theta)^{\otimes 15} = \bar{Z}(\theta)$ with zero global phase via mod-$8$ codeword weights), a single fixed 6-location circuit `FullSafeRSP(c, b, θ)` prepares all $10$ states $\Phi_{10} = \{|+_{j\pi/4}\rangle\}_{j=0}^7 \cup \{|0\rangle, |1\rangle\}$, and a 3-gate `SafeSWAP` network realizes all $6$ permutations of $S_3$ for output-triple routing.
   - Equipping the non-postselected 3-round majority Steane `1-EC` circuit with canonical deterministic minimum-weight coset-leader recovery tables covering all $1{,}024$ $H_Z$ syndromes (`1 + 15 + 105 + 455 + 420 + 28 = 1024`) and all $16$ $H_X$ syndromes satisfies `(P0)–(P2)` and arbitrary-input `(P2')` across all $2^{30}$ Pauli inputs and all $9{,}270$ single-fault configurations without changing the $15$-wire parallel recovery gate count ($N_{1\text{-}\mathrm{EC}} = 1{,}566$, $N_{1\text{-}H} = 5{,}225 < N_{\max} = 9{,}456$), certifying $p_* = 1 / \binom{9456}{2} = 1 / 44{,}703{,}240 \approx 2.237 \times 10^{-8}$ and full Stinespring accuracy and privacy under `Resource 5`.
3. **Two-Layer Single-Run Protocol $\Pi_{\mathrm{EncOut}}^{(r, k)}$ and Composable Coherent Security (Theorem 3):**
   - Embedding an inner $r$-level ($r = \lceil \log_2(14\eta)\rceil + 4 = \Theta(\log\eta)$, independent of circuit size $|C|$) `[[15, 1, 3]]^{\otimes r}` circuit with real-time classical Pauli-frame angle updates across $\bar{T}$ layers onto a degree-$3$ brickwork Dotted-Triple-Graph $DT(G)$, executing at outer concatenation level $k = \Theta(\log(\eta + \log |C|))$, applying leading boundary `k-EC` intake on returned blocks, accepting solely on the disconnected traps ($\varepsilon_{\mathrm{ind}} = 0$), and unencoding the inner code bottom-up across $\ell = 1, \dots, r$ via transversal $\bar{Z}/\bar{X}$ measurements ($d(H_Z^\perp)=7$, $d(H_X^\perp)=3$), $1{,}024$-syndrome coset-leader `k-SafeX`/`k-SafeZ` recovery (`(P0)`), and a zero-Hadamard 34-$\mathrm{CNOT}$ unencoder achieves $\ge 1 - 2^{-\eta}$ honest acceptance for all $p_{\mathrm{phys}} \le p_c < p_*$ and constructs the composable ideal encoded-output resource $\mathcal{S}_{\mathrm{SDQC\text{-}EncOut}}^{(k)}$ within $\varepsilon_{\mathrm{AC}}(\eta) \le 4\sqrt{2}(8/9)^{8\eta} + 2^{-(\eta-1)} = \mathrm{negl}(\eta)$, constraining the accepted logical output jointly with any correlated quantum register $R$.

## Scope of Formal and Computational Verification

- **Lean 4.35.0 (`lean/PC14701.lean` and `lean/PC14701/*.lean`, zero external dependencies, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only — 24 exported theorems):**
  - `DummylessObstructions.lean` (8 theorems): Universal $n$-vertex disjoint-support blindspot, universal $n$-vertex simple-graph handshake-cut parity for empty-odd-neighborhood tests (`|W ∩ V_odd| % 2 = 0`), universal local-$Z$-on-$O$ odd-neighborhood congruence (`|W ∩ V_odd| % 2 = |N_G^odd(W)| % 2` plus 2-vertex wire $X_0 Z_1$ detection of $E^*$), Gaussian-integer 4-phase mod-4 filter, degree-2 Dicke-1 uniqueness, universal $d$-copy combiner linear-coefficient identity, cleared-denominator cut-and-choose floor, and universal BFK brickwork degree bound `c ≤ 3` (`2c + 1 ≤ 7`).
  - `ReedMullerAndSafeRSP.lean` (10 theorems + 1 equivalence certificate): `[[15, 1, 3]]` CSS orthogonality, mod-8 codeword weights (`0` on $|0_L\rangle$, `7` on $|1_L\rangle$), dual distances $d(H_Z^\perp) = 7$ and $d(H_X^\perp) = 3$, exact 15-wire partial-trace decoupling, complete $1{,}024$-syndrome $H_Z$ and $16$-syndrome $H_X$ minimum-weight coset-leader right-inverse `(P0)` and `(P1)` recovery theorem, 2-out-of-2 Boolean and $\mathbb{Z}_8$ secret-sharing accuracy and privacy, 10-state `FullSafeRSP` coverage, and 3-gate $S_3$ routing surjectivity.
  - `ThresholdAndVerification.lean` (6 theorems): Constructive location counts ($N_{1\text{-}\mathrm{EC}} = 1566$, $N_{1\text{-}H} = 5225 < N_{\max} = 9456$, $A = 44{,}703{,}240$), universal cleared-denominator doubly-exponential threshold recursion $A p_c^{(k)} \le (A p_c)^{2^k}$, inductive $2^r$ inner fault-tree minimum weight, brickwork Dotted-Triple-Graph ICL threshold $d_{\mathrm{ICL}} \ge 16\eta$, exact output-triple survival bounds ($5/6 < 8/9$), and QOTP uniformity of adaptive $\bar{T}$-layer Pauli-frame angle updates.
- **Standalone Python 3 Standard-Library Verifier (`verify_pc14701.py`):** Verifies Suites `P1–P7` (including 256-dimensional non-Clifford Stinespring `1-SafeSWAP` sweeps, full $2^{15}$ state-vector 34-$\mathrm{CNOT}$ unencoding, exhaustive $32{,}768$-input `(P0)` coset-leader verification, and $9{,}270$-case symplectic `1-EC` `(P2)/(P2')` single-fault checks) plus $6$ adversarial negative tamper controls `N1–N6`. Analytical AC hybrid and continuous CPTP composition arguments are proved in full in `PROOF.md` and `paper.pdf`.

## Repository Contents

| File | Description |
| :--- | :--- |
| `PROOF.md` | Complete self-contained mathematical proofs (Sections 1–5) and verification mapping table |
| `paper.tex` / `paper.pdf` | Publication-formatted LaTeX manuscript and compiled PDF (zero warnings, zero bad boxes, metadata and dates stripped) |
| `paper/main.tex` / `paper/main.pdf` | Canonical manuscript mirror in `paper/` |
| `verify_pc14701.py` / `check_output.txt` | Pure Python 3.9+ stdlib verifier (Suites `P1–P7` + Controls `N1–N6`) and recorded output |
| `lean/PC14701.lean` | Umbrella Lean 4.35.0 module importing `lean/PC14701/*.lean` |
| `lean/lakefile.toml` / `lean/lean-toolchain` | Zero-dependency Lean 4.35.0 build configuration (`-DwarningAsError=true`) |
| `check_lean.sh` / `lean_verification.log` | Reproducible Lean 4.35.0 build, `#print axioms` check, and prohibited-token scan |
| `AI_TRAJECTORY.md` / `trace/session_trace.jsonl` | Sanitized AI trajectory summary and chronological session event log |
| `SHA256SUMS` | SHA-256 checksums of all distributed package files |

## Reproduction Commands

```bash
# 1. Run standalone Python 3 standard-library verification (Suites P1-P7 + Controls N1-N6)
python3 -I -B -W error verify_pc14701.py

# 2. Build and audit the zero-dependency Lean 4.35.0 formalization (24 theorems, 0 sorry)
./check_lean.sh
```

## Referenced Preprint URLs

- https://arxiv.org/abs/2510.03227 (Kapourniotis, Leichtle, Music, and Ollivier, *Plugging Leaks in Fault-Tolerant Quantum Computation and Verification*, 2025/2026)
- https://arxiv.org/abs/2607.03983 (Ollivier, *Verification of Quantum Computations: Hardware-Efficient Security Proofs*, HDR Manuscript, 2026)
- https://arxiv.org/abs/2303.08865 (Kapourniotis, Kashefi, Leichtle, Music, and Ollivier, *Asymmetric quantum secure multi-party computation with weak clients against dishonest majority*, Quantum Sci. Technol. 2025)
- https://arxiv.org/abs/2206.00631 (Kapourniotis, Kashefi, Leichtle, Music, and Ollivier, *Unifying quantum verification and error-detection: Theory and tools for optimisations*, Quantum Sci. Technol. 2024)
- https://arxiv.org/abs/2403.10464 (Kashefi, Leichtle, Music, and Ollivier, *Verification of Quantum Computations without Trusted Preparations or Measurements*, 2024)
- https://arxiv.org/abs/1510.07408 (Kashefi and Wallden, *Optimised resource construction for verifiable quantum computation*, J. Phys. A 2017)
- https://arxiv.org/abs/1203.5217 (Fitzsimons and Kashefi, *Unconditionally verifiable blind quantum computation*, Phys. Rev. A 2017)
- https://arxiv.org/abs/1301.3662 (Dunjko, Fitzsimons, Portmann, and Renner, *Composable security of delegated quantum computation*, ASIACRYPT 2014)
- https://arxiv.org/abs/1610.05216 (Fujii and Hayashi, *Verifiable fault-tolerance in measurement-based quantum computation*, Phys. Rev. A 2017)
- https://arxiv.org/abs/0811.4262 (Eastin and Knill, *Restrictions on Transversal Encoded Quantum Gate Sets*, Phys. Rev. Lett. 2009)
- https://arxiv.org/abs/0807.4154 (Broadbent, Fitzsimons, and Kashefi, *Universal blind quantum computation*, FOCS 2009)
- https://arxiv.org/abs/quant-ph/0504218 (Aliferis, Gottesman, and Preskill, *Quantum accuracy threshold for concatenated distance-3 codes*, QIC 2006)
- https://arxiv.org/abs/1704.04487 (Aharonov, Ben-Or, Eban, and Mahadev, *Interactive Proofs for Quantum Computations*, 2017)
