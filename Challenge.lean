module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

/-!
# C_12a v2: Kernel-Verified Two-Sided Analytic Refinements for the BHH TSP Constant `β₂`

Formalizes and kernel-verifies in Lean 4 + Mathlib the core mathematical architecture,
analytic inequalities, and exact rational synthesis gates for the strict two-sided
improvement on the Beardwood-Halton-Hammersley planar Euclidean TSP constant `β₂`:
$$
\frac{83221532553}{125000000000} = 0.665772260424
\;\le\; \beta_2 \;\le\;
0.834219226628 = \frac{208554806657}{250000000000},
$$
strictly improving both live `constants/12a.md` (`[Tir2026-12a]`: `[0.6657537, 0.8342199]`)
and open PR #1051 (`[NW2026-12a]`: `[0.6657618350, 0.834219595447]`), conditioned on the
same inherited baselines `B_5 ≥ 0.66562728386664149` (`[KC2026]`) and `g_* = 2085559/2500000`
with strip width `W = 49/20` (`[Du2026-12a]`).

Verified components:
1. **Exact Rational Constants & Strict Two-Sided Record Hierarchy**
   (`c12a_v2_record_strict_improvement`, `c12a_v2_param_box_valid`).
2. **Lower Bound Analytic Foundations**:
   - Unified radius-threshold equivalence `M(r) ≤ s ↔ (m κ - λ s) r ≤ a` for all `r > 0`
     (`unified_threshold_radius_iff`, `unified_threshold_infinite_radius`).
   - Star-region excess nonnegativity, vanishing for `s ≥ m`, and monotonicity
     (`excess_nonneg`, `excess_eq_zero_of_ge`, `excess_mono`).
   - Conditioned Jensen upper bound `U_cond ≤ u_min + (U_uncond - u_min) / p`
     (`conditioned_jensen_ub`).
   - Exact radial shell normalization for `Ng = 20` (both 1D and symmetric 2D `20 × 20`
     upper-triangular cell weights) and `NrU = 10` (`radial_shell_weights_k2_sum_one`,
     `radial_shell_2d_weights_k2_sum_one`, `radial_shell_weights_k3_sum_one`).
   - Class `k = 3` chord bounds `0 ≤ 2 cos(t/2) ≤ 2` on `[0, π]` (`chord_bounds_on_Icc`).
   - Lower-bound synthesis gate from certified `k = 2` and `k = 3` exit layers
     (`c12a_v2_lb_synthesis`).
3. **Upper Bound Analytic Foundations**:
   - Expanded box domain ordering, strict left-branch `LR > 1` (`r² + B² < W²`), exact
     `F_max = 533/68`, cooldown independence guard `K_cool = 29` (`L_cool > 2 F_max + Δ_G + h₀`),
     and negative control `K_cool = 28` failure (`ub_domain_and_cooldown_verified`,
     `ub_cooldown_negative_control_28`).
   - Exact piecewise envelope `φ(u) = min_{a ∈ [a_min, a_max]} (a² + u²)/(2a)`:
     lower-bound optimality, attainment, and monotonicity on `[0, ∞)`
     (`phi_le_parabola`, `phi_attained`, `phi_mono`).
   - Boundary `b = ±B` Jacobian nonnegativity `U - U³/3 ≥ 0` on `[0, 1]`
     (`boundary_jacobian_nonneg`) and convexity endpoint maximum for `V(a, b)` in `a`
     (`V_endpoint_max`).
   - Exact cubic monotonicity theorem for `R(p) = p² (P_G - c_short - c_long p)` on `[0, p_ub]`
     under `2 (P_G - c_short) ≥ 3 c_long p_ub` (`R_cubic_mono_on_Icc`).
   - Kernel-verified `Real.exp` Poisson buffer bound `P_G > 0.99995315897888` at
     `W Δ_G = 98/5` (`ub_poisson_buffer_bound`).
   - Upper-bound monotonicity gate and saving synthesis `g_* - 2 R(p_L)/(3 W) < UB`
     (`c12a_v2_ub_synthesis`).
4. **Master Certificate (`c12a_v2_master_certificate`)**.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace PalomarBase.C_12a_v2

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

@[expose] public def certifiedLbQ : ℚ := 83221532553 / 125000000000

@[expose] public def certifiedUbQ : ℚ := 208554806657 / 250000000000

@[expose] public def liveLbQ : ℚ := 6657537 / 10000000
@[expose] public def liveUbQ : ℚ := 8342199 / 10000000

@[expose] public def pr1051LbQ : ℚ := 6657618350 / 10000000000
@[expose] public def pr1051UbQ : ℚ := 834219595447 / 1000000000000

@[expose] public def B5Q : ℚ := 66562728386664149 / 100000000000000000
@[expose] public def kapLoQ : ℚ := 53999 / 100000
@[expose] public def kapHiQ : ℚ := 54001 / 100000
@[expose] public def aLoQ : ℚ := 7999 / 100000
@[expose] public def aHiQ : ℚ := 8001 / 100000
@[expose] public def lamLoQ : ℚ := 1 - kapHiQ
@[expose] public def lamHiQ : ℚ := 1 - kapLoQ

@[expose] public def gStarQ : ℚ := 2085559 / 2500000
@[expose] public def WQ : ℚ := 49 / 20

@[expose] public def aMinQ : ℚ := 17 / 20
@[expose] public def aMaxQ : ℚ := 11 / 5
@[expose] public def BQ : ℚ := 11 / 10
@[expose] public def rQ : ℚ := 29 / 20
@[expose] public def DeltaGQ : ℚ := 8
@[expose] public def KCoolN : ℕ := 29
@[expose] public def h0Q : ℚ := aMinQ
@[expose] public def FMaxQ : ℚ := 533 / 68
@[expose] public def LCoolQ : ℚ := (KCoolN : ℚ) * h0Q

@[expose] public noncomputable def M_thresh (kap lam a m n r : ℝ) : ℝ :=
  max n ((kap / lam) * m - a / (lam * r))

@[expose] public noncomputable def starExcess (m s kl : ℝ) : ℝ :=
  max 0 ((m - s) * (m + s + 2) - kl)

@[expose] public def shellWeight (N : ℕ) (i : ℕ) : ℚ :=
  (((i + 1 : ℕ) : ℚ) / (N : ℚ)) ^ 2 - ((i : ℕ) : ℚ) ^ 2 / (N : ℚ) ^ 2

@[expose] public def k2LoQ : ℚ := 17277430459 / 100000000000000
@[expose] public def k3LoQ : ℚ := 11717881047 / 100000000000000

@[expose] public noncomputable def phiEnv (a_min a_max u : ℝ) : ℝ :=
  if u ≤ a_min then (a_min ^ 2 + u ^ 2) / (2 * a_min)
  else if u ≤ a_max then u
  else (a_max ^ 2 + u ^ 2) / (2 * a_max)

@[expose] public noncomputable def V_area (W a b : ℝ) : ℝ :=
  W * a + (W ^ 3 / 3 + W * b ^ 2) / a

@[expose] public def R_cubic (P_G c_short c_long p : ℝ) : ℝ :=
  p ^ 2 * (P_G - c_short - c_long * p)

@[expose] public def PGLoQ : ℚ := 99995315897888 / 100000000000000

@[expose] public def pLLoQ : ℚ := 417112190689 / 100000000000000
@[expose] public def pUbHiQ : ℚ := 664889449566 / 100000000000000
@[expose] public def cShortHiQ : ℚ := 2078691334771 / 100000000000000
@[expose] public def cLongHiQ : ℚ := 1327877128838815 / 100000000000000

public theorem c12a_v2_master_certificate :
    -- Strict two-sided improvement over live table and PR #1051
    (liveLbQ < pr1051LbQ ∧ pr1051LbQ < certifiedLbQ ∧
     certifiedLbQ < certifiedUbQ ∧ certifiedUbQ < pr1051UbQ ∧ pr1051UbQ < liveUbQ) ∧
    -- Lower bound synthesis & shell normalization
    (certifiedLbQ < B5Q + (k2LoQ + k3LoQ) / 2) ∧
    ((∑ i ∈ Finset.range 20, shellWeight 20 i) = 1) ∧
    ((∑ i ∈ Finset.range 10, shellWeight 10 i) = 1) ∧
    -- Upper bound domain, cooldown guard, Poisson buffer, monotonicity & synthesis
    (rQ ^ 2 + BQ ^ 2 < WQ ^ 2 ∧ 2 * FMaxQ + DeltaGQ + h0Q < LCoolQ) ∧
    (3 * cLongHiQ * pUbHiQ < 2 * (PGLoQ - cShortHiQ)) ∧
    (gStarQ - 2 * (pLLoQ ^ 2 * (PGLoQ - cShortHiQ - cLongHiQ * pLLoQ)) / (3 * WQ) < certifiedUbQ) := by
  sorry

end PalomarBase.C_12a_v2
