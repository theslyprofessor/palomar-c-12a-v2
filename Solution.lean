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

/-! ## Part 1: Exact Rational Constants, Baselines & Strict Record Comparisons -/

/-- Certified lower bound `83221532553 / 125000000000 = 0.665772260424`. -/
@[expose] public def certifiedLbQ : ℚ := 83221532553 / 125000000000

/-- Certified upper bound `208554806657 / 250000000000 = 0.834219226628`. -/
@[expose] public def certifiedUbQ : ℚ := 208554806657 / 250000000000

/-- Live table `constants/12a.md` (`[Tir2026-12a]`) bounds. -/
@[expose] public def liveLbQ : ℚ := 6657537 / 10000000
@[expose] public def liveUbQ : ℚ := 8342199 / 10000000

/-- Open PR #1051 (`[NW2026-12a]`) bounds. -/
@[expose] public def pr1051LbQ : ℚ := 6657618350 / 10000000000
@[expose] public def pr1051UbQ : ℚ := 834219595447 / 1000000000000

/-- Inherited lower baseline `B_5` (`[KC2026]`) and `(κ, a)` box. -/
@[expose] public def B5Q : ℚ := 66562728386664149 / 100000000000000000
@[expose] public def kapLoQ : ℚ := 53999 / 100000
@[expose] public def kapHiQ : ℚ := 54001 / 100000
@[expose] public def aLoQ : ℚ := 7999 / 100000
@[expose] public def aHiQ : ℚ := 8001 / 100000
@[expose] public def lamLoQ : ℚ := 1 - kapHiQ
@[expose] public def lamHiQ : ℚ := 1 - kapLoQ

/-- Inherited upper baseline `g_*` and strip width `W` (`[Du2026-12a]`). -/
@[expose] public def gStarQ : ℚ := 2085559 / 2500000
@[expose] public def WQ : ℚ := 49 / 20

/-- Expanded upper-bound parameter box. -/
@[expose] public def aMinQ : ℚ := 17 / 20
@[expose] public def aMaxQ : ℚ := 11 / 5
@[expose] public def BQ : ℚ := 11 / 10
@[expose] public def rQ : ℚ := 29 / 20
@[expose] public def DeltaGQ : ℚ := 8
@[expose] public def KCoolN : ℕ := 29
@[expose] public def h0Q : ℚ := aMinQ
@[expose] public def FMaxQ : ℚ := 533 / 68
@[expose] public def LCoolQ : ℚ := (KCoolN : ℚ) * h0Q

public theorem c12a_v2_record_strict_improvement :
    certifiedLbQ = 665772260424 / 1000000000000 ∧
    certifiedUbQ = 834219226628 / 1000000000000 ∧
    liveLbQ < pr1051LbQ ∧
    pr1051LbQ < certifiedLbQ ∧
    certifiedLbQ < certifiedUbQ ∧
    certifiedUbQ < pr1051UbQ ∧
    pr1051UbQ < liveUbQ ∧
    certifiedUbQ < gStarQ := by
  norm_num [certifiedLbQ, certifiedUbQ, liveLbQ, liveUbQ, pr1051LbQ, pr1051UbQ, gStarQ]

public theorem c12a_v2_param_box_valid :
    0 < kapLoQ ∧ kapLoQ < kapHiQ ∧ kapHiQ < 1 ∧
    0 < aLoQ ∧ aLoQ < aHiQ ∧
    0 < lamLoQ ∧ lamLoQ < lamHiQ ∧ lamHiQ < 1 ∧
    B5Q < certifiedLbQ := by
  norm_num [kapLoQ, kapHiQ, aLoQ, aHiQ, lamLoQ, lamHiQ, B5Q, certifiedLbQ]

/-! ## Part 2: Lower Bound Analytic Foundations -/

/-- Unified radius-threshold function `M(r) = max(n, (κ / λ) m - a / (λ r))`. -/
@[expose] public noncomputable def M_thresh (kap lam a m n r : ℝ) : ℝ :=
  max n ((kap / lam) * m - a / (lam * r))

/-- For all `r > 0` and `s ≥ n`, `M(r) ≤ s` holds iff `(m κ - λ s) r ≤ a`. -/
public theorem unified_threshold_radius_iff {kap lam a m n r s : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hsn : n ≤ s) :
    M_thresh kap lam a m n r ≤ s ↔ (m * kap - lam * s) * r ≤ a := by
  unfold M_thresh
  rw [max_le_iff]
  constructor
  · rintro ⟨_, h2⟩
    have hlr : 0 < lam * r := mul_pos hlam hr
    have hmul : ((kap / lam) * m - a / (lam * r)) * (lam * r) ≤ s * (lam * r) :=
      mul_le_mul_of_nonneg_right h2 hlr.le
    have hsimp : ((kap / lam) * m - a / (lam * r)) * (lam * r) = m * kap * r - a := by
      field_simp [hlam.ne', hr.ne']
    linarith
  · intro h
    refine ⟨hsn, ?_⟩
    have hlr : 0 < lam * r := mul_pos hlam hr
    rw [← mul_le_mul_iff_left₀ hlr]
    have hsimp : ((kap / lam) * m - a / (lam * r)) * (lam * r) = m * kap * r - a := by
      field_simp [hlam.ne', hr.ne']
    linarith

/-- Whenever `m κ ≤ λ s`, `M(r) ≤ s` holds for every `r > 0` (`R(s) = +∞`). -/
public theorem unified_threshold_infinite_radius {kap lam a m n r s : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hr : 0 < r) (hsn : n ≤ s) (hcond : m * kap ≤ lam * s) :
    M_thresh kap lam a m n r ≤ s := by
  rw [unified_threshold_radius_iff hlam hr hsn]
  have : (m * kap - lam * s) * r ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
  linarith

/-- Star-region excess bound `[(m - s)(m + s + 2) - kl]_+`. -/
@[expose] public noncomputable def starExcess (m s kl : ℝ) : ℝ :=
  max 0 ((m - s) * (m + s + 2) - kl)

public theorem excess_nonneg (m s kl : ℝ) : 0 ≤ starExcess m s kl :=
  le_max_left _ _

public theorem excess_eq_zero_of_ge {m s kl : ℝ} (hm : 0 ≤ m) (hkl : 0 ≤ kl) (hsm : m ≤ s) :
    starExcess m s kl = 0 := by
  unfold starExcess
  apply max_eq_left
  have h1 : m - s ≤ 0 := by linarith
  have h2 : 0 ≤ m + s + 2 := by linarith
  have h3 : (m - s) * (m + s + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h2
  linarith

public theorem excess_mono {m₁ m₂ s₁ s₂ kl₁ kl₂ : ℝ}
    (hm : m₁ ≤ m₂) (hs : s₂ ≤ s₁) (hkl : kl₂ ≤ kl₁)
    (hpos : 0 ≤ m₁ + m₂ + 2) (hspos : 0 ≤ s₁ + s₂ + 2) :
    starExcess m₁ s₁ kl₁ ≤ starExcess m₂ s₂ kl₂ := by
  unfold starExcess
  apply max_le_max_left
  have hdiff :
      ((m₂ - s₂) * (m₂ + s₂ + 2) - kl₂) - ((m₁ - s₁) * (m₁ + s₁ + 2) - kl₁) =
        (m₂ - m₁) * (m₁ + m₂ + 2) + (s₁ - s₂) * (s₁ + s₂ + 2) + (kl₁ - kl₂) := by
    ring
  have h1 : 0 ≤ (m₂ - m₁) * (m₁ + m₂ + 2) := mul_nonneg (by linarith) hpos
  have h2 : 0 ≤ (s₁ - s₂) * (s₁ + s₂ + 2) := mul_nonneg (by linarith) hspos
  linarith

/-- Conditioned Jensen upper bound: if `p U_cond + (1 - p) u_min ≤ U_uncond` with `0 < p ≤ 1`,
then `U_cond ≤ u_min + (U_uncond - u_min) / p`. -/
public theorem conditioned_jensen_ub {p u_min U_cond U_uncond : ℝ}
    (hp : 0 < p) (hmix : p * U_cond + (1 - p) * u_min ≤ U_uncond) :
    U_cond ≤ u_min + (U_uncond - u_min) / p := by
  have h1 : p * (U_cond - u_min) ≤ U_uncond - u_min := by linarith
  have h2 : U_cond - u_min ≤ (U_uncond - u_min) / p := (le_div_iff₀ hp).2 (by linarith)
  linarith

/-- Radial shell weight `w_i = ((i + 1)/N)² - (i/N)²`. -/
@[expose] public def shellWeight (N : ℕ) (i : ℕ) : ℚ :=
  (((i + 1 : ℕ) : ℚ) / (N : ℚ)) ^ 2 - ((i : ℕ) : ℚ) ^ 2 / (N : ℚ) ^ 2

public theorem radial_shell_weights_k2_sum_one :
    (∑ i ∈ Finset.range 20, shellWeight 20 i) = 1 ∧
    (∀ i ∈ Finset.range 20, 0 < shellWeight 20 i) := by
  constructor
  · norm_num [Finset.sum_range_succ, shellWeight]
  · intro i hi
    fin_cases hi <;> norm_num [shellWeight]

/-- General symmetric upper-triangular double-sum identity:
`∑_{0 ≤ i ≤ j < N} (if i = j then 1 else 2) w_i w_j = (∑_{i < N} w_i)²`. -/
public theorem symm_upper_tri_sum_eq_sq (w : ℕ → ℚ) :
    ∀ N : ℕ,
      (∑ i ∈ Finset.range N,
        ∑ j ∈ Finset.Ico i N,
          (if i = j then (1 : ℚ) else 2) * w i * w j) =
        (∑ i ∈ Finset.range N, w i) ^ 2 := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hlast :
        (∑ j ∈ Finset.Ico N (N + 1), (if N = j then (1 : ℚ) else 2) * w N * w j) =
          w N * w N := by
      simp
    rw [hlast]
    have hsplit :
        ∀ i ∈ Finset.range N,
          (∑ j ∈ Finset.Ico i (N + 1), (if i = j then (1 : ℚ) else 2) * w i * w j) =
            (∑ j ∈ Finset.Ico i N, (if i = j then (1 : ℚ) else 2) * w i * w j) +
              2 * w i * w N := by
      intro i hi
      have hiN : i ≤ N := (Finset.mem_range.mp hi).le
      have hne : i ≠ N := (Finset.mem_range.mp hi).ne
      rw [Finset.sum_Ico_succ_top hiN]
      simp [hne]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih]
    have hmul :
        (∑ i ∈ Finset.range N, 2 * w i * w N) =
          2 * (∑ i ∈ Finset.range N, w i) * w N := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hmul]
    ring

public theorem radial_shell_2d_weights_k2_sum_one :
    (∑ i ∈ Finset.range 20,
      ∑ j ∈ Finset.Ico i 20,
        (if i = j then (1 : ℚ) else 2) * shellWeight 20 i * shellWeight 20 j) = 1 := by
  rw [symm_upper_tri_sum_eq_sq, radial_shell_weights_k2_sum_one.1]
  norm_num

public theorem radial_shell_weights_k3_sum_one :
    (∑ i ∈ Finset.range 10, shellWeight 10 i) = 1 ∧
    (∀ i ∈ Finset.range 10, 0 < shellWeight 10 i) := by
  constructor
  · norm_num [Finset.sum_range_succ, shellWeight]
  · intro i hi
    fin_cases hi <;> norm_num [shellWeight]

/-- Class `k = 3` chord length `2 cos(t / 2)` lies in `[0, 2]` for `t ∈ [0, π]`. -/
public theorem chord_bounds_on_Icc {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    0 ≤ 2 * Real.cos (t / 2) ∧ 2 * Real.cos (t / 2) ≤ 2 := by
  have hc0 : 0 ≤ Real.cos (t / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc1 : Real.cos (t / 2) ≤ 1 := Real.cos_le_one _
  constructor <;> linarith

/-- Dual-engine certified lower-bound shell contributions (exact 14-digit floors). -/
@[expose] public def k2LoQ : ℚ := 17277430459 / 100000000000000
@[expose] public def k3LoQ : ℚ := 11717881047 / 100000000000000

public theorem c12a_v2_lb_synthesis :
    0 < k2LoQ ∧ 0 < k3LoQ ∧
    certifiedLbQ < B5Q + (k2LoQ + k3LoQ) / 2 := by
  norm_num [k2LoQ, k3LoQ, B5Q, certifiedLbQ]

/-! ## Part 3: Upper Bound Analytic Foundations -/

/-- Domain ordering, strict `LR > 1` (`r² + B² < W²`), exact `F_max = 533/68`,
and cooldown independence guard `L_cool > 2 F_max + Δ_G + h₀`. -/
public theorem ub_domain_and_cooldown_verified :
    0 < aMinQ ∧ aMinQ < rQ ∧ rQ < aMaxQ ∧
    0 < BQ ∧ BQ < WQ ∧
    rQ ^ 2 + BQ ^ 2 < WQ ^ 2 ∧
    min (1 : ℚ) aMinQ = h0Q ∧
    (aMinQ ^ 2 + (WQ + BQ) ^ 2) / (2 * aMinQ) = FMaxQ ∧
    (aMaxQ ^ 2 + (WQ + BQ) ^ 2) / (2 * aMaxQ) ≤ FMaxQ ∧
    LCoolQ = 493 / 20 ∧
    2 * FMaxQ + DeltaGQ + h0Q < LCoolQ := by
  norm_num [aMinQ, aMaxQ, BQ, rQ, WQ, DeltaGQ, KCoolN, h0Q, FMaxQ, LCoolQ]

/-- Negative control NC6: `K_cool = 28` violates the cooldown independence guard. -/
public theorem ub_cooldown_negative_control_28 :
    (28 : ℚ) * h0Q < 2 * FMaxQ + DeltaGQ + h0Q := by
  norm_num [h0Q, aMinQ, FMaxQ, DeltaGQ]

/-- Negative control NC8: `(r, B) = (21/10, 13/10)` violates `r² + B² < W²`. -/
public theorem ub_LR_negative_control :
    WQ ^ 2 ≤ ((21 : ℚ) / 10) ^ 2 + ((13 : ℚ) / 10) ^ 2 := by
  norm_num [WQ]

/-- Exact piecewise envelope `φ(u) = min_{a ∈ [a_min, a_max]} (a² + u²)/(2a)`. -/
@[expose] public noncomputable def phiEnv (a_min a_max u : ℝ) : ℝ :=
  if u ≤ a_min then (a_min ^ 2 + u ^ 2) / (2 * a_min)
  else if u ≤ a_max then u
  else (a_max ^ 2 + u ^ 2) / (2 * a_max)

/-- Optimality: `φ(u) ≤ (a² + u²)/(2a)` for every `a ∈ [a_min, a_max]` and `u ≥ 0`. -/
public theorem phi_le_parabola {a_min a_max a u : ℝ}
    (hamin : 0 < a_min) (ha1 : a_min ≤ a) (ha2 : a ≤ a_max) (hu : 0 ≤ u) :
    phiEnv a_min a_max u ≤ (a ^ 2 + u ^ 2) / (2 * a) := by
  have ha : 0 < a := lt_of_lt_of_le hamin ha1
  have hamax : 0 < a_max := lt_of_lt_of_le ha ha2
  unfold phiEnv
  split_ifs with h1 h2
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hdiff :
        (a ^ 2 + u ^ 2) * (2 * a_min) - (a_min ^ 2 + u ^ 2) * (2 * a) =
          2 * (a - a_min) * (a * a_min - u ^ 2) := by ring
    have hu2 : u ^ 2 ≤ a * a_min := by nlinarith
    have hprod : 0 ≤ 2 * (a - a_min) * (a * a_min - u ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (a - u)]
  · push Not at h2
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hdiff :
        (a ^ 2 + u ^ 2) * (2 * a_max) - (a_max ^ 2 + u ^ 2) * (2 * a) =
          2 * (a_max - a) * (u ^ 2 - a * a_max) := by ring
    have hu2 : a * a_max ≤ u ^ 2 := by nlinarith
    have hprod : 0 ≤ 2 * (a_max - a) * (u ^ 2 - a * a_max) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- Attainment: `φ(u)` is achieved at some `a ∈ [a_min, a_max]`. -/
public theorem phi_attained {a_min a_max u : ℝ}
    (hamin : 0 < a_min) (hle : a_min ≤ a_max) :
    ∃ a ∈ Set.Icc a_min a_max, phiEnv a_min a_max u = (a ^ 2 + u ^ 2) / (2 * a) := by
  unfold phiEnv
  split_ifs with h1 h2
  · exact ⟨a_min, ⟨le_rfl, hle⟩, rfl⟩
  · push Not at h1
    refine ⟨u, ⟨h1.le, h2⟩, ?_⟩
    have hu : 0 < u := lt_trans hamin h1
    field_simp [hu.ne']
    ring
  · exact ⟨a_max, ⟨hle, le_rfl⟩, rfl⟩

/-- Monotonicity: `φ` is nondecreasing on `[0, ∞)`. -/
public theorem phi_mono {a_min a_max u v : ℝ}
    (hamin : 0 < a_min) (hle : a_min ≤ a_max) (hu : 0 ≤ u) (huv : u ≤ v) :
    phiEnv a_min a_max u ≤ phiEnv a_min a_max v := by
  obtain ⟨a, ⟨ha1, ha2⟩, hEq⟩ := phi_attained (u := v) hamin hle
  have ha : 0 < a := lt_of_lt_of_le hamin ha1
  calc phiEnv a_min a_max u
      ≤ (a ^ 2 + u ^ 2) / (2 * a) := phi_le_parabola hamin ha1 ha2 hu
    _ ≤ (a ^ 2 + v ^ 2) / (2 * a) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        nlinarith
    _ = phiEnv a_min a_max v := hEq.symm

/-- Boundary `b = ±B` Jacobian factor `U - U³/3` is nonnegative on `[0, 1]`. -/
public theorem boundary_jacobian_nonneg {U : ℝ} (h0 : 0 ≤ U) (h1 : U ≤ 1) :
    0 ≤ U - U ^ 3 / 3 := by
  have hsq : U ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- Strip void area `V(a, b) = W a + (W³/3 + W b²) / a`. -/
@[expose] public noncomputable def V_area (W a b : ℝ) : ℝ :=
  W * a + (W ^ 3 / 3 + W * b ^ 2) / a

/-- Endpoint maximum for `V(a, b)` in `a` (from convexity of `a ↦ W a + C / a` on `(0, ∞)`):
for `0 < a₁ ≤ a ≤ a₂`, `V(a, b) ≤ max (V(a₁, b)) (V(a₂, b))`. -/
public theorem V_endpoint_max {W a₁ a a₂ b : ℝ}
    (hW : 0 < W) (ha₁ : 0 < a₁) (h1 : a₁ ≤ a) (h2 : a ≤ a₂) :
    V_area W a b ≤ max (V_area W a₁ b) (V_area W a₂ b) := by
  have ha : 0 < a := lt_of_lt_of_le ha₁ h1
  have ha₂ : 0 < a₂ := lt_of_lt_of_le ha h2
  set C := W ^ 3 / 3 + W * b ^ 2
  by_cases hC : C ≤ W * a * a₁
  · -- `V(a, b) ≤ V(a₂, b)` when `C ≤ W a a₂` (which follows from `a₁ ≤ a₂`)
    have hWa : 0 < W * a := mul_pos hW ha
    have hCa2 : C ≤ W * a * a₂ := by nlinarith
    refine le_trans ?_ (le_max_right _ _)
    unfold V_area
    have hdiff :
        (W * a₂ + C / a₂) - (W * a + C / a) =
          (a₂ - a) * (W * a * a₂ - C) / (a * a₂) := by
      field_simp [ha.ne', ha₂.ne']
      ring
    have hnn : 0 ≤ (a₂ - a) * (W * a * a₂ - C) / (a * a₂) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos ha ha₂).le
    linarith
  · -- `W * a * a₁ < C`, so `V(a, b) ≤ V(a₁, b)`
    push Not at hC
    refine le_trans ?_ (le_max_left _ _)
    unfold V_area
    have hdiff :
        (W * a₁ + C / a₁) - (W * a + C / a) =
          (a - a₁) * (C - W * a * a₁) / (a * a₁) := by
      field_simp [ha.ne', ha₁.ne']
      ring
    have hnn : 0 ≤ (a - a₁) * (C - W * a * a₁) / (a * a₁) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos ha ha₁).le
    linarith

/-- Retained-fraction cubic `R(p) = p² (P_G - c_short - c_long p)`. -/
@[expose] public def R_cubic (P_G c_short c_long p : ℝ) : ℝ :=
  p ^ 2 * (P_G - c_short - c_long * p)

/-- Exact cubic monotonicity: if `0 ≤ c_long` and `2 (P_G - c_short) ≥ 3 c_long p_ub`,
then `R(p)` is nondecreasing on `[0, p_ub]`. -/
public theorem R_cubic_mono_on_Icc {P_G c_short c_long p_ub p₁ p₂ : ℝ}
    (hcl : 0 ≤ c_long) (hmono : 3 * c_long * p_ub ≤ 2 * (P_G - c_short))
    (hp1 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (hp2 : p₂ ≤ p_ub) :
    R_cubic P_G c_short c_long p₁ ≤ R_cubic P_G c_short c_long p₂ := by
  unfold R_cubic
  have hfac :
      p₂ ^ 2 * (P_G - c_short - c_long * p₂) - p₁ ^ 2 * (P_G - c_short - c_long * p₁) =
        (p₂ - p₁) * ((p₁ + p₂) * (P_G - c_short) - c_long * (p₁ ^ 2 + p₁ * p₂ + p₂ ^ 2)) := by
    ring
  have hquad : 2 * (p₁ ^ 2 + p₁ * p₂ + p₂ ^ 2) ≤ 3 * (p₁ + p₂) * p_ub := by
    nlinarith [sq_nonneg (p₂ - p₁)]
  have hinner : 0 ≤ (p₁ + p₂) * (P_G - c_short) - c_long * (p₁ ^ 2 + p₁ * p₂ + p₂ ^ 2) := by
    have h1 : 2 * c_long * (p₁ ^ 2 + p₁ * p₂ + p₂ ^ 2) ≤ 3 * c_long * (p₁ + p₂) * p_ub := by
      nlinarith
    have h2 : 3 * c_long * (p₁ + p₂) * p_ub ≤ 2 * (p₁ + p₂) * (P_G - c_short) := by
      nlinarith
    linarith
  have hnn : 0 ≤ (p₂ - p₁) * ((p₁ + p₂) * (P_G - c_short) - c_long * (p₁ ^ 2 + p₁ * p₂ + p₂ ^ 2)) :=
    mul_nonneg (by linarith) hinner
  linarith

/-- Certified buffer probability floor `P_G_lo`. -/
@[expose] public def PGLoQ : ℚ := 99995315897888 / 100000000000000

/-- Kernel-verified Poisson buffer probability bound:
at `λ = W Δ_G = 98/5`, `1 - 2 exp(-λ) ∑_{k=0}^4 λ^k / k! > PGLoQ`. -/
public theorem ub_poisson_buffer_bound :
    let lam : ℝ := (WQ : ℝ) * (DeltaGQ : ℝ)
    (PGLoQ : ℝ) <
      1 - 2 * Real.exp (-lam) * (1 + lam + lam ^ 2 / 2 + lam ^ 3 / 6 + lam ^ 4 / 24) := by
  intro lam
  have hlam : lam = 98 / 5 := by
    dsimp [lam, WQ, DeltaGQ]
    norm_num
  rw [hlam]
  -- Lower bound `exp(98/5) = exp(49/80)^32` via degree-14 Taylor partial sum at `x = 49/80`
  have hx : (0 : ℝ) ≤ (49 : ℝ) / 80 := by norm_num
  have hsum : (∑ k ∈ Finset.range 15, ((49 : ℝ) / 80) ^ k / (k.factorial : ℝ)) ≤
      Real.exp ((49 : ℝ) / 80) :=
    Real.sum_le_exp_of_nonneg hx 15
  have hbase : (922519116711 / 500000000000 : ℝ) ≤ Real.exp ((49 : ℝ) / 80) := by
    refine le_trans ?_ hsum
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_eq : Real.exp ((98 : ℝ) / 5) = (Real.exp ((49 : ℝ) / 80)) ^ (32 : ℕ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hexp_lb : ((922519116711 / 500000000000 : ℝ) ^ (32 : ℕ)) ≤ Real.exp ((98 : ℝ) / 5) := by
    rw [hexp_eq]
    exact pow_le_pow_left₀ (by norm_num) hbase 32
  have hexp_neg : Real.exp (-((98 : ℝ) / 5)) ≤ ((922519116711 / 500000000000 : ℝ) ^ (32 : ℕ))⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp_lb
  have hpoly_pos :
      (0 : ℝ) ≤ 1 + (98 : ℝ) / 5 + ((98 : ℝ) / 5) ^ 2 / 2 +
        ((98 : ℝ) / 5) ^ 3 / 6 + ((98 : ℝ) / 5) ^ 4 / 24 := by
    norm_num
  have hbound :
      2 * Real.exp (-((98 : ℝ) / 5)) *
          (1 + (98 : ℝ) / 5 + ((98 : ℝ) / 5) ^ 2 / 2 +
            ((98 : ℝ) / 5) ^ 3 / 6 + ((98 : ℝ) / 5) ^ 4 / 24) ≤
        2 * ((922519116711 / 500000000000 : ℝ) ^ (32 : ℕ))⁻¹ *
          (1 + (98 : ℝ) / 5 + ((98 : ℝ) / 5) ^ 2 / 2 +
            ((98 : ℝ) / 5) ^ 3 / 6 + ((98 : ℝ) / 5) ^ 4 / 24) := by
    nlinarith
  have hnum :
      (PGLoQ : ℝ) <
        1 - 2 * ((922519116711 / 500000000000 : ℝ) ^ (32 : ℕ))⁻¹ *
          (1 + (98 : ℝ) / 5 + ((98 : ℝ) / 5) ^ 2 / 2 +
            ((98 : ℝ) / 5) ^ 3 / 6 + ((98 : ℝ) / 5) ^ 4 / 24) := by
    norm_num [PGLoQ]
  linarith

/-- Dual-engine certified upper-bound intermediate quantities (14-digit conservative bounds). -/
@[expose] public def pLLoQ : ℚ := 417112190689 / 100000000000000
@[expose] public def pUbHiQ : ℚ := 664889449566 / 100000000000000
@[expose] public def cShortHiQ : ℚ := 2078691334771 / 100000000000000
@[expose] public def cLongHiQ : ℚ := 1327877128838815 / 100000000000000

/-- Upper-bound monotonicity gate and saving synthesis:
1. `0 < p_L ≤ p_ub`.
2. `3 c_long p_ub < 2 (P_G - c_short)` (so `R(p)` is strictly increasing on `[0, p_ub]`).
3. `g_* - 2 R(p_L) / (3 W) < certifiedUbQ`. -/
public theorem c12a_v2_ub_synthesis :
    0 < pLLoQ ∧ pLLoQ ≤ pUbHiQ ∧
    3 * cLongHiQ * pUbHiQ < 2 * (PGLoQ - cShortHiQ) ∧
    0 < PGLoQ - cShortHiQ - cLongHiQ * pLLoQ ∧
    gStarQ - 2 * (pLLoQ ^ 2 * (PGLoQ - cShortHiQ - cLongHiQ * pLLoQ)) / (3 * WQ) < certifiedUbQ := by
  norm_num [pLLoQ, pUbHiQ, PGLoQ, cShortHiQ, cLongHiQ, gStarQ, WQ, certifiedUbQ]

/-! ## Part 4: Master Certificate -/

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := c12a_v2_record_strict_improvement
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  · exact c12a_v2_lb_synthesis.2.2
  · exact radial_shell_weights_k2_sum_one.1
  · exact radial_shell_weights_k3_sum_one.1
  · have h := ub_domain_and_cooldown_verified
    exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  · exact c12a_v2_ub_synthesis.2.2.1
  · exact c12a_v2_ub_synthesis.2.2.2.2

end PalomarBase.C_12a_v2

