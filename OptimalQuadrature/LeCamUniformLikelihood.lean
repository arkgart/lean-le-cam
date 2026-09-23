import OptimalQuadrature.LeCamLikelihood
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform likelihood convergence derived from uniform score coupling and
exponential-moment bounds. The coupling probability spaces may vary with n. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {Θ : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  (S T : ∀ n, Θ → Ω n → ℝ)

/-- All assumptions are on scores and reference coupling measures.
Neither likelihood error nor normalizer approximation is an input field. -/
structure UniformScoreCoupling (M : ℝ) (r : ℕ → ℝ) : Prop where
  left_score : ∀ n θ, CenteredExpScore (μ n) (S n θ) M
  right_score : ∀ n θ, CenteredExpScore (μ n) (T n θ) M
  rate_pos : ∀ n, 0 < r n
  square_integrable : ∀ n θ, Integrable (fun ω => (S n θ ω-T n θ ω)^2) (μ n)
  square_error : ∀ n θ, (∫ ω, (S n θ ω-T n θ ω)^2 ∂μ n) ≤ (r n)^2

variable {μ S T}

theorem UniformScoreCoupling.likelihood_bound {M : ℝ} {r : ℕ → ℝ}
    (h : UniformScoreCoupling μ S T M r) (n : ℕ) (θ : Θ) :
    likelihoodError (μ n) (S n θ) (T n θ) ≤ 2*Real.sqrt M*r n :=
  likelihoodError_le_of_score_l2 (h.left_score n θ) (h.right_score n θ)
    (h.rate_pos n) (h.square_integrable n θ) (h.square_error n θ)

theorem UniformScoreCoupling.normalizer_bound {M : ℝ} {r : ℕ → ℝ}
    (h : UniformScoreCoupling μ S T M r) (n : ℕ) (θ : Θ) :
    |normalizer (μ n) (S n θ)-normalizer (μ n) (T n θ)| ≤ 2*Real.sqrt M*r n :=
  normalizer_error_le (h.left_score n θ) (h.right_score n θ)
    (h.rate_pos n) (h.square_integrable n θ) (h.square_error n θ)

/-- A single threshold works for every parameter. This is uniform convergence,
not merely pointwise convergence for each fixed parameter. -/
theorem UniformScoreCoupling.uniform_likelihood_tendsto_zero {M : ℝ} {r : ℕ → ℝ}
    (h : UniformScoreCoupling μ S T M r) (hr : Tendsto r atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Θ,
      likelihoodError (μ n) (S n θ) (T n θ) < ε := by
  have ht : Tendsto (fun n => 2*Real.sqrt M*r n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hr
  intro ε hε
  have he : ∀ᶠ n in atTop, 2*Real.sqrt M*r n < ε :=
    (tendsto_order.mp ht).2 ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  exact ⟨N,fun n hn θ => (h.likelihood_bound n θ).trans_lt (hN n hn)⟩

theorem UniformScoreCoupling.uniform_normalizer_tendsto_zero {M : ℝ} {r : ℕ → ℝ}
    (h : UniformScoreCoupling μ S T M r) (hr : Tendsto r atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Θ,
      |normalizer (μ n) (S n θ)-normalizer (μ n) (T n θ)| < ε := by
  have ht : Tendsto (fun n => 2*Real.sqrt M*r n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 ε hε)
  exact ⟨N,fun n hn θ => (h.normalizer_bound n θ).trans_lt (hN n hn)⟩

/-- Root-n score error gives a root-n normalized likelihood error. -/
def rootRate (C : ℝ) (n : ℕ) : ℝ := C/Real.sqrt ((n : ℝ)+1)

theorem rootRate_pos {C : ℝ} (hC : 0 < C) (n : ℕ) : 0 < rootRate C n := by
  unfold rootRate
  positivity

theorem rootRate_tendsto_zero (C : ℝ) : Tendsto (rootRate C) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact (Real.tendsto_sqrt_atTop.comp hn).const_div_atTop C

theorem UniformScoreCoupling.rootRate_uniform_likelihood {M C : ℝ}
    (h : UniformScoreCoupling μ S T M (rootRate C)) :
    (∀ n θ, likelihoodError (μ n) (S n θ) (T n θ) ≤
      2*Real.sqrt M*C/Real.sqrt ((n : ℝ)+1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Θ,
      likelihoodError (μ n) (S n θ) (T n θ) < ε) := by
  constructor
  · intro n θ
    simpa [rootRate, mul_div_assoc] using h.likelihood_bound n θ
  · exact h.uniform_likelihood_tendsto_zero (rootRate_tendsto_zero C)

/-- A logarithmic loss in a root-n coupling rate still tends to zero. This is
a rate conversion, not an existence theorem for a coupling with this rate. -/
def logRootRate (C : ℝ) (n : ℕ) : ℝ :=
  C*(Real.log ((n : ℝ)+1)+1)/Real.sqrt ((n : ℝ)+1)

theorem logRootRate_pos {C : ℝ} (hC : 0 < C) (n : ℕ) : 0 < logRootRate C n := by
  have hl : 0 ≤ Real.log ((n : ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  unfold logRootRate
  positivity

theorem logRootRate_tendsto_zero (C : ℝ) : Tendsto (logRootRate C) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log ((n : ℝ)+1)/Real.sqrt ((n : ℝ)+1))
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      ((isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp hn)
  have hi := (Real.tendsto_sqrt_atTop.comp hn).const_div_atTop (1 : ℝ)
  have hh := (tendsto_const_nhds (x := C)).mul (hl.add hi)
  convert hh using 1
  · funext n
    unfold logRootRate
    simp only [Function.comp_apply]
    ring
  · simp

theorem UniformScoreCoupling.logRootRate_uniform_likelihood {M C : ℝ}
    (h : UniformScoreCoupling μ S T M (logRootRate C)) :
    (∀ n θ, likelihoodError (μ n) (S n θ) (T n θ) ≤
      2*Real.sqrt M*C*(Real.log ((n : ℝ)+1)+1)/Real.sqrt ((n : ℝ)+1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ θ : Θ,
      likelihoodError (μ n) (S n θ) (T n θ) < ε) := by
  constructor
  · intro n θ
    simpa [logRootRate,mul_div_assoc,mul_assoc] using h.likelihood_bound n θ
  · exact h.uniform_likelihood_tendsto_zero (logRootRate_tendsto_zero C)

end
end OptimalQuadrature.LeCamLikelihood
