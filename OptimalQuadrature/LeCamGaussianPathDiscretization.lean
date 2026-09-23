import OptimalQuadrature.LeCamLipschitzDiscretization
import OptimalQuadrature.LeCamGaussianLikelihood
import OptimalQuadrature.LeCamGaussianBridgeTails
import OptimalQuadrature.LeCamPathRandomization

/-! Uniform continuum coefficient discretization transferred to Gaussian bridge
scores. The Gaussian score-law identities are explicit model hypotheses: this
module does not construct a Brownian path measure or a conserved/Gaussian coupling. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section

/-- Variance of the Gaussian bridge score for a deterministic coefficient. -/
def bridgeCoefficientVariance (f : ℝ → ℝ) : ℝ≥0 :=
  Real.toNNReal ((∫ t in Icc (0:ℝ) 1,(f t)^2)-(∫ t in Icc (0:ℝ) 1,f t)^2)

theorem bridgeCoefficientVariance_le (f : ℝ → ℝ) (A : ℝ) (hA : 0≤A)
    (hf : (∫ t in Icc (0:ℝ) 1,(f t)^2)≤A) :
    (bridgeCoefficientVariance f:ℝ)≤A := by
  unfold bridgeCoefficientVariance
  rw [Real.coe_toNNReal']
  exact max_le (by linarith [sq_nonneg (∫ t in Icc (0:ℝ) 1,f t)]) hA

theorem LipschitzScoreBall.variance_le {R : ℝ} (g : LipschitzScoreBall R) :
    (bridgeCoefficientVariance g.score:ℝ)≤R^2 := by
  apply bridgeCoefficientVariance_le _ _ (sq_nonneg R)
  have hp : ∀ t∈Icc (0:ℝ) 1,(g.score t)^2≤R^2 := by
    intro t ht
    have h := g.bound t ht
    nlinarith [sq_abs (g.score t),abs_nonneg (g.score t)]
  calc _ ≤ ∫ _t in Icc (0:ℝ) 1,R^2 := integral_mono_of_nonneg
           (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (integrable_const _)
           (ae_restrict_of_forall_mem measurableSet_Icc hp)
       _ = _ := by simp

theorem LipschitzScoreBall.grid_variance_le {R : ℝ} (g : LipschitzScoreBall R)
    (m : ℕ) (hm : 0<m) : (bridgeCoefficientVariance (fun t => g.score (gridPoint m t)):ℝ)≤R^2 := by
  apply bridgeCoefficientVariance_le _ _ (sq_nonneg R)
  have hp : ∀ t∈Icc (0:ℝ) 1,(g.score (gridPoint m t))^2≤R^2 := by
    intro t ht
    have h := g.bound _ (gridPoint_mem m hm t ht)
    nlinarith [sq_abs (g.score (gridPoint m t)),abs_nonneg (g.score (gridPoint m t))]
  calc _ ≤ ∫ _t in Icc (0:ℝ) 1,R^2 := integral_mono_of_nonneg
           (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (integrable_const _)
           (ae_restrict_of_forall_mem measurableSet_Icc hp)
       _ = _ := by simp

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem gaussian_score_square (S : Ω → ℝ) (v : ℝ≥0)
    (hLaw : μ.map S=gaussianReal 0 v) :
    Integrable (fun ω => (S ω)^2) μ ∧ (∫ ω,(S ω)^2 ∂μ)=(v:ℝ) := by
  have hS : AEMeasurable S μ := aemeasurable_of_map_neZero (by rw [hLaw]; infer_instance)
  have hi : MemLp (fun x : ℝ => x) 2 (μ.map S) := by rw [hLaw]; exact memLp_id_gaussianReal 2
  have hcomp := hi.integrable_sq.comp_aemeasurable hS
  constructor
  · simpa only [Function.comp_apply] using hcomp
  · have h := integral_map hS (show AEStronglyMeasurable (fun x : ℝ => x^2) (μ.map S) from by fun_prop)
    rw [hLaw,LeCamBlock.gaussian_second_moment] at h
    exact h.symm

omit [IsProbabilityMeasure μ] in
/-- A Gaussian bridge's score-law identities imply the uniform L2 discretization
bound R²/m². The mean-square approximation is a conclusion, not a hypothesis. -/
theorem LipschitzScoreBall.gaussian_grid_score_error {R : ℝ} (g : LipschitzScoreBall R)
    (hR : 0≤R) (m : ℕ) (hm : 0<m) (S T : Ω → ℝ)
    (hDiff : μ.map (fun ω => S ω-T ω)=gaussianReal 0
      (bridgeCoefficientVariance (fun t => g.score t-g.score (gridPoint m t)))) :
    Integrable (fun ω => (S ω-T ω)^2) μ ∧
      (∫ ω,(S ω-T ω)^2 ∂μ)≤(R/(m:ℝ))^2 := by
  obtain ⟨hi,he⟩ := gaussian_score_square μ _ _ hDiff
  refine ⟨hi,?_⟩
  rw [he]
  exact bridgeCoefficientVariance_le _ _ (sq_nonneg _) (g.grid_square_integral_le hR m hm)

/-- Uniform normalized Gaussian likelihood error for a fixed bounded Lipschitz
ball. The same constant works for every function in that ball. -/
theorem LipschitzScoreBall.gaussian_grid_likelihood_error {R : ℝ} (g : LipschitzScoreBall R)
    (hR : 0<R) (m : ℕ) (hm : 0<m) (S T : Ω → ℝ)
    (hS : μ.map S=gaussianReal 0 (bridgeCoefficientVariance g.score))
    (hT : μ.map T=gaussianReal 0 (bridgeCoefficientVariance (fun t => g.score (gridPoint m t))))
    (hDiff : μ.map (fun ω => S ω-T ω)=gaussianReal 0
      (bridgeCoefficientVariance (fun t => g.score t-g.score (gridPoint m t)))) :
    likelihoodError μ S T≤2*exp (R^2)*R/(m:ℝ) := by
  obtain ⟨hi,he⟩ := g.gaussian_grid_score_error μ hR.le m hm S T hDiff
  have hs := centeredExpScore_of_gaussianLaw S _ (R^2) hS g.variance_le
  have h := likelihoodError_le_against_gaussian S T _ (R^2) (R/(m:ℝ)) hT
    (g.grid_variance_le m hm) hs (div_pos hR (by exact_mod_cast hm)) hi he
  simpa only [mul_div_assoc] using h

end
end OptimalQuadrature.LeCamLikelihood
