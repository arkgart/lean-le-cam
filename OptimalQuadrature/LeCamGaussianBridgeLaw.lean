import OptimalQuadrature.LeCamGaussianBridgeDensity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Gaussian identification of the conserved block law. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
noncomputable section

/-- An actual product of real Gaussian probability measures is jointly Gaussian. -/
instance independentGaussian_isGaussian {m : ℕ} (v : Fin m → ℝ≥0) :
    IsGaussian (Measure.pi (fun i => gaussianReal 0 (v i))) := by
  have h : HasGaussianLaw (fun x : Fin m → ℝ => x)
      (Measure.pi (fun i => gaussianReal 0 (v i))) := by
    apply iIndepFun.hasGaussianLaw
    · intro i
      constructor
      rw [(measurePreserving_eval (fun i => gaussianReal 0 (v i)) i).map_eq]
      infer_instance
    · exact iIndepFun_pi (fun _ => aemeasurable_id)
  have hh := h.isGaussian_map
  change IsGaussian ((Measure.pi (fun i => gaussianReal 0 (v i))).map id) at hh
  simpa only [Measure.map_id] using hh

instance splitGaussian_isGaussian {m : ℕ} (v : Fin (m+1) → ℝ≥0) :
    IsGaussian (splitGaussian v) := by unfold splitGaussian; infer_instance

/-- The free-coordinate conservation projection, as a continuous linear map. -/
def bridgeProjectionCLM {m : ℕ} (v : Fin (m+1) → ℝ≥0) :
    ((Fin m → ℝ) × ℝ) →L[ℝ] (Fin m → ℝ) where
  toFun z := fun i => z.1 i-(v i.castSucc:ℝ)/varianceTotal (fun j => (v j:ℝ))*(z.2+∑ j,z.1 j)
  map_add' x y := by ext i; simp [Finset.sum_add_distrib]; ring
  map_smul' a x := by ext i; simp; rw [← Finset.mul_sum]; ring
  cont := by fun_prop

theorem bridgeGaussianMeasure_eq_map {m : ℕ} (v : Fin (m+1) → ℝ≥0) :
    bridgeGaussianMeasure v=(splitGaussian v).map (bridgeProjectionCLM v) := rfl

instance bridgeGaussianMeasure_isGaussian {m : ℕ} (v : Fin (m+1) → ℝ≥0) :
    IsGaussian (bridgeGaussianMeasure v) := by
  rw [bridgeGaussianMeasure_eq_map]
  infer_instance

end
end OptimalQuadrature.LeCamBlock
