import OptimalQuadrature.LeCamPracticalLikelihood
import OptimalQuadrature.LeCamScoreGaussianAssembly

/-! The computable likelihood certificate composes with verified forward and
reverse kernels. A numerical score error replaces the old global moment bound. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory
noncomputable section

theorem partition_score_randomizations {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (P : FiniteLeCam.Law X) (hP : ∀ x,0<P.mass x) (s t : X → ℝ)
    (J : Kernel X Y) [IsMarkovKernel J] (D : Y → X) (G : Measure Y)
    (δ ε : ℝ) (hδ : 0≤δ)
    (hcert : tiltNormalizer P t * tiltNormalizer P (fun x => 2*s x-t x) ≤
      (1+4*δ^2)*(tiltNormalizer P s)^2)
    (hforward : LeCamLikelihood.EventError ((lawMeasure (tiltedLaw P t)).bind J) G ε)
    (hreverse : LeCamLikelihood.EventError (G.map D) (lawMeasure (tiltedLaw P t)) ε) :
    LeCamLikelihood.EventError ((lawMeasure (tiltedLaw P s)).bind J) G (δ+ε) ∧
    LeCamLikelihood.EventError (G.map D) (lawMeasure (tiltedLaw P s)) (ε+δ) := by
  exact score_replacement_randomizations _ _ J D G δ ε
    (tiltedLaw_tv_le_of_partition P hP s t δ hδ hcert) hforward hreverse

end
end OptimalQuadrature.LeCamBlock
