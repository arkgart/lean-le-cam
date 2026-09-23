import OptimalQuadrature.LeCamWhitenedBlockAssembly

/-! Finite total variation contracts under arbitrary measure-valued Markov
kernels. This connects the conserved score estimate to the Gaussian pipeline. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal
noncomputable section
variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y]

theorem lawMeasure_bind_real (P : FiniteLeCam.Law X) (J : Kernel X Y) [IsMarkovKernel J]
    (A : Set Y) (hA : MeasurableSet A) :
    ((lawMeasure P).bind J).real A=∑ x,P.mass x*(J x).real A := by
  rw [measureReal_def,Measure.bind_apply hA (Kernel.measurable _).aemeasurable,lintegral_fintype,
    ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  apply Finset.sum_congr rfl
  intro x _
  rw [ENNReal.toReal_mul,lawMeasure_singleton,ENNReal.toReal_ofReal (P.nonneg x)]
  simp only [measureReal_def]
  ring

/-- Arbitrary randomization cannot magnify the finite score TV error. -/
theorem lawMeasure_bind_eventError (P Q : FiniteLeCam.Law X) (J : Kernel X Y) [IsMarkovKernel J] :
    LeCamLikelihood.EventError ((lawMeasure P).bind J) ((lawMeasure Q).bind J) (FiniteLeCam.tv P Q) := by
  intro A hA
  rw [lawMeasure_bind_real P J A hA,lawMeasure_bind_real Q J A hA]
  exact FiniteLeCam.mean_sub_le_tv P Q (fun x => (J x).real A)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => measureReal_le_one)

theorem lawMeasure_eventError (P Q : FiniteLeCam.Law X) :
    LeCamLikelihood.EventError (lawMeasure P) (lawMeasure Q) (FiniteLeCam.tv P Q) := by
  have h := lawMeasure_bind_eventError P Q Kernel.id
  simpa only [show ∀ P : FiniteLeCam.Law X,(lawMeasure P).bind Kernel.id=lawMeasure P from
    fun _ => Measure.id_comp] using h

end
end OptimalQuadrature.LeCamBlock
