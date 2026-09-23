import OptimalQuadrature.LeCamCylinderExtension

/-! Adding independent noise and measurable postprocessing preserve event error. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Independent randomization does not increase the all-events error. -/
theorem EventError.prod_right {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {ε : ℝ} (h : EventError P Q ε)
    (ν : Measure Y) [IsProbabilityMeasure ν] : EventError (P.prod ν) (Q.prod ν) ε := by
  intro A hA
  have hp : Integrable (fun y => P.real ((fun x => (x,y)) ⁻¹' A)) ν := by
    apply Integrable.of_bound ((measurable_measure_prodMk_right hA).ennreal_toReal.aestronglyMeasurable) 1
    filter_upwards [] with y
    simpa only [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg] using measureReal_le_one
  have hq : Integrable (fun y => Q.real ((fun x => (x,y)) ⁻¹' A)) ν := by
    apply Integrable.of_bound ((measurable_measure_prodMk_right hA).ennreal_toReal.aestronglyMeasurable) 1
    filter_upwards [] with y
    simpa only [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg] using measureReal_le_one
  have he (M : Measure X) [IsProbabilityMeasure M] :
      (M.prod ν).real A=∫ y,M.real ((fun x => (x,y)) ⁻¹' A) ∂ν := by
    rw [measureReal_def,Measure.prod_apply_symm hA]
    exact (integral_toReal (measurable_measure_prodMk_right hA).aemeasurable
      (Filter.Eventually.of_forall (fun y => measure_lt_top M _))).symm
  rw [he P,he Q,← integral_sub hp hq]
  calc
    _ ≤ ∫ y,|P.real ((fun x => (x,y)) ⁻¹' A)-Q.real ((fun x => (x,y)) ⁻¹' A)| ∂ν :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _y,ε ∂ν := integral_mono (hp.sub hq).abs (integrable_const ε)
      (fun y => h _ (measurable_prodMk_right hA))
    _ = ε := by simp

/-- Errors add under composition of comparisons on the same observation space. -/
theorem EventError.trans {P Q U : Measure X} {ε δ : ℝ}
    (h : EventError P Q ε) (g : EventError Q U δ) : EventError P U (ε+δ) := by
  intro A hA
  exact (abs_sub_le _ _ _).trans (add_le_add (h A hA) (g A hA))

end
end OptimalQuadrature.LeCamLikelihood
