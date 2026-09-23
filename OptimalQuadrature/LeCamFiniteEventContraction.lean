import OptimalQuadrature.LeCamFiniteMeasureStability

/-! Sharp contraction for randomizing finite observations, even when the
input law was obtained by decoding a continuous Gaussian observation. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal
noncomputable section
variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]

def measureLaw (μ : Measure X) [IsProbabilityMeasure μ] : FiniteLeCam.Law X where
  mass x := μ.real {x}
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    rw [sum_measureReal_singleton]
    simp

theorem lawMeasure_measureLaw (μ : Measure X) [IsProbabilityMeasure μ] :
    lawMeasure (measureLaw μ)=μ := by
  apply Measure.ext_of_singleton
  intro x
  rw [lawMeasure_singleton]
  exact ENNReal.ofReal_toReal (measure_ne_top μ _)

theorem lawMeasure_real_finset (P : FiniteLeCam.Law X) (s : Finset X) :
    (lawMeasure P).real s=∑ x∈s,P.mass x := by
  rw [← sum_measureReal_singleton]
  apply Finset.sum_congr rfl
  intro x _
  rw [measureReal_def,lawMeasure_singleton,ENNReal.toReal_ofReal (P.nonneg x)]

theorem tv_le_eventError (P Q : FiniteLeCam.Law X) (ε : ℝ)
    (h : LeCamLikelihood.EventError (lawMeasure P) (lawMeasure Q) ε) :
    FiniteLeCam.tv P Q≤ε := by
  classical
  let s : Finset X := Finset.univ.filter (fun x => Q.mass x≤P.mass x)
  have he (x : X) : |P.mass x-Q.mass x|=
      2*(if x∈s then P.mass x-Q.mass x else 0)-(P.mass x-Q.mass x) := by
    by_cases hx : Q.mass x≤P.mass x
    · simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,hx,↓reduceIte,abs_of_nonneg (sub_nonneg.mpr hx)]
      ring
    · simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,hx,↓reduceIte,
        abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hx))]
      ring
  have hid : FiniteLeCam.tv P Q=∑ x∈s,(P.mass x-Q.mass x) := by
    unfold FiniteLeCam.tv
    simp_rw [he,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [P.total,Q.total,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_sub_distrib]
    ring
  have hh := h (s : Set X) s.measurableSet
  rw [lawMeasure_real_finset,lawMeasure_real_finset,← Finset.sum_sub_distrib,← hid] at hh
  exact (le_abs_self _).trans hh

theorem finite_eventError_bind (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (J : Kernel X Y) [IsMarkovKernel J] (ε : ℝ) (h : LeCamLikelihood.EventError P Q ε) :
    LeCamLikelihood.EventError (P.bind J) (Q.bind J) ε := by
  have hh : LeCamLikelihood.EventError (lawMeasure (measureLaw P)) (lawMeasure (measureLaw Q)) ε := by
    simpa only [lawMeasure_measureLaw] using h
  have hh' := (lawMeasure_bind_eventError (measureLaw P) (measureLaw Q) J).mono
    (tv_le_eventError _ _ ε hh)
  simpa only [lawMeasure_measureLaw] using hh'

end
end OptimalQuadrature.LeCamBlock
