import OptimalQuadrature.LeCamPathRandomization
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.ProductMeasure

/-! Uniform finite-coordinate error controls every measurable event of an
infinite observation. This upgrades cylinder estimates to genuine TV estimates. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory MeasurableSpace Set
open scoped ENNReal symmDiff
noncomputable section

theorem eventError_of_generating_ring {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (C : Set (Set Ω)) (hC : IsSetRing C) (huniv : Set.univ∈C)
    (hgen : mΩ=generateFrom C) (ε : ℝ)
    (hbound : ∀ A∈C,|P.real A-Q.real A|≤ε) : EventError P Q ε := by
  intro A hA
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨B,hBC,hB⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := P+Q) hC ⟨{Set.univ},by simp,by simpa,by simp⟩ hgen hA
    (ENNReal.ofReal_pos.mpr hδ)
  have hBm : MeasurableSet B := by rw [hgen]; exact measurableSet_generateFrom hBC
  have htotal : P.real (B ∆ A)+Q.real (B ∆ A)<δ := by
    have ht := (ENNReal.toReal_lt_toReal (measure_ne_top (P+Q) _) ENNReal.ofReal_ne_top).mpr hB
    simpa only [Measure.add_apply,ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top Q _),
      ENNReal.toReal_ofReal hδ.le,measureReal_def] using ht
  have hp := abs_measureReal_sub_le_measureReal_symmDiff (μ := P) hBm.nullMeasurableSet hA.nullMeasurableSet
  have hq := abs_measureReal_sub_le_measureReal_symmDiff (μ := Q) hBm.nullMeasurableSet hA.nullMeasurableSet
  have hb := hbound B hBC
  have htri := abs_sub_le (P.real A) (P.real B) (Q.real A)
  have htri' := abs_sub_le (P.real B) (Q.real B) (Q.real A)
  rw [abs_sub_comm (P.real B) (P.real A)] at hp
  linarith

/-- No constant is lost when passing from all finite-coordinate comparisons
to the full product sigma-algebra. -/
theorem eventError_of_finite_coordinates {ι : Type*} {X : ι → Type*}
    [∀ i,MeasurableSpace (X i)] (P Q : Measure (∀ i,X i))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (ε : ℝ)
    (h : ∀ I : Finset ι,EventError (P.map I.restrict) (Q.map I.restrict) ε) :
    EventError P Q ε := by
  apply eventError_of_generating_ring P Q (measurableCylinders X)
    isSetRing_measurableCylinders (univ_mem_measurableCylinders X)
    generateFrom_measurableCylinders.symm ε
  intro A hA
  obtain ⟨I,B,hB,rfl⟩ := (mem_measurableCylinders A).mp hA
  have hh := h I B hB
  have hm : Measurable (I.restrict : (∀ i,X i) → ∀ i : I,X i) := Finset.measurable_restrict I
  simp only [measureReal_def,Measure.map_apply hm hB] at hh
  exact hh

end
end OptimalQuadrature.LeCamLikelihood
