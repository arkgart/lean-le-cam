import OptimalQuadrature.LeCamFiniteEventContraction

/-! Exact finite sufficiency for a tilted reference law. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem tiltNormalizer_deterministic (P : FiniteLeCam.Law X) (f : X → Y) (s : Y → ℝ) :
    tiltNormalizer ((FiniteLeCam.Kernel.deterministic f).apply P) s=
      tiltNormalizer P (s ∘ f) := by
  classical
  unfold tiltNormalizer FiniteLeCam.Kernel.apply FiniteLeCam.Kernel.deterministic FiniteLeCam.Law.point
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

theorem tiltedLaw_deterministic (P : FiniteLeCam.Law X) (f : X → Y) (s : Y → ℝ) :
    (FiniteLeCam.Kernel.deterministic f).apply (tiltedLaw P (s ∘ f))=
      tiltedLaw ((FiniteLeCam.Kernel.deterministic f).apply P) s := by
  classical
  ext y
  have hnorm := tiltNormalizer_deterministic P f s
  simp only [FiniteLeCam.Kernel.apply,FiniteLeCam.Kernel.deterministic,FiniteLeCam.Law.point,
    mul_ite,mul_one,mul_zero] at hnorm
  simp only [FiniteLeCam.Kernel.apply,tiltedLaw,
    FiniteLeCam.Kernel.deterministic,FiniteLeCam.Law.point,mul_ite,mul_one,mul_zero]
  rw [hnorm,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : y=f x
  · simp [h,Function.comp_def]
  · simp [h]

theorem lawMeasure_deterministic [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (P : FiniteLeCam.Law X) (f : X → Y) :
    (lawMeasure P).map f=lawMeasure ((FiniteLeCam.Kernel.deterministic f).apply P) := by
  have he : tableKernel (FiniteLeCam.Kernel.deterministic f)=Kernel.deterministic f (measurable_of_countable _) := by
    ext x A hA
    change lawMeasure (FiniteLeCam.Law.point (f x)) A=Measure.dirac (f x) A
    have hm : lawMeasure (FiniteLeCam.Law.point (f x))=Measure.dirac (f x) := by
      apply Measure.ext_of_singleton
      intro y
      rw [lawMeasure_singleton,Measure.dirac_apply' _ (measurableSet_singleton y)]
      classical
      by_cases hy : y=f x <;> simp [FiniteLeCam.Law.point,eq_comm,hy]
    rw [hm]
  have hh := tableKernel_apply (FiniteLeCam.Kernel.deterministic f) P
  rw [he] at hh
  simpa only [Measure.deterministic_comp_eq_map] using hh

theorem conserved_tilted_pushforward {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ)
    [Nonempty (BlockSample n K)] (s : FeasibleCounts n K → ℝ) :
    (lawMeasure (tiltedLaw (uniformBlockLaw n K) (s ∘ countStatistic))).map countStatistic=
      lawMeasure (tiltedLaw (conservedCountLaw n K) s) := by
  rw [lawMeasure_deterministic,tiltedLaw_deterministic]
  rfl

theorem conserved_tilted_reconstruction {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ)
    [Nonempty (BlockSample n K)] (s : FeasibleCounts n K → ℝ) :
    (lawMeasure (tiltedLaw (conservedCountLaw n K) s)).bind
      (fiberReconstruction countStatistic (countStatistic_surjective n K))=
      lawMeasure (tiltedLaw (uniformBlockLaw n K) (s ∘ countStatistic)) := by
  unfold conservedCountLaw
  rw [← tiltedLaw_deterministic]
  apply fiberReconstruction_exact
  intro x y hxy
  simp only [tiltedLaw,Function.comp_apply,uniformBlockLaw_mass,hxy]

end
end OptimalQuadrature.LeCamBlock
