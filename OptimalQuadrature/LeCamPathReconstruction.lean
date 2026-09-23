import OptimalQuadrature.LeCamScoreCorrection
import Mathlib.Probability.Kernel.Disintegration.Integral

/-! Parameter-independent reconstruction from any measurable path statistic on
standard Borel spaces, derived by reference-law disintegration. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
variable {Ω Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Joint reference law of a statistic and the complete observation. -/
def statisticJoint (stat : Ω → Y) : Measure (Y × Ω) := μ.map (fun ω => (stat ω,ω))

instance statisticJoint_isFinite (stat : Ω → Y) : IsFiniteMeasure (statisticJoint μ stat) := by
  unfold statisticJoint
  infer_instance

/-- The kernel is defined once from the reference measure, independently of any
score parameter. It samples the conditional full observation given the statistic. -/
def referenceReconstruction (stat : Ω → Y) : Kernel Y Ω := (statisticJoint μ stat).condKernel

instance referenceReconstruction_isMarkov (stat : Ω → Y) :
    IsMarkovKernel (referenceReconstruction μ stat) := by
  unfold referenceReconstruction statisticJoint
  infer_instance

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ] in
theorem statisticJoint_fst (stat : Ω → Y) (hstat : Measurable stat) :
    (statisticJoint μ stat).fst=μ.map stat := by
  rw [Measure.fst,statisticJoint,Measure.map_map measurable_fst (show Measurable (fun ω => (stat ω,ω)) by fun_prop)]
  rfl

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ] in
theorem statisticJoint_snd (stat : Ω → Y) (hstat : Measurable stat) :
    (statisticJoint μ stat).snd=μ := by
  rw [Measure.snd,statisticJoint,Measure.map_map measurable_snd (show Measurable (fun ω => (stat ω,ω)) by fun_prop)]
  exact Measure.map_id

/-- Reference reconstruction is exact, not a required input field. -/
theorem referenceReconstruction_exact (stat : Ω → Y) (hstat : Measurable stat) :
    (μ.map stat).bind (referenceReconstruction μ stat)=μ := by
  rw [← statisticJoint_fst μ stat hstat]
  change (statisticJoint μ stat).fst.bind (statisticJoint μ stat).condKernel=μ
  rw [← Measure.snd_compProd,(statisticJoint μ stat).disintegrate _]
  exact statisticJoint_snd μ stat hstat

/-- Arbitrary nonnegative weighting by the statistic commutes with the same
conditional reconstruction kernel. This includes every normalized grid score. -/
theorem referenceReconstruction_weighted (stat : Ω → Y) (hstat : Measurable stat)
    (w : Y → ℝ≥0∞) (hw : Measurable w) :
    ((μ.map stat).withDensity w).bind (referenceReconstruction μ stat)=
      μ.withDensity (fun ω => w (stat ω)) := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.measurable _).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hw (Kernel.measurable_coe _ hA),withDensity_apply _ hA]
  let F : Y × Ω → ℝ≥0∞ := fun p => w p.1*A.indicator (fun _ => 1) p.2
  have hF : Measurable F := (hw.comp measurable_fst).mul ((measurable_const.indicator hA).comp measurable_snd)
  have h := (statisticJoint μ stat).lintegral_condKernel hF
  have hinner : ∀ y,∫⁻ ω,F (y,ω) ∂((statisticJoint μ stat).condKernel y)=
      w y*(referenceReconstruction μ stat y) A := by
    intro y
    dsimp [F,referenceReconstruction]
    rw [lintegral_const_mul _ (measurable_const.indicator hA),lintegral_indicator hA]
    simp
  simp_rw [hinner] at h
  rw [statisticJoint_fst μ stat hstat,statisticJoint,
    lintegral_map hF (show Measurable (fun ω => (stat ω,ω)) by fun_prop)] at h
  simp only [Pi.mul_apply]
  rw [h]
  rw [← lintegral_indicator hA]
  apply lintegral_congr
  intro ω
  by_cases hω : ω∈A <;> simp [F,hω]

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ] in
/-- Forward observation of a statistic commutes with a statistic-measurable
likelihood. Together with reconstruction this is exact sufficiency on path spaces. -/
theorem statistic_weighted_map (stat : Ω → Y) (hstat : Measurable stat)
    (w : Y → ℝ≥0∞) (hw : Measurable w) :
    (μ.withDensity (fun ω => w (stat ω))).map stat=(μ.map stat).withDensity w := by
  ext A hA
  rw [Measure.map_apply hstat hA,withDensity_apply _ (hstat hA),withDensity_apply _ hA,
    ← lintegral_indicator (hstat hA),← lintegral_indicator hA,
    lintegral_map (hw.indicator hA) hstat]
  apply lintegral_congr
  intro ω
  by_cases hω : stat ω∈A <;> simp [hω]

end
end OptimalQuadrature.LeCamLikelihood
