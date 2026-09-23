import OptimalQuadrature.LeCamPathReconstruction

/-! A half-L1 likelihood bound controls every measurable event, and hence the
measure-level total-variation error needed for randomizations of path laws. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- A bound on all measurable events, the probability-measure TV convention. -/
def EventError (P Q : Measure Ω) (ε : ℝ) : Prop :=
  ∀ A,MeasurableSet A → |P.real A-Q.real A|≤ε

theorem withDensity_real_apply (f : Ω → ℝ) (hf : Integrable f μ)
    (hf0 : ∀ x,0≤f x) (A : Set Ω) (hA : MeasurableSet A) :
    (μ.withDensity (fun x => ENNReal.ofReal (f x))).real A=∫ x in A,f x ∂μ := by
  rw [measureReal_def,withDensity_apply _ hA]
  exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
    hf.aestronglyMeasurable.restrict).symm

/-- Equal total masses give the sharp factor 1/2 for arbitrary measurable sets. -/
theorem density_event_error (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x,0≤f x) (hg0 : ∀ x,0≤g x)
    (htotal : ∫ x,f x ∂μ=∫ x,g x ∂μ) :
    EventError (μ.withDensity (fun x => ENNReal.ofReal (f x)))
      (μ.withDensity (fun x => ENNReal.ofReal (g x))) ((∫ x,|f x-g x| ∂μ)/2) := by
  intro A hA
  rw [withDensity_real_apply μ f hf hf0 A hA,withDensity_real_apply μ g hg hg0 A hA,
    ← integral_sub hf.integrableOn hg.integrableOn]
  have hzero : ∫ x,f x-g x ∂μ=0 := by rw [integral_sub hf hg,htotal,sub_self]
  have hsum := integral_add_compl hA (hf.sub hg)
  simp only [Pi.sub_apply] at hsum
  rw [hzero] at hsum
  have h1 : |∫ x in A,f x-g x ∂μ|≤∫ x in A,|f x-g x| ∂μ := abs_integral_le_integral_abs
  have h2 : |∫ x in Aᶜ,f x-g x ∂μ|≤∫ x in Aᶜ,|f x-g x| ∂μ := abs_integral_le_integral_abs
  have he : (∫ x in Aᶜ,f x-g x ∂μ)= -(∫ x in A,f x-g x ∂μ) := by linarith
  rw [he,abs_neg] at h2
  have hsumabs := integral_add_compl hA (hf.sub hg).abs
  simp only [Pi.sub_apply] at hsumabs
  linarith

variable [IsProbabilityMeasure μ]

def likelihoodMeasure (S : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun ω => ENNReal.ofReal (likelihood μ S ω))

theorem CenteredExpScore.likelihoodMeasure_probability {S : Ω → ℝ} {M : ℝ}
    (h : CenteredExpScore μ S M) : IsProbabilityMeasure (likelihoodMeasure μ S) := by
  constructor
  unfold likelihoodMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have h0 : ∀ ω,0≤likelihood μ S ω := fun ω => div_nonneg (Real.exp_nonneg _) (by
    have := h.normalizer_ge_one; linarith)
  have hi := integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0)
    h.likelihood_integrable.aestronglyMeasurable
  have hfinite : (∫⁻ ω,ENNReal.ofReal (likelihood μ S ω) ∂μ)≠∞ := by
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).mp h.likelihood_integrable.hasFiniteIntegral |>.ne
  apply (ENNReal.toReal_eq_toReal_iff' hfinite ENNReal.one_ne_top).mp
  rw [← hi,h.likelihood_total,ENNReal.toReal_one]

/-- The likelihood comparison engine now gives a bound for every measurable
path event, rather than only a symbolic density integral. -/
theorem likelihood_event_error {S T : Ω → ℝ} {M : ℝ}
    (hS : CenteredExpScore μ S M) (hT : CenteredExpScore μ T M) :
    EventError (likelihoodMeasure μ S) (likelihoodMeasure μ T) (likelihoodError μ S T) := by
  apply density_event_error μ _ _ hS.likelihood_integrable hT.likelihood_integrable
  · intro ω
    exact div_nonneg (Real.exp_nonneg _) (by have := hS.normalizer_ge_one; linarith)
  · intro ω
    exact div_nonneg (Real.exp_nonneg _) (by have := hT.normalizer_ge_one; linarith)
  · rw [hS.likelihood_total,hT.likelihood_total]

end
end OptimalQuadrature.LeCamLikelihood
