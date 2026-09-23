import OptimalQuadrature.LeCamGaussianBridgeTails

/-! Normalization transfers Gaussian tail control to a locally approximating
probability density. This avoids assuming a second, independent tail estimate. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

/-- A local relative density bound and one reference tail bound control both the
other density's tail and the global half-L1 error. -/
theorem normalized_density_local_to_global {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x,0≤f x) (hg0 : ∀ x,0≤g x)
    (hf1 : ∫ x,f x ∂μ=1) (hg1 : ∫ x,g x ∂μ=1)
    (s : Set α) (hs : MeasurableSet s) (ε τ : ℝ) (hε : 0≤ε)
    (hlocal : ∀ x∈s,|f x-g x|≤ε*g x) (htail : ∫ x in sᶜ,g x ∂μ≤τ) :
    (∫ x in sᶜ,f x ∂μ≤ε+τ) ∧
      (∫ x,|f x-g x| ∂μ)/2≤ε+τ := by
  have hd : Integrable (fun x => |f x-g x|) μ := (hf.sub hg).abs
  have hgs : ∫ x in s,g x ∂μ≤1 := by
    rw [← hg1]
    exact integral_mono_measure μ.restrict_le_self (Filter.Eventually.of_forall hg0) hg
  have he : ∫ x in s,|f x-g x| ∂μ≤ε := by
    calc
      _ ≤ ∫ x in s,ε*g x ∂μ := setIntegral_mono_on hd.integrableOn
        (hg.const_mul ε).integrableOn hs hlocal
      _ = ε*(∫ x in s,g x ∂μ) := integral_const_mul _ _
      _ ≤ ε := by nlinarith
  have hdiff : (∫ x in s,g x ∂μ)-(∫ x in s,f x ∂μ)≤ε := by
    have h := setIntegral_mono_on (hg.sub hf).integrableOn hd.integrableOn hs
      (fun x _ => by simpa only [Pi.sub_apply,neg_sub] using (neg_le_abs (f x-g x)))
    simp only [Pi.sub_apply] at h
    rw [integral_sub hg.integrableOn hf.integrableOn] at h
    linarith
  have hfc := integral_add_compl hs hf
  have hgc := integral_add_compl hs hg
  rw [hf1] at hfc
  rw [hg1] at hgc
  have hft : ∫ x in sᶜ,f x ∂μ≤ε+τ := by linarith
  refine ⟨hft,?_⟩
  have hdt : ∫ x in sᶜ,|f x-g x| ∂μ≤(∫ x in sᶜ,f x ∂μ)+(∫ x in sᶜ,g x ∂μ) := by
    rw [← integral_add hf.integrableOn hg.integrableOn]
    apply setIntegral_mono_on hd.integrableOn (hf.add hg).integrableOn hs.compl
    intro x _
    calc |f x-g x| ≤ |f x|+|g x| := abs_sub _ _
         _ = f x+g x := by rw [abs_of_nonneg (hf0 x),abs_of_nonneg (hg0 x)]
  have hdc := integral_add_compl hs hd
  linarith

/-- Concrete Gaussian reference: only the central approximation remains as an
input; its normalization and tail constant are supplied by proved theorems. -/
theorem gaussian_local_to_global {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (f : (Fin m → ℝ) → ℝ) (hf : Integrable f) (hf0 : ∀ x,0≤f x) (hf1 : ∫ x,f x=1)
    (R ε : ℝ) (hR : 0<R) (hε : 0≤ε)
    (hlocal : ∀ x,bridgeEnergy v x<R^2 →
      |f x/Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)-1|≤ε) :
    (∫ x in {x | R^2≤bridgeEnergy v x},f x≤ε+(m:ℝ)/R^2) ∧
    (∫ x,|f x-Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)|)/2≤ε+(m:ℝ)/R^2 := by
  have hs : MeasurableSet {x | bridgeEnergy v x<R^2} :=
    measurableSet_lt (bridgeEnergy_measurable v) measurable_const
  have hc : {x | bridgeEnergy v x<R^2}ᶜ={x | R^2≤bridgeEnergy v x} := by
    ext x; simp
  have he : ∀ x∈{x | bridgeEnergy v x<R^2},
      |f x-Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)|≤
        ε*Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x) := by
    intro x hx
    have h := hlocal x hx
    have hp := Real.exp_pos (bridgeVarianceLog (fun i => (v i:ℝ)) x)
    rw [show f x/Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)-1=
      (f x-Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x))/
        Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x) by field_simp,
      abs_div,abs_of_pos hp] at h
    exact (div_le_iff₀ hp).mp h
  have ht : ∫ x in {x | bridgeEnergy v x<R^2}ᶜ,
      Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)≤(m:ℝ)/R^2 := by
    rw [bridgeProfile_setIntegral v hv _ hs.compl,hc]
    exact bridgeGaussian_energy_tail v hv R hR
  simpa only [hc] using normalized_density_local_to_global volume f
    (fun x => Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)) hf (bridgeProfile_integrable v hv)
    hf0 (fun _ => Real.exp_nonneg _) hf1 (bridgeProfile_integral v hv)
    _ hs ε ((m:ℝ)/R^2) hε he ht

end
end OptimalQuadrature.LeCamBlock
