import OptimalQuadrature.LeCamGaussianSequenceKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact all-event error for equal-covariance Gaussian shifts. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal ENNReal Topology
noncomputable section

/-- A measurable likelihood-ratio threshold attains half the L1 distance. -/
theorem density_eventError_iff_of_sign {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (htotal : ∫ x, f x ∂μ = ∫ x, g x ∂μ)
    (A : Set Ω) (hA : MeasurableSet A)
    (hpos : ∀ x ∈ A, g x ≤ f x) (hneg : ∀ x ∈ Aᶜ, f x ≤ g x)
    (ε : ℝ) :
    EventError (μ.withDensity (fun x => ENNReal.ofReal (f x)))
      (μ.withDensity (fun x => ENNReal.ofReal (g x))) ε ↔
      (∫ x in A, f x-g x ∂μ) ≤ ε := by
  have hd : Integrable (fun x => f x-g x) μ := hf.sub hg
  have hz : ∫ x, f x-g x ∂μ = 0 := by rw [integral_sub hf hg,htotal,sub_self]
  have hsum := integral_add_compl hA hd
  rw [hz] at hsum
  have hp : (∫ x in A, |f x-g x| ∂μ) = ∫ x in A, f x-g x ∂μ := by
    apply setIntegral_congr_fun hA
    intro x hx
    exact abs_of_nonneg (sub_nonneg.mpr (hpos x hx))
  have hn : (∫ x in Aᶜ, |f x-g x| ∂μ) = -(∫ x in Aᶜ, f x-g x ∂μ) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun hA.compl
    intro x hx
    exact abs_of_nonpos (sub_nonpos.mpr (hneg x hx))
  have habs := integral_add_compl hA hd.abs
  rw [hp,hn] at habs
  have he : (∫ x, |f x-g x| ∂μ)/2 = ∫ x in A, f x-g x ∂μ := by linarith
  constructor
  · intro h
    have hh := h A hA
    rw [withDensity_real_apply μ f hf hf0 A hA,
      withDensity_real_apply μ g hg hg0 A hA,← integral_sub hf.integrableOn hg.integrableOn] at hh
    exact (le_abs_self _).trans hh
  · intro h
    exact (density_event_error μ f g hf hg hf0 hg0 htotal).mono (he.trans_le h)

/-- Standard-normal mass of the centered interval of length `r`. For `r ≥ 0`
this is `2 Φ(r/2)-1`, the exact Gaussian shift TV profile. -/
def gaussianTVProfile (r : ℝ) : ℝ := (gaussianReal 0 1).real (Ioc (-r/2) (r/2))

theorem gaussianTVProfile_nonneg (r : ℝ) : 0 ≤ gaussianTVProfile r := ENNReal.toReal_nonneg

theorem gaussianTVProfile_mono : Monotone gaussianTVProfile := by
  intro r s hrs
  apply measureReal_mono (μ := gaussianReal 0 1) (h₂ := measure_ne_top _ _)
  intro x hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

@[simp] theorem gaussianTVProfile_zero : gaussianTVProfile 0 = 0 := by
  simp [gaussianTVProfile]

theorem gaussianProduct_translation {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (Measure.pi (fun i => gaussianReal (u i) 1)).map (fun x i => x i+v i) =
      Measure.pi (fun i => gaussianReal (u i+v i) 1) := by
  rw [Measure.pi_map_pi (fun i => (show Measurable (fun x : ℝ => x+v i) by fun_prop).aemeasurable)]
  simp_rw [gaussianReal_map_add_const]

theorem gaussianProduct_score_law {n : ℕ} (u w : Fin n → ℝ) :
    (Measure.pi (fun i => gaussianReal (u i) 1)).map (fun x => ∑ i, w i*x i) =
      gaussianReal (∑ i, w i*u i) ⟨∑ i, (w i)^2, Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩ := by
  have hz := (coordinateGaussianEnergyModel (Fin n)).gaussian_law (WithLp.toLp 2 w)
  have hscore : (coordinateGaussianEnergyModel (Fin n)).score (WithLp.toLp 2 w) =
      (fun x => ∑ i, w i*x i) := funext (coordinateGaussian_score w)
  rw [hscore] at hz
  simp only [EuclideanSpace.real_norm_sq_eq] at hz
  have ht := gaussianProduct_translation (fun _ : Fin n => (0:ℝ)) u
  simp only [zero_add] at ht
  rw [← ht,Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (fun x : Fin n → ℝ => ∑ i, w i*(x i+u i)) =
      (fun t => t+∑ i,w i*u i) ∘ (fun x => ∑ i,w i*x i) := by
    funext x
    simp [mul_add,Finset.sum_add_distrib]
  change (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
    (fun x => ∑ i,w i*(x i+u i)) = _
  rw [he,← Measure.map_map (by fun_prop) (by fun_prop),hz,gaussianReal_map_add_const,zero_add]

/-- Standardization of a nondegenerate Gaussian half-line. -/
theorem gaussianReal_scaled_Iic (m r a : ℝ) (hr : 0 < r) :
    (gaussianReal m ⟨r^2,sq_nonneg _⟩).real (Iic a) =
      (gaussianReal 0 1).real (Iic ((a-m)/r)) := by
  have hscale := gaussianReal_map_const_mul (μ := 0) (v := 1) r
  simp only [mul_zero,mul_one] at hscale
  have hmap : (gaussianReal 0 1).map (fun x => r*x+m) =
      gaussianReal m ⟨r^2,sq_nonneg _⟩ := by
    rw [show (fun x : ℝ => r*x+m) = (fun x => x+m) ∘ (fun x => r*x) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),hscale,gaussianReal_map_add_const]
    rw [zero_add]
    congr 1
  rw [← hmap,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext x
  simp only [mem_preimage,mem_Iic]
  constructor
  · intro h
    exact (le_div_iff₀ hr).mpr (by nlinarith)
  · intro h
    have := (le_div_iff₀ hr).mp h
    nlinarith

theorem gaussianTVProfile_Iic (r : ℝ) (hr : 0 ≤ r) :
    gaussianTVProfile r = (gaussianReal 0 1).real (Iic (r/2)) -
      (gaussianReal 0 1).real (Iic (-r/2)) := by
  unfold gaussianTVProfile
  rw [show Ioc (-r/2) (r/2) = Iic (r/2) \ Iic (-r/2) by ext; simp]
  exact measureReal_diff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic

/-- Exact finite-dimensional all-event error, with no inequality constant. -/
theorem gaussianProduct_reference_eventError_iff {n : ℕ} (u : Fin n → ℝ)
    (r : ℝ) (hr : 0 < r) (he : ∑ i,(u i)^2 = r^2) (ε : ℝ) :
    EventError (Measure.pi (fun _ : Fin n => gaussianReal 0 1))
      (Measure.pi (fun i => gaussianReal (u i) 1)) ε ↔ gaussianTVProfile r ≤ ε := by
  let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let G := coordinateGaussianEnergyModel (Fin n)
  let L := likelihood μ (G.score (WithLp.toLp 2 u))
  let A : Set (Fin n → ℝ) := {x | (∑ i,u i*x i) ≤ r^2/2}
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hL : ∀ x, L x = exp ((∑ i,u i*x i)-r^2/2) := by
    intro x
    dsimp [L,μ,G]
    rw [(coordinateGaussianEnergyModel (Fin n)).likelihood,coordinateGaussian_score,
      EuclideanSpace.real_norm_sq_eq,he]
  have hscore := centeredExpScore_of_gaussianLaw _ _ _ (G.gaussian_law (WithLp.toLp 2 u)) le_rfl
  have hLi : Integrable L μ := hscore.likelihood_integrable
  have hL0 : ∀ x, 0 ≤ L x := fun x => by rw [hL]; positivity
  have hmu : μ.withDensity (fun _ => ENNReal.ofReal (1:ℝ)) = μ := by simp
  have htilt : μ.withDensity (fun x => ENNReal.ofReal (L x)) =
      Measure.pi (fun i => gaussianReal (u i) 1) := coordinateGaussian_tilt u
  have hiff := density_eventError_iff_of_sign μ (fun _ => 1) L (integrable_const _) hLi
    (fun _ => zero_le_one) hL0 (by simpa [L,μ] using hscore.likelihood_total.symm)
    A hA (fun x hx => by rw [hL]; apply exp_le_one_iff.mpr; exact sub_nonpos.mpr hx)
    (fun x hx => by rw [hL]; apply one_le_exp_iff.mpr; exact sub_nonneg.mpr (le_of_not_ge hx)) ε
  rw [hmu,htilt] at hiff
  have hmass (v : Fin n → ℝ) :
      (Measure.pi (fun i => gaussianReal (v i) 1)).real A =
      (gaussianReal (∑ i,u i*v i) ⟨r^2,sq_nonneg _⟩).real (Iic (r^2/2)) := by
    have h := gaussianProduct_score_law v u
    have hv : (⟨∑ i, (u i)^2, Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩ : ℝ≥0) =
        ⟨r^2,sq_nonneg r⟩ := NNReal.eq he
    rw [hv] at h
    rw [← h]
    simp only [measureReal_def,Measure.map_apply (by fun_prop : Measurable (fun x : Fin n → ℝ => ∑ i,u i*x i)) measurableSet_Iic]
    rfl
  have hzero := hmass (fun _ => 0)
  simp only [mul_zero,Finset.sum_const_zero] at hzero
  have hu := hmass u
  simp only [← pow_two,he] at hu
  rw [gaussianReal_scaled_Iic _ _ _ hr] at hzero hu
  have hplus : (r^2/2-0)/r = r/2 := by field_simp; ring
  have hminus : (r^2/2-r^2)/r = -r/2 := by field_simp; ring
  rw [hplus] at hzero
  rw [hminus] at hu
  have hintegral : (∫ x in A, 1-L x ∂μ) = gaussianTVProfile r := by
    rw [integral_sub (integrable_const _).integrableOn hLi.integrableOn]
    have hl := withDensity_real_apply μ L hLi hL0 A hA
    rw [htilt] at hl
    rw [← hl,integral_const,smul_eq_mul,mul_one]
    rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter]
    change μ.real A - _ = _
    rw [hzero,hu,gaussianTVProfile_Iic r hr.le]
  rwa [hintegral] at hiff

@[simp] theorem eventError_self_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ε : ℝ) : EventError P P ε ↔ 0 ≤ ε := by
  constructor
  · intro h
    simpa using h ∅ MeasurableSet.empty
  · intro h A _
    simpa using h

theorem gaussianProduct_eventError_iff_fin {n : ℕ} (u v : Fin n → ℝ) (ε : ℝ) :
    EventError (Measure.pi (fun i => gaussianReal (u i) 1))
      (Measure.pi (fun i => gaussianReal (v i) 1)) ε ↔
      gaussianTVProfile (sqrt (∑ i,(u i-v i)^2)) ≤ ε := by
  have he0 : 0 ≤ ∑ i,(u i-v i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hz : (∑ i,(u i-v i)^2) = 0
  · have huv : u = v := by
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i-v i))).mp hz i (Finset.mem_univ i)
      nlinarith [sq_nonneg (u i-v i)]
    simp [huv,eventError_self_iff]
  · have hr : 0 < sqrt (∑ i,(u i-v i)^2) := sqrt_pos.mpr (lt_of_le_of_ne he0 (Ne.symm hz))
    have henergy : (∑ i,(v i-u i)^2) = (sqrt (∑ i,(u i-v i)^2))^2 := by
      rw [sq_sqrt he0]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have href := gaussianProduct_reference_eventError_iff (fun i => v i-u i) _ hr henergy ε
    constructor
    · intro h
      have hh := h.map (fun x i => x i-u i) (by fun_prop)
      have htrans (w : Fin n → ℝ) := gaussianProduct_translation w (fun i => -u i)
      simp only [← sub_eq_add_neg] at htrans
      rw [htrans u,htrans v] at hh
      simp only [sub_self] at hh
      exact href.mp hh
    · intro h
      have hh := (href.mpr h).map (fun x i => x i+u i) (by fun_prop)
      rw [gaussianProduct_translation,gaussianProduct_translation] at hh
      simpa only [zero_add,sub_add_cancel] using hh

theorem gaussianProduct_eventError_iff {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (ε : ℝ) :
    EventError (Measure.pi (fun i => gaussianReal (u i) 1))
      (Measure.pi (fun i => gaussianReal (v i) 1)) ε ↔
      gaussianTVProfile (sqrt (∑ i,(u i-v i)^2)) ≤ ε := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have he : (∑ i : Fin (Fintype.card ι),(u (e i)-v (e i))^2) = ∑ i,(u i-v i)^2 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  constructor
  · intro h
    have hh := h.map (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) e.symm) (by fun_prop)
    have hmap (w : ι → ℝ) :
        (Measure.pi (fun i => gaussianReal (w i) 1)).map
          (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) e.symm) =
        Measure.pi (fun i => gaussianReal (w (e i)) 1) := by
      convert Measure.pi_map_piCongrLeft e.symm (fun i => gaussianReal (w (e i)) 1) using 1; simp
    rw [hmap u,hmap v] at hh
    simpa only [Function.comp_def,he] using (gaussianProduct_eventError_iff_fin (u ∘ e) (v ∘ e) ε).mp hh
  · intro h
    have hh := (gaussianProduct_eventError_iff_fin (u ∘ e) (v ∘ e) ε).mpr (by simpa only [Function.comp_def,he] using h)
    have hmap := hh.map (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) (by fun_prop)
    simp only [Function.comp_def] at hmap
    rw [Measure.pi_map_piCongrLeft e (fun i => gaussianReal (u i) 1),
      Measure.pi_map_piCongrLeft e (fun i => gaussianReal (v i) 1)] at hmap
    exact hmap

/-- Signed smooth extension of the TV profile, useful for its derivative at zero. -/
def gaussianTVPrimitive (r : ℝ) : ℝ :=
  (∫ x in (0:ℝ)..r/2, gaussianPDFReal 0 1 x) -
  (∫ x in (0:ℝ)..(-r/2), gaussianPDFReal 0 1 x)

theorem gaussianTVProfile_eq_primitive (r : ℝ) (hr : 0 ≤ r) :
    gaussianTVProfile r = gaussianTVPrimitive r := by
  unfold gaussianTVProfile gaussianTVPrimitive
  rw [measureReal_def,gaussianReal_apply_eq_integral _ (by norm_num : (1:ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)),
    ← intervalIntegral.integral_of_le (show -r/2 ≤ r/2 by linarith)]
  have hi := integrable_gaussianPDFReal 0 1
  have h := intervalIntegral.integral_add_adjacent_intervals
    (a := 0) (b := -r/2) (c := r/2) hi.intervalIntegrable hi.intervalIntegrable
  linarith

theorem continuous_gaussianTVPrimitive : Continuous gaussianTVPrimitive := by
  have h := (integrable_gaussianPDFReal 0 1).continuous_primitive 0
  exact (h.comp (continuous_id.div_const 2)).sub
    (h.comp (continuous_id.neg.div_const 2))

theorem gaussianTVProfile_eq_max_primitive (r : ℝ) :
    gaussianTVProfile r = gaussianTVPrimitive (max r 0) := by
  by_cases hr : 0 ≤ r
  · rw [max_eq_left hr,gaussianTVProfile_eq_primitive r hr]
  · have hneg : r < 0 := lt_of_not_ge hr
    rw [max_eq_right hneg.le]
    simp [gaussianTVProfile,gaussianTVPrimitive,Ioc_eq_empty (by linarith : ¬ -r/2 < r/2)]

theorem continuous_gaussianTVProfile : Continuous gaussianTVProfile := by
  have he : gaussianTVProfile = fun r => gaussianTVPrimitive (max r 0) :=
    funext gaussianTVProfile_eq_max_primitive
  rw [he]
  exact continuous_gaussianTVPrimitive.comp (continuous_id.max continuous_const)

/-- The exact finite-dimensional comparison extends to all measurable events
of the infinite product, with the full square-summable shift distance. -/
theorem gaussianSequence_eventError_iff (u v : ℕ → ℝ)
    (hs : Summable (fun i => (u i-v i)^2)) (ε : ℝ) :
    EventError (gaussianSequence u) (gaussianSequence v) ε ↔
      gaussianTVProfile (sqrt (∑' i,(u i-v i)^2)) ≤ ε := by
  constructor
  · intro h
    have hprefix (n : ℕ) : gaussianTVProfile (sqrt (∑ i ∈ Finset.range n,(u i-v i)^2)) ≤ ε := by
      have hh := h.map (Finset.range n).restrict (Finset.measurable_restrict _)
      rw [gaussianSequence_finite_marginal,gaussianSequence_finite_marginal] at hh
      have hb := (gaussianProduct_eventError_iff (fun i : Finset.range n => u i)
        (fun i : Finset.range n => v i) ε).mp hh
      simpa only [Finset.sum_subtype (Finset.range n) (fun _ => Iff.rfl)] using hb
    have ht := continuous_gaussianTVProfile.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp hs.hasSum.tendsto_sum_nat)
    exact le_of_tendsto ht (Filter.Eventually.of_forall hprefix)
  · intro h
    apply eventError_of_finite_coordinates
    intro I
    rw [gaussianSequence_finite_marginal,gaussianSequence_finite_marginal,
      gaussianProduct_eventError_iff]
    have hi := hs.sum_le_tsum I (fun _ _ => sq_nonneg _)
    rw [Finset.sum_subtype I (fun _ => Iff.rfl)] at hi
    exact (gaussianTVProfile_mono (sqrt_le_sqrt hi)).trans h

/-- The usual standard normal cumulative distribution function. -/
def standardNormalCDF (x : ℝ) : ℝ := (gaussianReal 0 1).real (Iic x)

theorem standardNormalCDF_neg (x : ℝ) : standardNormalCDF (-x) = 1-standardNormalCDF x := by
  haveI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
  have hn := gaussianReal_map_neg (μ := 0) (v := 1)
  simp only [neg_zero] at hn
  have hs : (gaussianReal 0 1).real (Iic (-x)) = (gaussianReal 0 1).real (Ici x) := by
    calc
      _ = ((gaussianReal 0 1).map (fun y : ℝ => -y)).real (Iic (-x)) := by rw [hn]
      _ = _ := by
        rw [map_measureReal_apply measurable_neg measurableSet_Iic]
        congr 1
        ext y
        simp only [mem_preimage,mem_Iic,mem_Ici]
        constructor <;> intro h <;> linarith
  unfold standardNormalCDF
  rw [hs,← compl_Iio,measureReal_compl measurableSet_Iio,probReal_univ]
  rw [measureReal_congr Iio_ae_eq_Iic]

/-- CDF presentation of the exact Gaussian total-variation profile. -/
theorem gaussianTVProfile_cdf (r : ℝ) (hr : 0 ≤ r) :
    gaussianTVProfile r = 2*standardNormalCDF (r/2)-1 := by
  rw [gaussianTVProfile_Iic r hr]
  change standardNormalCDF (r/2)-standardNormalCDF (-r/2)=_
  rw [neg_div,standardNormalCDF_neg]
  ring

end
end OptimalQuadrature.LeCamLikelihood
