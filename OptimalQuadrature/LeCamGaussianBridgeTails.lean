import OptimalQuadrature.LeCamGaussianBlockProfile

/-! Explicit Gaussian bridge tail bounds from its exact precision moment. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

def splitCoordinate {m : ℕ} (i : Fin (m+1)) (z : (Fin m → ℝ) × ℝ) : ℝ :=
  Fin.lastCases z.2 z.1 i

theorem splitCoordinate_preserving {m : ℕ} (v : Fin (m+1) → ℝ≥0) (i : Fin (m+1)) :
    MeasurePreserving (splitCoordinate i) (splitGaussian v) (gaussianReal 0 (v i)) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hf : splitCoordinate (Fin.last m)=(Prod.snd : (Fin m → ℝ) × ℝ → ℝ) := by
      funext z; simp [splitCoordinate]
    rw [hf]
    exact
      (measurePreserving_snd (μ := Measure.pi (fun j : Fin m => gaussianReal 0 (v j.castSucc)))
        (ν := gaussianReal 0 (v (Fin.last m))))
  · have hf : splitCoordinate j.castSucc=(fun z : (Fin m → ℝ) × ℝ => z.1 j) := by
      funext z; simp [splitCoordinate]
    rw [hf]
    exact
      (measurePreserving_eval (fun j : Fin m => gaussianReal 0 (v j.castSucc)) j).comp
        (measurePreserving_fst (ν := gaussianReal 0 (v (Fin.last m))))

theorem preserving_integral_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    (g : β → ℝ) (hg : AEStronglyMeasurable g ν) :
    ∫ x,g (f x) ∂μ=∫ y,g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

theorem gaussian_second_moment (v : ℝ≥0) : ∫ x : ℝ,x^2 ∂gaussianReal 0 v=(v:ℝ) := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simp only [id_eq,integral_id_gaussianReal,sub_zero] at h
  simpa using h

def splitEnergy {m : ℕ} (v : Fin (m+1) → ℝ≥0) (z : (Fin m → ℝ) × ℝ) : ℝ :=
  ∑ i,(splitCoordinate i z)^2/(v i:ℝ)

def bridgeEnergy {m : ℕ} (v : Fin (m+1) → ℝ≥0) (x : Fin m → ℝ) : ℝ :=
  ∑ i,(zeroSumLift x i)^2/(v i:ℝ)

theorem splitEnergy_integrable {m : ℕ} (v : Fin (m+1) → ℝ≥0) :
    Integrable (splitEnergy v) (splitGaussian v) := by
  apply integrable_finset_sum
  intro i _
  exact ((memLp_id_gaussianReal 2).comp_measurePreserving
    (splitCoordinate_preserving v i)).integrable_sq.div_const _

theorem splitEnergy_integral {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    ∫ z,splitEnergy v z ∂splitGaussian v=(m:ℝ)+1 := by
  unfold splitEnergy
  have hi : ∀ i,Integrable (fun z => (splitCoordinate i z)^2/(v i:ℝ)) (splitGaussian v) :=
    fun i => ((memLp_id_gaussianReal 2).comp_measurePreserving
      (splitCoordinate_preserving v i)).integrable_sq.div_const _
  rw [integral_finset_sum _ (fun i _ => hi i)]
  have hi2 : ∀ i, (∫ z,(splitCoordinate i z)^2 ∂splitGaussian v)=(v i:ℝ) := fun i =>
    (preserving_integral_real (splitCoordinate_preserving v i) (fun y : ℝ => y^2) (by fun_prop)).trans
      (gaussian_second_moment (v i))
  simp_rw [integral_div,hi2,div_self (NNReal.coe_ne_zero.mpr (hv _))]
  simp

/-- Each lifted coordinate is a linear functional on the free coordinates. -/
def liftedCoordinateCLM {m : ℕ} (i : Fin (m+1)) : (Fin m → ℝ) →L[ℝ] ℝ :=
  Fin.lastCases (-(∑ j : Fin m,ContinuousLinearMap.proj j)) (fun j => ContinuousLinearMap.proj j) i

theorem liftedCoordinateCLM_apply {m : ℕ} (i : Fin (m+1)) (x : Fin m → ℝ) :
    liftedCoordinateCLM i x=zeroSumLift x i := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [liftedCoordinateCLM,zeroSumLift]

theorem bridgeEnergy_integrable {m : ℕ} (v : Fin (m+1) → ℝ≥0) :
    Integrable (bridgeEnergy v) (bridgeGaussianMeasure v) := by
  apply integrable_finset_sum
  intro i _
  have h := (IsGaussian.memLp_dual (bridgeGaussianMeasure v) (liftedCoordinateCLM i) 2 (by norm_num)).integrable_sq.div_const (v i:ℝ)
  simpa only [liftedCoordinateCLM_apply] using h

theorem bridgeEnergy_nonneg {m : ℕ} (v : Fin (m+1) → ℝ≥0) (x : Fin m → ℝ) :
    0≤bridgeEnergy v x := Finset.sum_nonneg (fun _ _ => by positivity)

theorem bridgeEnergy_measurable {m : ℕ} (v : Fin (m+1) → ℝ≥0) :
    Measurable (bridgeEnergy v) := by
  unfold bridgeEnergy
  simp_rw [← liftedCoordinateCLM_apply]
  fun_prop

theorem bridgeCoordinates_gaussian_preserving {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (hv : ∀ i,v i≠0) :
    MeasurePreserving (bridgeCoordinates
      (fun i => (v i.castSucc:ℝ)/varianceTotal (fun j => (v j:ℝ))))
      (splitGaussian v) ((bridgeGaussianMeasure v).prod (gaussianReal 0 (∑ i,v i))) := by
  refine ⟨(bridgeCoordinates _).measurable,?_⟩
  rw [bridgeGaussian_factorization v hv,bridgeGaussianMeasure_withDensity v hv]

theorem splitEnergy_inverse {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (z : (Fin m → ℝ) × ℝ) :
    splitEnergy v ((bridgeCoordinates
      (fun i => (v i.castSucc:ℝ)/varianceTotal (fun j => (v j:ℝ)))).symm z)=
      bridgeEnergy v z.1+z.2^2/varianceTotal (fun i => (v i:ℝ)) := by
  rcases z with ⟨x,t⟩
  have hV := ne_of_gt (varianceTotal_pos v hv)
  have hi := bridgeCoordinates_inverse_lift (fun i => (v i:ℝ)) x t hV
  dsimp only at hi
  unfold splitEnergy splitCoordinate
  simp_rw [show ∀ i, _ = independentLift (fun j => (v j:ℝ)) x t i from fun i => congrFun hi i]
  have he := conservation_energy_split (fun i => (v i:ℝ))
    (independentLift (fun i => (v i:ℝ)) x t) (fun i => NNReal.coe_ne_zero.mpr (hv i)) hV
  rw [independentLift_sum _ _ _ hV] at he
  have hp := conservationProjection_inverse (fun i => (v i:ℝ)) (zeroSumLift x) t hV (zeroSumLift_sum x)
  change conservationProjection _ (independentLift _ x t)=zeroSumLift x at hp
  rw [hp] at he
  exact he

/-- There are exactly `m` Gaussian degrees of freedom after conserving one total. -/
theorem bridgeEnergy_integral {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    ∫ x,bridgeEnergy v x ∂bridgeGaussianMeasure v=(m:ℝ) := by
  have he := (bridgeCoordinates_gaussian_preserving v hv).symm
  have h := preserving_integral_real he (splitEnergy v) (splitEnergy_integrable v).aestronglyMeasurable
  simp_rw [splitEnergy_inverse v hv] at h
  rw [splitEnergy_integral v hv] at h
  have hb := (bridgeEnergy_integrable v).comp_fst (gaussianReal 0 (∑ i,v i))
  have ht := ((memLp_id_gaussianReal (μ := 0) (v := ∑ i,v i) 2).integrable_sq.div_const
    (varianceTotal (fun i => (v i:ℝ)))).comp_snd (bridgeGaussianMeasure v)
  simp only [id_eq] at ht
  rw [integral_add hb ht] at h
  have hfst := preserving_integral_real (measurePreserving_fst
    (μ := bridgeGaussianMeasure v) (ν := gaussianReal 0 (∑ i,v i)))
    (bridgeEnergy v) (bridgeEnergy_integrable v).aestronglyMeasurable
  have hsnd := preserving_integral_real (measurePreserving_snd
    (μ := bridgeGaussianMeasure v) (ν := gaussianReal 0 (∑ i,v i)))
    (fun t : ℝ => t^2/varianceTotal (fun i => (v i:ℝ))) (by fun_prop)
  rw [hfst,hsnd,integral_div,gaussian_second_moment] at h
  have hs : ((∑ i,v i:ℝ≥0):ℝ)=varianceTotal (fun i => (v i:ℝ)) := by simp [varianceTotal]
  rw [hs,div_self (ne_of_gt (varianceTotal_pos v hv))] at h
  linarith

/-- Uniform quadratic tail: the constant counts free dimensions, not block sizes. -/
theorem bridgeGaussian_energy_tail {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (hv : ∀ i,v i≠0) (R : ℝ) (hR : 0<R) :
    (bridgeGaussianMeasure v).real {x | R^2≤bridgeEnergy v x}≤(m:ℝ)/R^2 := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (bridgeEnergy_nonneg v)) (bridgeEnergy_integrable v) (R^2)
  rw [bridgeEnergy_integral v hv] at h
  exact (le_div_iff₀ (sq_pos_of_pos hR)).mpr (by nlinarith)

/-- A central box containing the energy ellipsoid has the same tail guarantee. -/
theorem bridgeGaussian_coordinate_tail {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (hv : ∀ i,v i≠0) (R : ℝ) (hR : 0<R) :
    (bridgeGaussianMeasure v).real
      {x | ∃ i,(R^2)*(v i:ℝ)≤(zeroSumLift x i)^2}≤(m:ℝ)/R^2 := by
  apply le_trans (measureReal_mono ?_) (bridgeGaussian_energy_tail v hv R hR)
  intro x hx
  rcases hx with ⟨i,hi⟩
  have hp : 0<(v i:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i))
  have hterm : R^2≤(zeroSumLift x i)^2/(v i:ℝ) := (le_div_iff₀ hp).mpr hi
  change R^2≤∑ j,(zeroSumLift x j)^2/(v j:ℝ)
  exact hterm.trans (Finset.single_le_sum (f := fun j => (zeroSumLift x j)^2/(v j:ℝ)) (fun j _ => by positivity) (Finset.mem_univ i))

theorem bridgeGaussian_tail_budget_tendsto (m : ℕ) :
    Filter.Tendsto (fun R : ℝ => (m:ℝ)/R^2) Filter.atTop (nhds 0) :=
  Filter.Tendsto.div_atTop tendsto_const_nhds (Filter.tendsto_pow_atTop (by decide : 2≠0))

/-- The bound is uniform even if all block variances vary with the radius. -/
theorem bridgeGaussian_tail_tendsto {m : ℕ} (v : ℝ → Fin (m+1) → ℝ≥0)
    (hv : ∀ R i,v R i≠0) :
    Filter.Tendsto (fun R : ℝ => (bridgeGaussianMeasure (v R)).real
      {x | R^2≤bridgeEnergy (v R) x}) Filter.atTop (nhds 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
    _ (bridgeGaussian_tail_budget_tendsto m)
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with R hR
  exact bridgeGaussian_energy_tail (v R) (hv R) R hR

theorem bridgeProfile_measurable {m : ℕ} (v : Fin (m+1) → ℝ≥0) :
    Measurable (fun x => Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)) := by
  unfold bridgeVarianceLog
  simp_rw [← liftedCoordinateCLM_apply]
  fun_prop

theorem bridgeProfile_integrable {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    Integrable (fun x => Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)) := by
  refine ⟨(bridgeProfile_measurable v).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)),
    bridgeGaussian_normalization v hv]
  norm_num

theorem bridgeProfile_integral {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    ∫ x,Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)=1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _))
    (bridgeProfile_measurable v).aestronglyMeasurable,bridgeGaussian_normalization v hv]
  norm_num

theorem bridgeProfile_setIntegral {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (s : Set (Fin m → ℝ)) (hs : MeasurableSet s) :
    ∫ x in s,Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)=
      (bridgeGaussianMeasure v).real s := by
  rw [measureReal_def,bridgeGaussianMeasure_withDensity v hv,withDensity_apply _ hs]
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _))
    (bridgeProfile_measurable v).aestronglyMeasurable

end
end OptimalQuadrature.LeCamBlock
