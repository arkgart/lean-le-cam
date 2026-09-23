import OptimalQuadrature.LeCamGaussianRealization
import OptimalQuadrature.LeCamGaussianProductDensity

/-! Identify Gaussian energy likelihoods with actual shifted Gaussian products. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal BigOperators
noncomputable section

def coordinateGaussianEnergyModel (ι : Type*) [Fintype ι] :
    GaussianEnergyModel (EuclideanSpace ℝ ι) (Measure.pi (fun _ : ι => gaussianReal 0 1)) where
  score :=
    { toFun := fun u x => inner ℝ u (WithLp.toLp 2 x)
      map_add' := by intro u v; funext x; exact inner_add_left _ _ _
      map_smul' := by intro a u; funext x; simp [real_inner_smul_left] }
  gaussian_law u := by
    have h := (finiteGaussianEnergyModel (EuclideanSpace ℝ ι)).gaussian_law u
    change (stdGaussian (EuclideanSpace ℝ ι)).map (innerSL ℝ u)=_ at h
    rw [← map_pi_eq_stdGaussian,Measure.map_map (by fun_prop) (by fun_prop)] at h
    exact h

theorem coordinateGaussian_score {ι : Type*} [Fintype ι] (u x : ι → ℝ) :
    (coordinateGaussianEnergyModel ι).score (WithLp.toLp 2 u) x=∑ i,u i*x i := by
  change inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 x)=_
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change x i*u i=u i*x i
  ring

theorem gaussianPDF_shift_factor (u x : ℝ) :
    gaussianPDF 0 1 x*ENNReal.ofReal (exp (u*x-u^2/2))=gaussianPDF u 1 x := by
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero]
  rw [mul_assoc,← exp_add]
  congr 2
  ring

/-- The normalized linear-score tilt is exactly the product Gaussian with the
specified mean, not merely a family having the same first two moments. -/
theorem coordinateGaussian_tilt {n : ℕ} (u : Fin n → ℝ) :
    likelihoodMeasure (Measure.pi (fun _ : Fin n => gaussianReal 0 1))
      ((coordinateGaussianEnergyModel (Fin n)).score (WithLp.toLp 2 u))=
        Measure.pi (fun i => gaussianReal (u i) 1) := by
  have he : (fun x => ENNReal.ofReal (likelihood
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1))
      ((coordinateGaussianEnergyModel (Fin n)).score (WithLp.toLp 2 u)) x))=
      (fun x => ∏ i,ENNReal.ofReal (exp (u i*x i-(u i)^2/2))) := by
    funext x
    rw [(coordinateGaussianEnergyModel (Fin n)).likelihood,coordinateGaussian_score,
      EuclideanSpace.real_norm_sq_eq]
    rw [Finset.sum_div,← Finset.sum_sub_distrib,exp_sum]
    exact ENNReal.ofReal_prod_of_nonneg (fun i _ => exp_nonneg _)
  have hz : (Measure.pi (fun _ : Fin n => gaussianReal 0 1))=
      (volume : Measure (Fin n → ℝ)).withDensity (fun x => ∏ i : Fin n,gaussianPDF 0 1 (x i)) := by
    haveI : IsProbabilityMeasure (volume.withDensity (gaussianPDF 0 1)) := by
      rw [← gaussianReal_of_var_ne_zero 0 (by norm_num : (1:ℝ≥0)≠0)]
      infer_instance
    simp_rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1:ℝ≥0)≠0)]
    exact LeCamBlock.pi_withDensity_fin _ (fun _ => measurable_gaussianPDF _ _)
  have hu : Measure.pi (fun i : Fin n => gaussianReal (u i) 1)=
      (volume : Measure (Fin n → ℝ)).withDensity (fun x => ∏ i,gaussianPDF (u i) 1 (x i)) := by
    haveI : ∀ i,IsProbabilityMeasure (volume.withDensity (gaussianPDF (u i) 1)) := fun i => by
      rw [← gaussianReal_of_var_ne_zero (u i) (by norm_num : (1:ℝ≥0)≠0)]
      infer_instance
    simp_rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1:ℝ≥0)≠0)]
    exact LeCamBlock.pi_withDensity_fin _ (fun _ => measurable_gaussianPDF _ _)
  unfold likelihoodMeasure
  rw [he,hz,hu,← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply,← Finset.prod_mul_distrib,gaussianPDF_shift_factor]

/-- Actual finite Gaussian products satisfy the energy TV bound. -/
theorem gaussianProduct_eventError_fin {n : ℕ} (u v : Fin n → ℝ) (r : ℝ)
    (hr : 0<r) (henergy : ∑ i,(u i-v i)^2≤r^2) :
    EventError (Measure.pi (fun i => gaussianReal (u i) 1))
      (Measure.pi (fun i => gaussianReal (v i) 1)) (r/2) := by
  rw [← coordinateGaussian_tilt u,← coordinateGaussian_tilt v]
  apply (coordinateGaussianEnergyModel (Fin n)).energy_event_error _ _ r hr
  simpa [EuclideanSpace.real_norm_sq_eq] using henergy

/-- Reindexing removes any dependence on a particular finite coordinate type. -/
theorem gaussianProduct_eventError {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (r : ℝ) (hr : 0<r) (henergy : ∑ i,(u i-v i)^2≤r^2) :
    EventError (Measure.pi (fun i => gaussianReal (u i) 1))
      (Measure.pi (fun i => gaussianReal (v i) 1)) (r/2) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have he : ∑ i : Fin (Fintype.card ι),(u (e i)-v (e i))^2=∑ i,(u i-v i)^2 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have h := gaussianProduct_eventError_fin (u ∘ e) (v ∘ e) r hr (by simpa [Function.comp_def,he] using henergy)
  have hh := h.map (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) (by fun_prop)
  change EventError ((Measure.pi (fun i => gaussianReal (u (e i)) 1)).map _)
    ((Measure.pi (fun i => gaussianReal (v (e i)) 1)).map _) (r/2) at hh
  rw [Measure.pi_map_piCongrLeft e (fun i => gaussianReal (u i) 1),
    Measure.pi_map_piCongrLeft e (fun i => gaussianReal (v i) 1)] at hh
  exact hh

end
end OptimalQuadrature.LeCamLikelihood
