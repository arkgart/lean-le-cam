import OptimalQuadrature.LeCamGaussianProductDensity

/-! The normalized density of a Gaussian conditioned on one conserved total. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal
noncomputable section

def normalLog (v x : ℝ) : ℝ :=
  -(Real.log (2*Real.pi)+Real.log v)/2-x^2/(2*v)

theorem exp_normalLog (v : ℝ≥0) (hv : v≠0) (x : ℝ) :
    Real.exp (normalLog v x)=gaussianPDFReal 0 v x := by
  have hp : 0<(v:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpi : 0<2*Real.pi := by positivity
  rw [normalLog, Real.exp_sub, neg_div, Real.exp_neg, Real.exp_half,
    ← Real.log_mul (ne_of_gt hpi) (ne_of_gt hp), Real.exp_log (mul_pos hpi hp)]
  simp only [gaussianPDFReal, sub_zero, div_eq_mul_inv]
  rw [← Real.exp_neg]
  congr 2
  ring

def bridgeVarianceLog {m : ℕ} (v : Fin (m+1) → ℝ) (x : Fin m → ℝ) : ℝ :=
  (Real.log (varianceTotal v)-∑ i,Real.log (v i)-(m:ℝ)*Real.log (2*Real.pi))/2
    -∑ i,(zeroSumLift x i)^2/(2*v i)

/-- Reconstruct independent coordinates from a bridge displacement and its total. -/
def independentLift {m : ℕ} (v : Fin (m+1) → ℝ) (x : Fin m → ℝ) (t : ℝ) :=
  fun i => zeroSumLift x i+v i/varianceTotal v*t

theorem independentLift_sum {m : ℕ} (v : Fin (m+1) → ℝ) (x : Fin m → ℝ)
    (t : ℝ) (hV : varianceTotal v≠0) : ∑ i,independentLift v x t i=t := by
  simp only [independentLift, Finset.sum_add_distrib, zeroSumLift_sum, zero_add,
    ← Finset.sum_mul, ← Finset.sum_div, show (∑ i,v i)=varianceTotal v from rfl,
    div_self hV, one_mul]

theorem independentLift_energy {m : ℕ} (v : Fin (m+1) → ℝ) (x : Fin m → ℝ)
    (t : ℝ) (hv : ∀ i,v i≠0) (hV : varianceTotal v≠0) :
    ∑ i,(independentLift v x t i)^2/(2*v i)=
      (∑ i,(zeroSumLift x i)^2/(2*v i))+t^2/(2*varianceTotal v) := by
  have h := conservation_energy_split v (independentLift v x t) hv hV
  rw [independentLift_sum v x t hV] at h
  have hp := conservationProjection_inverse v (zeroSumLift x) t hV (zeroSumLift_sum x)
  change conservationProjection v (independentLift v x t)=zeroSumLift x at hp
  rw [hp] at h
  simp_rw [show ∀ a b : ℝ,a^2/(2*b)=(a^2/b)/2 by intros; ring,
    ← Finset.sum_div]
  linarith

theorem normalLog_split {m : ℕ} (v : Fin (m+1) → ℝ) (x : Fin m → ℝ)
    (t : ℝ) (hv : ∀ i,v i≠0) (hV : varianceTotal v≠0) :
    (∑ i,normalLog (v i) (independentLift v x t i))=
      bridgeVarianceLog v x+normalLog (varianceTotal v) t := by
  unfold normalLog bridgeVarianceLog
  rw [Finset.sum_sub_distrib, independentLift_energy v x t hv hV]
  simp only [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- The independent source distribution in split coordinates. -/
def splitGaussian {m : ℕ} (v : Fin (m+1) → ℝ≥0) : Measure ((Fin m → ℝ) × ℝ) :=
  (Measure.pi (fun i => gaussianReal 0 (v i.castSucc))).prod (gaussianReal 0 (v (Fin.last m)))

instance splitGaussian_probability {m : ℕ} (v : Fin (m+1) → ℝ≥0) :
    IsProbabilityMeasure (splitGaussian v) := by unfold splitGaussian; infer_instance

def bridgeGaussianMeasure {m : ℕ} (v : Fin (m+1) → ℝ≥0) : Measure (Fin m → ℝ) :=
  (splitGaussian v).map (fun z => (bridgeCoordinates
    (fun i => (v i.castSucc:ℝ)/varianceTotal (fun j => (v j:ℝ))) z).1)

instance bridgeGaussianMeasure_probability {m : ℕ} (v : Fin (m+1) → ℝ≥0) :
    IsProbabilityMeasure (bridgeGaussianMeasure v) := by
  unfold bridgeGaussianMeasure
  exact Measure.isProbabilityMeasure_map ((measurable_fst.comp (bridgeCoordinates _).measurable).aemeasurable)

def splitGaussianDensity {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (z : (Fin m → ℝ) × ℝ) : ℝ≥0∞ :=
  (∏ i,gaussianPDF 0 (v i.castSucc) (z.1 i))*gaussianPDF 0 (v (Fin.last m)) z.2

theorem splitGaussian_withDensity {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    splitGaussian v=(volume.prod volume).withDensity (splitGaussianDensity v) := by
  haveI : ∀ i : Fin m, IsProbabilityMeasure (volume.withDensity (gaussianPDF 0 (v i.castSucc))) :=
    fun i => by rw [← gaussianReal_of_var_ne_zero 0 (hv _)]; infer_instance
  unfold splitGaussian
  simp_rw [gaussianReal_of_var_ne_zero 0 (hv _)]
  rw [pi_withDensity_fin _ (fun _ => measurable_gaussianPDF _ _)]
  exact prod_withDensity (by fun_prop) (measurable_gaussianPDF _ _)

theorem splitGaussianDensity_exp {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (z : (Fin m → ℝ) × ℝ) :
    splitGaussianDensity v z=ENNReal.ofReal (Real.exp
      (∑ i,normalLog (v i) (Fin.lastCases z.2 z.1 i))) := by
  rw [Fin.sum_univ_castSucc, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Real.exp_sum]
  simp_rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), exp_normalLog _ (hv _)]
  rfl

theorem bridgeCoordinates_inverse_lift {m : ℕ} (v : Fin (m+1) → ℝ)
    (x : Fin m → ℝ) (t : ℝ) (hV : varianceTotal v≠0) :
    let z := (bridgeCoordinates (fun i => v i.castSucc/varianceTotal v)).symm (x,t)
    Fin.lastCases z.2 z.1=independentLift v x t := by
  dsimp [bridgeCoordinates, totalShear, centerShear]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last, independentLift, zeroSumLift_last]
    have hsum : (∑ j : Fin m,v j.castSucc)+v (Fin.last m)=varianceTotal v :=
      (Fin.sum_univ_castSucc v).symm
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    field_simp
    nlinarith [congrArg (fun a => t*a) hsum]
  · simp [independentLift]

theorem splitGaussianDensity_factor {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (hv : ∀ i,v i≠0) (hV : varianceTotal (fun i => (v i:ℝ))≠0)
    (z : (Fin m → ℝ) × ℝ) :
    splitGaussianDensity v ((bridgeCoordinates
      (fun i => (v i.castSucc:ℝ)/varianceTotal (fun j => (v j:ℝ)))).symm z)=
    ENNReal.ofReal (Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) z.1)) *
      gaussianPDF 0 (∑ i,v i) z.2 := by
  rcases z with ⟨x,t⟩
  rw [splitGaussianDensity_exp v hv]
  have hi := bridgeCoordinates_inverse_lift (fun i => (v i:ℝ)) x t hV
  dsimp only at hi
  simp_rw [show ∀ i, _ = independentLift (fun j => (v j:ℝ)) x t i from fun i => congrFun hi i]
  rw [
    normalLog_split _ _ _ (fun i => NNReal.coe_ne_zero.mpr (hv i)) hV,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  have hs : ((∑ i,v i:ℝ≥0):ℝ)=varianceTotal (fun i => (v i:ℝ)) := by
    simp [varianceTotal]
  rw [← hs, exp_normalLog _ (by exact_mod_cast hs ▸ hV)]
  rfl

theorem varianceTotal_pos {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    0<varianceTotal (fun i => (v i:ℝ)) := by
  exact Finset.sum_pos (fun i _ => NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i)))
    Finset.univ_nonempty

/-- Conservation and total coordinates have an exactly factorized density. -/
theorem bridgeGaussian_factorization {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    (splitGaussian v).map (bridgeCoordinates
      (fun i => (v i.castSucc:ℝ)/varianceTotal (fun j => (v j:ℝ))))=
    ((volume : Measure (Fin m → ℝ)).withDensity
      (fun x => ENNReal.ofReal (Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)))).prod
      (gaussianReal 0 (∑ i,v i)) := by
  have hV := ne_of_gt (varianceTotal_pos v hv)
  have hsum : (∑ i,v i)≠0 := by
    have : ((∑ i,v i:ℝ≥0):ℝ)≠0 := by simpa [varianceTotal] using hV
    exact_mod_cast this
  rw [splitGaussian_withDensity v hv,
    preserving_map_withDensity _ _ (bridgeCoordinates_preserving _)
      _ (by unfold splitGaussianDensity; fun_prop)]
  simp_rw [splitGaussianDensity_factor v hv hV]
  rw [gaussianReal_of_var_ne_zero 0 hsum,
    prod_withDensity (by
      unfold bridgeVarianceLog
      simp_rw [Fin.sum_univ_castSucc, zeroSumLift_castSucc, zeroSumLift_last]
      fun_prop) (measurable_gaussianPDF _ _)]

/-- The local-limit Gaussian profile is the density of the actual projected
Gaussian probability measure, with respect to free-coordinate Lebesgue measure. -/
theorem bridgeGaussianMeasure_withDensity {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (hv : ∀ i,v i≠0) :
    bridgeGaussianMeasure v=(volume : Measure (Fin m → ℝ)).withDensity
      (fun x => ENNReal.ofReal (Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x))) := by
  unfold bridgeGaussianMeasure
  change (splitGaussian v).map (Prod.fst ∘ bridgeCoordinates
    (fun i => (v i.castSucc:ℝ)/varianceTotal (fun j => (v j:ℝ))))=_
  rw [← Measure.map_map measurable_fst (bridgeCoordinates _).measurable,
    bridgeGaussian_factorization v hv, Measure.map_fst_prod]
  simp

/-- Exact normalization, including the degenerate zero-dimensional free space. -/
theorem bridgeGaussian_normalization {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (hv : ∀ i,v i≠0) :
    ∫⁻ x : Fin m → ℝ, ENNReal.ofReal (Real.exp (bridgeVarianceLog (fun i => (v i:ℝ)) x))=1 := by
  have h := measure_univ (μ := bridgeGaussianMeasure v)
  rw [bridgeGaussianMeasure_withDensity v hv, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  exact h

end
end OptimalQuadrature.LeCamBlock
