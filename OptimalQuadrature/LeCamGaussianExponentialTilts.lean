import OptimalQuadrature.LeCamGaussianBridgeTails

/-! Explicit exponential tilt and exponential tail budgets for the Gaussian
bridge, obtained by comparison with the bridge at doubled variance. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory Real Set
open scoped BigOperators NNReal ENNReal
noncomputable section

def bridgeLinearScore {m : ℕ} (t : Fin (m+1) → ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑ i,t i*zeroSumLift x i

def gaussianTiltWeight {m : ℕ} (v : Fin (m+1) → ℝ≥0) (t : Fin (m+1) → ℝ)
    (x : Fin m → ℝ) : ℝ := exp (bridgeLinearScore t x)*exp (bridgeVarianceLog (fun i => (v i:ℝ)) x)

theorem bridgeVarianceLog_double {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (x : Fin m → ℝ) :
    bridgeVarianceLog (fun i => ((2*v i:ℝ≥0):ℝ)) x=
      bridgeVarianceLog (fun i => (v i:ℝ)) x+bridgeEnergy v x/4-(m:ℝ)*log 2/2 := by
  have hsum : varianceTotal (fun i => ((2*v i:ℝ≥0):ℝ))=2*varianceTotal (fun i => (v i:ℝ)) := by
    simp [varianceTotal,Finset.mul_sum]
  have hlog : ∀ i,log ((2*v i:ℝ≥0):ℝ)=log 2+log (v i:ℝ) := by
    intro i
    push_cast
    rw [log_mul (by norm_num) (NNReal.coe_ne_zero.mpr (hv i))]
  have hquad : ∀ i,(zeroSumLift x i)^2/(2*((2*v i:ℝ≥0):ℝ))=
      ((zeroSumLift x i)^2/(v i:ℝ))/4 := by intro i; push_cast; ring
  unfold bridgeVarianceLog bridgeEnergy
  rw [hsum,log_mul (by norm_num) (ne_of_gt (varianceTotal_pos v hv))]
  simp_rw [hlog,hquad]
  have hquad' : ∀ i,(zeroSumLift x i)^2/(2*(v i:ℝ))=((zeroSumLift x i)^2/(v i:ℝ))/2 := by intros; ring
  simp_rw [hquad',← Finset.sum_div]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem bridgeLinearScore_young {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (t : Fin (m+1) → ℝ) (x : Fin m → ℝ) :
    bridgeLinearScore t x≤2*(∑ i,(v i:ℝ)*(t i)^2)+bridgeEnergy v x/8 := by
  have hi : ∀ i,t i*zeroSumLift x i≤2*(v i:ℝ)*(t i)^2+(zeroSumLift x i)^2/(8*(v i:ℝ)) := by
    intro i
    have hp : 0<(v i:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i))
    have h : t i*zeroSumLift x i-2*(v i:ℝ)*(t i)^2≤(zeroSumLift x i)^2/(8*(v i:ℝ)) :=
      (le_div_iff₀ (show 0<8*(v i:ℝ) by positivity)).mpr (by
        nlinarith [sq_nonneg (4*(v i:ℝ)*t i-zeroSumLift x i)])
    linarith
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  unfold bridgeLinearScore bridgeEnergy
  have hdiv : ∀ i,(zeroSumLift x i)^2/(8*(v i:ℝ))=((zeroSumLift x i)^2/(v i:ℝ))/8 := by intros; ring
  simpa only [hdiv,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,mul_assoc] using h

/-- Pointwise exponential domination, retaining an energy-tail factor. -/
theorem gaussianTiltWeight_domination {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (hv : ∀ i,v i≠0) (t : Fin (m+1) → ℝ) (x : Fin m → ℝ) :
    gaussianTiltWeight v t x≤
      exp (2*(∑ i,(v i:ℝ)*(t i)^2)+(m:ℝ)*log 2/2-bridgeEnergy v x/8)*
        exp (bridgeVarianceLog (fun i => ((2*v i:ℝ≥0):ℝ)) x) := by
  unfold gaussianTiltWeight
  rw [← exp_add,← exp_add,bridgeVarianceLog_double v hv]
  apply exp_le_exp.mpr
  linarith [bridgeLinearScore_young v hv t x]

theorem gaussianTiltWeight_integrable {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (hv : ∀ i,v i≠0) (t : Fin (m+1) → ℝ) : Integrable (gaussianTiltWeight v t) := by
  have h2 : ∀ i,2*v i≠0 := fun i => mul_ne_zero (by norm_num) (hv i)
  apply ((bridgeProfile_integrable (fun i => 2*v i) h2).const_mul
    (exp (2*(∑ i,(v i:ℝ)*(t i)^2)+(m:ℝ)*log 2/2))).mono'
  · unfold gaussianTiltWeight bridgeLinearScore
    simp_rw [← liftedCoordinateCLM_apply]
    exact ((by fun_prop : Measurable (fun x => exp (∑ i,t i*liftedCoordinateCLM i x))).mul
      (bridgeProfile_measurable v)).aestronglyMeasurable
  · filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold gaussianTiltWeight; positivity)]
    exact (gaussianTiltWeight_domination v hv t x).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [bridgeEnergy_nonneg v x])) (exp_nonneg _))

/-- Uniform Gaussian tilt normalizer upper bound with no moment assumption. -/
theorem gaussianTiltWeight_integral_le {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (hv : ∀ i,v i≠0) (t : Fin (m+1) → ℝ) :
    ∫ x,gaussianTiltWeight v t x≤exp (2*(∑ i,(v i:ℝ)*(t i)^2)+(m:ℝ)*log 2/2) := by
  have h2 : ∀ i,2*v i≠0 := fun i => mul_ne_zero (by norm_num) (hv i)
  have h := integral_mono (gaussianTiltWeight_integrable v hv t)
    ((bridgeProfile_integrable (fun i => 2*v i) h2).const_mul
      (exp (2*(∑ i,(v i:ℝ)*(t i)^2)+(m:ℝ)*log 2/2))) (fun x =>
      (gaussianTiltWeight_domination v hv t x).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [bridgeEnergy_nonneg v x])) (exp_nonneg _)))
  rw [integral_const_mul,bridgeProfile_integral _ h2,mul_one] at h
  exact h

/-- Weighted Gaussian tails decay exponentially, uniformly on coefficient sets
with bounded sum v_i t_i². -/
theorem gaussianTiltWeight_tail {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (hv : ∀ i,v i≠0) (t : Fin (m+1) → ℝ) (R : ℝ) :
    ∫ x in {x | R^2≤bridgeEnergy v x},gaussianTiltWeight v t x≤
      exp (2*(∑ i,(v i:ℝ)*(t i)^2)+(m:ℝ)*log 2/2-R^2/8) := by
  have h2 : ∀ i,2*v i≠0 := fun i => mul_ne_zero (by norm_num) (hv i)
  have hs : MeasurableSet {x | R^2≤bridgeEnergy v x} :=
    measurableSet_le measurable_const (bridgeEnergy_measurable v)
  calc
    _ ≤ ∫ x in {x | R^2≤bridgeEnergy v x},
        exp (2*(∑ i,(v i:ℝ)*(t i)^2)+(m:ℝ)*log 2/2-R^2/8)*
          exp (bridgeVarianceLog (fun i => ((2*v i:ℝ≥0):ℝ)) x) := by
      apply setIntegral_mono_on (gaussianTiltWeight_integrable v hv t).integrableOn
        (((bridgeProfile_integrable (fun i => 2*v i) h2).const_mul _).integrableOn) hs
      intro x hx
      exact (gaussianTiltWeight_domination v hv t x).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [show R^2≤bridgeEnergy v x from hx])) (exp_nonneg _))
    _ ≤ ∫ x,exp (2*(∑ i,(v i:ℝ)*(t i)^2)+(m:ℝ)*log 2/2-R^2/8)*
          exp (bridgeVarianceLog (fun i => ((2*v i:ℝ≥0):ℝ)) x) :=
      integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall (fun _ => by positivity))
        ((bridgeProfile_integrable (fun i => 2*v i) h2).const_mul _)
    _ = _ := by rw [integral_const_mul,bridgeProfile_integral _ h2,mul_one]

theorem bridgeLinearScore_neg {m : ℕ} (t : Fin (m+1) → ℝ) (x : Fin m → ℝ) :
    bridgeLinearScore t (-x)= -bridgeLinearScore t x := by
  unfold bridgeLinearScore
  simp_rw [← liftedCoordinateCLM_apply,map_neg,mul_neg,Finset.sum_neg_distrib]

theorem bridgeVarianceLog_neg {m : ℕ} (v : Fin (m+1) → ℝ≥0) (x : Fin m → ℝ) :
    bridgeVarianceLog (fun i => (v i:ℝ)) (-x)=bridgeVarianceLog (fun i => (v i:ℝ)) x := by
  unfold bridgeVarianceLog
  simp_rw [← liftedCoordinateCLM_apply,map_neg,neg_sq]

/-- Symmetry gives the sharp normalizer lower bound one. -/
theorem gaussianTiltWeight_integral_ge_one {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (hv : ∀ i,v i≠0) (t : Fin (m+1) → ℝ) : 1≤∫ x,gaussianTiltWeight v t x := by
  have hneg : Integrable (fun x => gaussianTiltWeight v t (-x)) :=
    ((Measure.measurePreserving_neg volume).integrable_comp
      (gaussianTiltWeight_integrable v hv t).aestronglyMeasurable).mpr (gaussianTiltWeight_integrable v hv t)
  have heq := preserving_integral_real (Measure.measurePreserving_neg volume)
    (gaussianTiltWeight v t) (gaussianTiltWeight_integrable v hv t).aestronglyMeasurable
  have h := integral_mono ((bridgeProfile_integrable v hv).const_mul 2)
    ((gaussianTiltWeight_integrable v hv t).add hneg) (fun x => by
      dsimp only [Pi.add_apply]
      unfold gaussianTiltWeight
      rw [bridgeLinearScore_neg,bridgeVarianceLog_neg]
      have hp := mul_le_mul_of_nonneg_right
        (show (2:ℝ)≤exp (bridgeLinearScore t x)+exp (-bridgeLinearScore t x) by
          linarith [add_one_le_exp (bridgeLinearScore t x),add_one_le_exp (-bridgeLinearScore t x)])
        (exp_nonneg (bridgeVarianceLog (fun i => (v i:ℝ)) x))
      nlinarith)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,bridgeProfile_integral v hv,integral_add (gaussianTiltWeight_integrable v hv t) hneg,heq] at h
  linarith

/-- The normalized tilted Gaussian density has the same exponential tail budget. -/
theorem gaussian_normalized_tilt_tail {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (hv : ∀ i,v i≠0) (t : Fin (m+1) → ℝ) (R C : ℝ)
    (ht : ∑ i,(v i:ℝ)*(t i)^2≤C) :
    ∫ x in {x | R^2≤bridgeEnergy v x},gaussianTiltWeight v t x/(∫ y,gaussianTiltWeight v t y)≤
      exp (2*C+(m:ℝ)*log 2/2-R^2/8) := by
  rw [integral_div]
  calc
    _ ≤ ∫ x in {x | R^2≤bridgeEnergy v x},gaussianTiltWeight v t x :=
      div_le_self (integral_nonneg (fun _ => by unfold gaussianTiltWeight; positivity))
        (gaussianTiltWeight_integral_ge_one v hv t)
    _ ≤ exp (2*(∑ i,(v i:ℝ)*(t i)^2)+(m:ℝ)*log 2/2-R^2/8) := gaussianTiltWeight_tail v hv t R
    _ ≤ _ := exp_le_exp.mpr (by linarith)

end
end OptimalQuadrature.LeCamBlock
