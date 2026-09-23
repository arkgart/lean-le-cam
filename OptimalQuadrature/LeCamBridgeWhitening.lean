import OptimalQuadrature.LeCamGaussianExponentialTilts
import OptimalQuadrature.LeCamFiniteGaussianShift
import OptimalQuadrature.LeCamEventProduct

/-! Exact Gaussian whitening by restoring one independent conserved-total mode.
The added mode carries no parameter information. No matrix square root or
choice of basis of a moving conservation hyperplane is needed. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal ENNReal
noncomputable section

/-- Separate the last coordinate, placing the free coordinates first. -/
def gaussianSplit {m : ℕ} : (Fin (m+1) → ℝ) ≃ᵐ ((Fin m → ℝ) × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)).trans
    MeasurableEquiv.prodComm

@[simp] theorem gaussianSplit_apply {m : ℕ} (z : Fin (m+1) → ℝ) :
    gaussianSplit z=(fun i => z i.castSucc,z (Fin.last m)) := by
  simp [gaussianSplit, MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.prodComm]
  exact Fin.init_def

theorem gaussianSplit_map {m : ℕ} (v : Fin (m+1) → ℝ≥0) :
    (Measure.pi (fun i => gaussianReal 0 (v i))).map gaussianSplit=splitGaussian v := by
  rw [gaussianSplit,MeasurableEquiv.coe_trans,← Measure.map_map (by fun_prop) (by fun_prop),
    (measurePreserving_piFinSuccAbove (fun i => gaussianReal 0 (v i)) (Fin.last m)).map_eq]
  simp only [Fin.succAbove_last]
  change ((gaussianReal 0 (v (Fin.last m))).prod
    (Measure.pi (fun i : Fin m => gaussianReal 0 (v i.castSucc)))).map Prod.swap=splitGaussian v
  exact Measure.prod_swap

/-- Diagonal variance scaling, with its explicit inverse. -/
def gaussianScale {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) (hv : ∀ i,v i≠0) :
    (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toFun z i := sqrt (v i)*z i
  invFun z i := z i/sqrt (v i)
  left_inv z := by ext i; dsimp; field_simp [sqrt_ne_zero'.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i)))]
  right_inv z := by ext i; dsimp; field_simp [sqrt_ne_zero'.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i)))]
  measurable_toFun := by change Measurable (fun z i => sqrt (v i)*(z : ι → ℝ) i); fun_prop
  measurable_invFun := by change Measurable (fun z i => (z : ι → ℝ) i/sqrt (v i)); fun_prop

theorem gaussianScale_map {ι : Type*} [Fintype ι] (v : ι → ℝ≥0) (hv : ∀ i,v i≠0) :
    (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (gaussianScale v hv)=
      Measure.pi (fun i => gaussianReal 0 (v i)) := by
  change (Measure.pi (fun _ : ι => gaussianReal 0 1)).map (fun z i => sqrt (v i)*z i)=_
  rw [Measure.pi_map_pi (fun i => (by fun_prop : Measurable (fun z : ℝ => sqrt (v i)*z)).aemeasurable)]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  simp only [mul_zero,mul_one]
  congr 1
  exact NNReal.eq (sq_sqrt (v i).coe_nonneg)

/-- Whiten a bridge and an independent N(0,total variance) variable. -/
def bridgeWhitening {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    ((Fin m → ℝ) × ℝ) ≃ᵐ (Fin (m+1) → ℝ) :=
  ((bridgeCoordinates (fun i => (v i.castSucc:ℝ)/varianceTotal (fun j => (v j:ℝ)))).symm.trans
    gaussianSplit.symm).trans (gaussianScale v hv).symm

/-- The inverse map turns independent standard coordinates into bridge and total. -/
theorem bridgeWhitening_inverse_map {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    (Measure.pi (fun _ : Fin (m+1) => gaussianReal 0 1)).map (bridgeWhitening v hv).symm=
      (bridgeGaussianMeasure v).prod (gaussianReal 0 (∑ i,v i)) := by
  change (Measure.pi (fun _ : Fin (m+1) => gaussianReal 0 1)).map
    ((bridgeCoordinates _) ∘ gaussianSplit ∘ gaussianScale v hv)=_
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),gaussianScale_map,gaussianSplit_map,
    bridgeGaussian_factorization v hv,← bridgeGaussianMeasure_withDensity v hv]

/-- Exact whitening, including the probability distribution, not just covariance. -/
theorem bridgeWhitening_map {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0) :
    ((bridgeGaussianMeasure v).prod (gaussianReal 0 (∑ i,v i))).map (bridgeWhitening v hv)=
      Measure.pi (fun _ : Fin (m+1) => gaussianReal 0 1) := by
  rw [← bridgeWhitening_inverse_map v hv,MeasurableEquiv.map_map_symm]

/-- Parameter-independent reconstruction from whitened coordinates. -/
def bridgeUnwhiten {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (z : Fin (m+1) → ℝ) : Fin m → ℝ := ((bridgeWhitening v hv).symm z).1

theorem bridgeUnwhiten_whitening {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (x : Fin m → ℝ) (a : ℝ) : bridgeUnwhiten v hv (bridgeWhitening v hv (x,a))=x := by
  simp [bridgeUnwhiten]

/-- Only the weighted centered coefficient can affect a conserved score. -/
def weightedScoreMean {ι : Type*} [Fintype ι] (v t : ι → ℝ) : ℝ :=
  (∑ i,v i*t i)/varianceTotal v

def whitenedBridgeMean {m : ℕ} (v : Fin (m+1) → ℝ≥0) (t : Fin (m+1) → ℝ) : Fin (m+1) → ℝ :=
  fun i => sqrt (v i)*(t i-weightedScoreMean (fun j => (v j:ℝ)) t)

theorem conservationProjection_score {ι : Type*} [Fintype ι] (v t z : ι → ℝ) :
    (∑ i,t i*conservationProjection v z i)=∑ i,(t i-weightedScoreMean v t)*z i := by
  simp only [conservationProjection,weightedScoreMean,mul_sub,sub_mul,Finset.sum_sub_distrib]
  have he : (∑ i,t i*(v i/varianceTotal v*(∑ j,z j)))=
      ((∑ i,v i*t i)/varianceTotal v)*(∑ j,z j) := by
    rw [Finset.sum_div,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [he,← Finset.mul_sum]

theorem bridgeUnwhiten_eq {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (z : Fin (m+1) → ℝ) :
    bridgeUnwhiten v hv z=fun i =>
      conservationProjection (fun j => (v j:ℝ)) (fun j => sqrt (v j)*z j) i.castSucc := by
  change (bridgeCoordinates _ (gaussianSplit (gaussianScale v hv z))).1=_
  rw [gaussianSplit_apply]
  ext i
  simp only [bridgeCoordinates,centerShear,totalShear,MeasurableEquiv.trans_apply,
    MeasurableEquiv.coe_mk,Equiv.coe_fn_mk,gaussianScale,conservationProjection]
  rw [Fin.sum_univ_castSucc]
  ring

/-- The likelihood also whitens: its mean is the weighted centered coefficient. -/
theorem bridgeUnwhiten_score {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (t z : Fin (m+1) → ℝ) :
    bridgeLinearScore t (bridgeUnwhiten v hv z)=∑ i,whitenedBridgeMean v t i*z i := by
  rw [bridgeUnwhiten_eq,bridgeLinearScore,zeroSumLift_eq _
    (conservationProjection_sum _ _ (varianceTotal_pos v hv).ne'),conservationProjection_score]
  apply Finset.sum_congr rfl
  intro i _
  unfold whitenedBridgeMean
  ring

/-- The discarded total direction has exactly zero signal. -/
theorem whitenedBridgeMean_conserved {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (t : Fin (m+1) → ℝ) : ∑ i,sqrt (v i)*whitenedBridgeMean v t i=0 := by
  have he (i : Fin (m+1)) : sqrt (v i)*whitenedBridgeMean v t i=
      (v i:ℝ)*(t i-weightedScoreMean (fun j => (v j:ℝ)) t) := by
    unfold whitenedBridgeMean
    rw [← mul_assoc,← pow_two,sq_sqrt (v i).coe_nonneg]
  simp_rw [he,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  have hV : (∑ i,(v i:ℝ))≠0 := (varianceTotal_pos v hv).ne'
  unfold weightedScoreMean varianceTotal
  field_simp
  ring

/-- The squared Gaussian mean is exactly the conserved score energy. -/
theorem whitenedBridgeMean_energy {m : ℕ} (v : Fin (m+1) → ℝ≥0)
    (t : Fin (m+1) → ℝ) :
    (∑ i,(whitenedBridgeMean v t i)^2)=
      ∑ i,(v i:ℝ)*(t i-weightedScoreMean (fun j => (v j:ℝ)) t)^2 := by
  simp only [whitenedBridgeMean,mul_pow,sq_sqrt (v _).coe_nonneg]

/-- Product noise commutes with tilting by a score on the first factor. -/
theorem likelihoodMeasure_prod_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : X → ℝ) (hS : Measurable S) :
    LeCamLikelihood.likelihoodMeasure (μ.prod ν) (S ∘ Prod.fst)=
      (LeCamLikelihood.likelihoodMeasure μ S).prod ν := by
  have hn := LeCamLikelihood.normalizer_statistic (μ.prod ν) Prod.fst measurable_fst S hS
  simp only [Measure.map_fst_prod,measure_univ,one_smul] at hn
  unfold LeCamLikelihood.likelihoodMeasure LeCamLikelihood.likelihood
  rw [prod_withDensity_left (by fun_prop)]
  simp only [Function.comp_apply,hn]

/-- Whitening gives independent unit-variance Gaussians with the correct mean
for every tilt, with a single transformation independent of the tilt. -/
theorem bridgeWhitening_tilt {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (t : Fin (m+1) → ℝ) :
    ((LeCamLikelihood.likelihoodMeasure (bridgeGaussianMeasure v) (bridgeLinearScore t)).prod
      (gaussianReal 0 (∑ i,v i))).map (bridgeWhitening v hv)=
      Measure.pi (fun i => gaussianReal (whitenedBridgeMean v t i) 1) := by
  let S := (LeCamLikelihood.coordinateGaussianEnergyModel (Fin (m+1))).score
    (WithLp.toLp 2 (whitenedBridgeMean v t))
  have he : S ∘ bridgeWhitening v hv=bridgeLinearScore t ∘ Prod.fst := by
    funext z
    dsimp only [Function.comp_apply,S]
    rw [LeCamLikelihood.coordinateGaussian_score,← bridgeUnwhiten_score v hv t,
      bridgeUnwhiten_whitening]
  have h := LeCamLikelihood.likelihoodMeasure_statistic
    ((bridgeGaussianMeasure v).prod (gaussianReal 0 (∑ i,v i)))
    (bridgeWhitening v hv) (bridgeWhitening v hv).measurable S (by
      change Measurable (fun x => inner ℝ (WithLp.toLp 2 (whitenedBridgeMean v t)) (WithLp.toLp 2 x))
      fun_prop)
  rw [he,likelihoodMeasure_prod_left _ _ _ (by
    unfold bridgeLinearScore; simp_rw [← liftedCoordinateCLM_apply]; fun_prop),
    bridgeWhitening_map v hv] at h
  exact h.trans (LeCamLikelihood.coordinateGaussian_tilt _)

/-- The deterministic reverse map recovers the tilted bridge exactly. -/
theorem bridgeUnwhiten_tilt {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (t : Fin (m+1) → ℝ) :
    (Measure.pi (fun i => gaussianReal (whitenedBridgeMean v t i) 1)).map (bridgeUnwhiten v hv)=
      LeCamLikelihood.likelihoodMeasure (bridgeGaussianMeasure v) (bridgeLinearScore t) := by
  rw [← bridgeWhitening_tilt v hv t,Measure.map_map (by unfold bridgeUnwhiten; fun_prop)
    (bridgeWhitening v hv).measurable]
  have he : bridgeUnwhiten v hv ∘ bridgeWhitening v hv=Prod.fst := by
    funext z
    exact bridgeUnwhiten_whitening v hv z.1 z.2
  rw [he,Measure.map_fst_prod]
  simp

end
end OptimalQuadrature.LeCamBlock
