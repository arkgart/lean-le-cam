import OptimalQuadrature.LeCamBridgeWhitening

/-! Exact weighted score energy and dimension-free Gaussian score discretization. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section

/-- Normalized bridge means, in coordinates whose variance is one. -/
def normalizedBridgeMean {m : ℕ} (v : Fin (m+1) → ℝ≥0) (a : Fin (m+1) → ℝ) :=
  whitenedBridgeMean v (fun i => a i/sqrt (varianceTotal (fun j => (v j:ℝ))))

theorem weightedScoreMean_div {ι : Type*} [Fintype ι] (v a : ι → ℝ) (r : ℝ) :
    weightedScoreMean v (fun i => a i/r)=weightedScoreMean v a/r := by
  unfold weightedScoreMean
  simp only [← mul_div_assoc,← Finset.sum_div]
  ring

theorem weightedScoreMean_sub {ι : Type*} [Fintype ι] (v a b : ι → ℝ) :
    weightedScoreMean v (fun i => a i-b i)=weightedScoreMean v a-weightedScoreMean v b := by
  simp [weightedScoreMean,mul_sub,Finset.sum_sub_distrib,sub_div]

theorem normalizedBridgeMean_eq {m : ℕ} (v : Fin (m+1) → ℝ≥0) (a : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    normalizedBridgeMean v a i=
      sqrt (v i)/sqrt (varianceTotal (fun j => (v j:ℝ)))*(a i-weightedScoreMean (fun j => (v j:ℝ)) a) := by
  unfold normalizedBridgeMean whitenedBridgeMean
  rw [weightedScoreMean_div]
  ring

theorem normalizedBridgeMean_sub {m : ℕ} (v : Fin (m+1) → ℝ≥0) (a b : Fin (m+1) → ℝ) :
    normalizedBridgeMean v (fun i => a i-b i)=normalizedBridgeMean v a-normalizedBridgeMean v b := by
  ext i
  simp only [normalizedBridgeMean_eq,weightedScoreMean_sub,Pi.sub_apply]
  ring

/-- Weighted centering removes precisely the energy of the conserved mode. -/
theorem weighted_centered_energy {ι : Type*} [Fintype ι] (v a : ι → ℝ) (hV : varianceTotal v≠0) :
    (∑ i,v i*(a i-weightedScoreMean v a)^2)=
      (∑ i,v i*(a i)^2)-(∑ i,v i*a i)^2/varianceTotal v := by
  have he (i : ι) : v i*(a i-weightedScoreMean v a)^2=
      v i*(a i)^2-2*weightedScoreMean v a*(v i*a i)+(weightedScoreMean v a)^2*v i := by ring
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  change (∑ i,v i*a i^2)-2*weightedScoreMean v a*(∑ i,v i*a i)+
    (weightedScoreMean v a)^2*varianceTotal v=_
  unfold weightedScoreMean
  field_simp
  ring

/-- Exact centered energy, including its division by total variance. -/
theorem normalizedBridgeMean_energy {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (a : Fin (m+1) → ℝ) :
    (∑ i,(normalizedBridgeMean v a i)^2)=
      (∑ i,(v i:ℝ)*(a i-weightedScoreMean (fun j => (v j:ℝ)) a)^2)/
        varianceTotal (fun j => (v j:ℝ)) := by
  simp_rw [normalizedBridgeMean_eq,mul_pow,div_pow,sq_sqrt (v _).coe_nonneg,
    sq_sqrt (varianceTotal_pos v hv).le]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intros
  ring

/-- A sup-norm coefficient error yields the same Gaussian energy radius,
independently of the number and sizes of blocks. -/
theorem normalizedBridgeMean_square_error {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (a b : Fin (m+1) → ℝ) (η : ℝ) (hη : 0≤η) (hab : ∀ i,|a i-b i|≤η) :
    (∑ i,(normalizedBridgeMean v a i-normalizedBridgeMean v b i)^2)≤η^2 := by
  have hV := varianceTotal_pos v hv
  have he := normalizedBridgeMean_energy v hv (fun i => a i-b i)
  rw [normalizedBridgeMean_sub] at he
  simp only [Pi.sub_apply] at he
  rw [he,weighted_centered_energy _ _ hV.ne']
  have hsum : (∑ i,(v i:ℝ)*(a i-b i)^2)≤varianceTotal (fun j => (v j:ℝ))*η^2 := by
    calc
      _ ≤ ∑ i,(v i:ℝ)*η^2 := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (by nlinarith [hab i,sq_abs (a i-b i),abs_nonneg (a i-b i)]) (v i).coe_nonneg)
      _ = _ := by rw [← Finset.sum_mul]; rfl
  apply (div_le_iff₀ hV).mpr
  have hnonneg : 0≤(∑ i,(v i:ℝ)*(a i-b i))^2/varianceTotal (fun j => (v j:ℝ)) :=
    div_nonneg (sq_nonneg _) hV.le
  nlinarith

/-- Actual independent Gaussian laws: discretization costs at most η/2. -/
theorem normalizedBridgeMean_eventError {m : ℕ} (v : Fin (m+1) → ℝ≥0) (hv : ∀ i,v i≠0)
    (a b : Fin (m+1) → ℝ) (η : ℝ) (hη : 0<η) (hab : ∀ i,|a i-b i|≤η) :
    LeCamLikelihood.EventError (Measure.pi (fun i => gaussianReal (normalizedBridgeMean v a i) 1))
      (Measure.pi (fun i => gaussianReal (normalizedBridgeMean v b i) 1)) (η/2) :=
  LeCamLikelihood.gaussianProduct_eventError_fin _ _ η hη
    (normalizedBridgeMean_square_error v hv a b η hη.le hab)

/-- The total bridge variance agrees with the normalization of the actual counts. -/
theorem blockVariances_total {m : ℕ} (n : Fin (m+1) → ℕ) (p q : ℝ)
    (hp : 0≤p) (hq : 0≤q) :
    varianceTotal (fun i => (blockVariances n p q i:ℝ))=((∑ i,n i:ℕ):ℝ)*p*q := by
  have he := blockVariances_coe n p q hp hq
  change varianceTotal (fun i => (blockVariances n p q i:ℝ))=_
  rw [he]
  simp only [varianceTotal,← Finset.sum_mul,Nat.cast_sum]

/-- Identify the energy coordinates with those produced by count whitening. -/
theorem normalizedBridgeMean_block {m : ℕ} (n : Fin (m+1) → ℕ) (p q : ℝ)
    (hp : 0≤p) (hq : 0≤q) (a : Fin (m+1) → ℝ) :
    normalizedBridgeMean (blockVariances n p q) a=
      whitenedBridgeMean (blockVariances n p q)
        (fun i => a i/sqrt (((∑ j,n j:ℕ):ℝ)*p*q)) := by
  unfold normalizedBridgeMean
  rw [blockVariances_total n p q hp hq]

end
end OptimalQuadrature.LeCamBlock
