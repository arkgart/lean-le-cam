import OptimalQuadrature.LeCamBinomialFourier
import OptimalQuadrature.LeCamTiltVariance

/-! Sample-uniform exponential moments: cancellation of the conditioning penalty. -/
namespace OptimalQuadrature.LeCamBlock
open Real
open scoped BigOperators
noncomputable section

lemma gaussian_coefficient_scaled (V W c : ℝ) (hV : 0<V) (hW : 0≤W)
    (hc : 0<c) (hVW : c*W≤V) :
    (sqrt (π/(2*V/π^2))/(2*π))*sqrt W ≤ sqrt (π/(8*c)) := by
  have he : (sqrt (π/(2*V/π^2))/(2*π))*sqrt W = sqrt (π*W/(8*V)) := by
    rw [div_mul_eq_mul_div, ← sqrt_mul (by positivity)]
    conv_lhs => rhs; rw [← sqrt_sq (by positivity : 0≤2*π)]
    rw [← sqrt_div (by positivity)]
    congr 1
    field_simp
    ring
  rw [he]
  apply sqrt_le_sqrt
  apply (div_le_div_iff₀ (by positivity : 0<8*V) (by positivity : 0<8*c)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hVW pi_pos.le]

/-- A uniform budget depending only on tilt amplitude and squared energy. -/
def conservedMomentBudget (b E : ℝ) : ℝ :=
  exp (E+1/4)*sqrt (2*π)*sqrt (π/(8*exp (-3*b)))

theorem conservedMomentBudget_eq (b E : ℝ) :
    conservedMomentBudget b E = (π/2)*exp (E+1/4+3*b/2) := by
  unfold conservedMomentBudget
  rw [mul_assoc,← sqrt_mul (by positivity)]
  have he : (2*π)*(π/(8*exp (-3*b)))=(π/2)^2*exp (3*b) := by
    rw [show -3*b=-(3*b) by ring,exp_neg]
    field_simp
    ring
  rw [he,sqrt_mul (by positivity),sqrt_sq (by positivity : 0≤π/2),← exp_half]
  simp only [exp_add]
  ring

/-- The numerator anti-concentration cancels the denominator's sqrt(Npq).
All inputs refer to the actual conserved count law. -/
theorem conserved_exponential_moment_population_uniform {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)]
    (hK0 : 0<K) (hKN : K<∑ i,n i)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p)
    (t : ι → ℝ) (b E : ℝ) (ht : ∀ i,|t i|≤b)
    (henergy : ∑ i,(n i:ℝ)*(t i)^2≤E) :
    (∑ k : FeasibleCounts n K,(conservedCountLaw n K).mass k*exp (countScore n p t k.val)) ≤
      conservedMomentBudget b E := by
  classical
  let r := fun i => tiltedSuccess p q (t i)
  let W : ℝ := ((∑ i,n i:ℕ):ℝ)*p*q
  let V : ℝ := ∑ i,(n i:ℝ)*r i*(1-r i)
  have hN : 0<((∑ i,n i:ℕ):ℝ) := by exact_mod_cast (show 0<∑ i,n i by omega)
  have hW : 0<W := by dsimp [W]; positivity
  have hvar : exp (-3*b)*W≤V := by
    simpa only [W,V,r,mul_assoc] using tilted_total_variance_lower n p q b t hp hq hpq ht
  have hV : 0<V := (mul_pos (exp_pos _) hW).trans_le hvar
  have hr : ∀ i,0≤r i := fun i => (tiltedSuccess_pos p q (t i) hp hq).le
  have hr1 : ∀ i,r i≤1 := fun i => (tiltedSuccess_lt_one p q (t i) hp hq).le
  have hf := independentFiberMass_le_gaussian n K r hr hr1 hV
  have hscaled : independentFiberMass n K r (fun i => 1-r i)*sqrt W ≤ sqrt (π/(8*exp (-3*b))) := by
    exact (mul_le_mul_of_nonneg_right hf (sqrt_nonneg _)).trans
      (gaussian_coefficient_scaled V W (exp (-3*b)) hV hW.le (exp_pos _) hvar)
  have hf0 : 0 ≤ independentFiberMass n K r (fun i => 1-r i) := by
    unfold independentFiberMass
    apply Finset.sum_nonneg
    intro k _
    apply Finset.prod_nonneg
    intro i _
    have hri := hr i
    have hqi : 0≤1-r i := sub_nonneg.mpr (hr1 i)
    positivity
  have hnorm : (∏ i,bernoulliTiltNormalizer p q (t i)^(n i)) ≤ exp E := by
    calc
      _ ≤ ∏ i,(exp ((t i)^2))^(n i) := Finset.prod_le_prod
        (fun i _ => pow_nonneg (bernoulliTiltNormalizer_pos p q (t i) hp hq).le _)
        (fun i _ => pow_le_pow_left₀ (bernoulliTiltNormalizer_pos p q (t i) hp hq).le
          (bernoulliTiltNormalizer_le_exp_sq p q (t i) hp hq hpq) _)
      _ = exp (∑ i,(n i:ℝ)*(t i)^2) := by simp_rw [← exp_nat_mul,← exp_sum]
      _ ≤ _ := exp_le_exp.mpr henergy
  have hinv := conditioningMass_inv_le n K hK0 hKN p q hp hq hpq hK
  have hsqrt : sqrt (2*π*((∑ i,n i:ℕ):ℝ)*p*q)=sqrt (2*π)*sqrt W := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    dsimp [W]
    ring
  rw [hsqrt] at hinv
  have hfail : (fun i => tiltedFailure p q (t i))=(fun i => 1-r i) := by
    funext i
    dsimp [r]
    linarith [tiltedSuccess_add_failure p q (t i) hp hq]
  rw [conserved_tilted_conditioning n K p q hp hq hpq t,hfail]
  change (∏ i,bernoulliTiltNormalizer p q (t i)^(n i))*independentFiberMass n K r (fun i => 1-r i)/conditioningMass n K p q ≤ _
  calc
    _ ≤ exp E*independentFiberMass n K r (fun i => 1-r i)/conditioningMass n K p q :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm hf0) (conditioningMass_pos n K p q hp hq).le
    _ = (exp E*independentFiberMass n K r (fun i => 1-r i))*(1/conditioningMass n K p q) := by ring
    _ ≤ (exp E*independentFiberMass n K r (fun i => 1-r i))*(exp (1/4)*(sqrt (2*π)*sqrt W)) :=
      mul_le_mul_of_nonneg_left hinv (mul_nonneg (exp_pos _).le hf0)
    _ = (exp E*exp (1/4)*sqrt (2*π))*(independentFiberMass n K r (fun i => 1-r i)*sqrt W) := by ring
    _ ≤ (exp E*exp (1/4)*sqrt (2*π))*sqrt (π/(8*exp (-3*b))) :=
      mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = _ := by rw [← exp_add]; rfl

/-- Bounded normalized scores have a common exponential budget independent
of population size, number of blocks, and the coefficient profile. -/
theorem conserved_normalized_score_moment {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)]
    (hK0 : 0<K) (hKN : K<∑ i,n i)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p)
    (a : ι → ℝ) (A T u d : ℝ) (hA : 0≤A) (hT : 0≤T)
    (hd : 0<d) (hpqd : d≤p*q) (ha : ∀ i,|a i|≤A) (hu : |u|≤T) :
    (∑ k : FeasibleCounts n K,(conservedCountLaw n K).mass k *
      exp (countScore n p (fun i => u*a i/sqrt (((∑ j,n j:ℕ):ℝ)*p*q)) k.val)) ≤
      conservedMomentBudget (T*A/sqrt d) ((T*A)^2/d) := by
  let N : ℝ := ((∑ i,n i:ℕ):ℝ)
  let W : ℝ := N*p*q
  have hN : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤∑ i,n i by omega)
  have hNd : N*d≤W := by dsimp [W]; nlinarith [mul_le_mul_of_nonneg_left hpqd (by linarith : 0≤N)]
  have hWd : d≤W := by nlinarith
  have hW : 0<W := hd.trans_le hWd
  have hC : 0≤T*A := mul_nonneg hT hA
  have hnum (i : ι) : |u*a i|≤T*A := by
    rw [abs_mul]
    exact mul_le_mul hu (ha i) (abs_nonneg _) hT
  have hti (i : ι) : |u*a i/sqrt W|≤T*A/sqrt d := by
    rw [abs_div,abs_of_pos (sqrt_pos.mpr hW)]
    exact (div_le_div_of_nonneg_right (hnum i) (sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left hC (sqrt_pos.mpr hd) (sqrt_le_sqrt hWd))
  have hs (i : ι) : (u*a i/sqrt W)^2≤(T*A)^2/W := by
    rw [div_pow,sq_sqrt hW.le]
    apply div_le_div_of_nonneg_right _ hW.le
    nlinarith [sq_abs (u*a i),hnum i,abs_nonneg (u*a i)]
  have he : (∑ i,(n i:ℝ)*(u*a i/sqrt W)^2)≤(T*A)^2/d := by
    calc
      _ ≤ ∑ i,(n i:ℝ)*((T*A)^2/W) := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hs i) (Nat.cast_nonneg _))
      _ = N*(T*A)^2/W := by rw [← Finset.sum_mul]; simp only [N,Nat.cast_sum]; ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ hW hd).mpr
        nlinarith [mul_le_mul_of_nonneg_right hNd (sq_nonneg (T*A))]
  exact conserved_exponential_moment_population_uniform n K hK0 hKN p q hp hq hpq hK
    (fun i => u*a i/sqrt W) (T*A/sqrt d) ((T*A)^2/d) hti he

end
end OptimalQuadrature.LeCamBlock
