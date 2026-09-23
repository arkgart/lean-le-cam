import OptimalQuadrature.LeCamConservedExponentialMoments

/-! Uniform finite exponential tilt and weighted-tail bounds. All moment budgets
are derived from the conserved law; the conditioning factor remains explicit. -/
namespace OptimalQuadrature.LeCamBlock
open Real
open scoped BigOperators
noncomputable section

/-- Uniform over every coefficient vector in a specified box. -/
theorem conserved_exponential_moment_uniform {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)]
    (p q B : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1) (hB : 0≤B) (hB1 : B≤1)
    (t : ι → ℝ) (ht : ∀ i,|t i|≤B) :
    (∑ k : FeasibleCounts n K,(conservedCountLaw n K).mass k*exp (countScore n p t k.val))≤
      exp (((∑ i,n i:ℕ):ℝ)*B^2)/conditioningMass n K p q := by
  apply (conserved_exponential_moment n K p q hp hq hpq t (fun i => (ht i).trans hB1)).trans
  apply div_le_div_of_nonneg_right _ (conditioningMass_pos n K p q hp hq).le
  apply exp_le_exp.mpr
  rw [Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  nlinarith [sq_abs (t i),ht i,abs_nonneg (t i)]

/-- The Chernoff comparison retains the original exponential tilt. -/
theorem conserved_weighted_coordinate_tail {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)]
    (p q B ell T : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hB : 0≤B) (hell : 0≤ell) (hsmall : B+ell≤1)
    (t : ι → ℝ) (ht : ∀ i,|t i|≤B) (j : ι) :
    (∑ k : FeasibleCounts n K,if T≤|(k.val j:ℝ)-(n j:ℝ)*p| then
      (conservedCountLaw n K).mass k*exp (countScore n p t k.val) else 0)≤
      2*exp (((∑ i,n i:ℕ):ℝ)*(B+ell)^2-ell*T)/conditioningMass n K p q := by
  classical
  let tp := fun i => t i+if i=j then ell else 0
  let tm := fun i => t i-if i=j then ell else 0
  have htp : ∀ i,|tp i|≤B+ell := by
    intro i
    dsimp [tp]
    by_cases hi : i=j
    · rw [if_pos hi]
      exact (abs_add_le (t i) ell).trans (by rw [abs_of_nonneg hell]; linarith [ht i])
    · simp only [if_neg hi,add_zero]; linarith [ht i]
  have htm : ∀ i,|tm i|≤B+ell := by
    intro i
    dsimp [tm]
    by_cases hi : i=j
    · rw [if_pos hi]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hell]; linarith [ht i])
    · simp only [if_neg hi,sub_zero]; linarith [ht i]
  have hpS := conserved_exponential_moment_uniform n K p q (B+ell) hp hq hpq (by positivity) hsmall tp htp
  have hmS := conserved_exponential_moment_uniform n K p q (B+ell) hp hq hpq (by positivity) hsmall tm htm
  have hsp : ∀ a,countScore n p tp a=countScore n p t a+ell*((a j:ℝ)-(n j:ℝ)*p) := by
    intro a
    simp [countScore,tp,add_mul,Finset.sum_add_distrib,ite_mul]
  have hsm : ∀ a,countScore n p tm a=countScore n p t a-ell*((a j:ℝ)-(n j:ℝ)*p) := by
    intro a
    simp [countScore,tm,sub_mul,Finset.sum_sub_distrib,ite_mul]
  have hb : ∀ k : FeasibleCounts n K,
      (if T≤|(k.val j:ℝ)-(n j:ℝ)*p| then (conservedCountLaw n K).mass k*exp (countScore n p t k.val) else 0)≤
      exp (-ell*T)*((conservedCountLaw n K).mass k*exp (countScore n p tp k.val)+
        (conservedCountLaw n K).mass k*exp (countScore n p tm k.val)) := by
    intro k
    have hk0 := (conservedCountLaw n K).nonneg k
    split_ifs with hk
    · have hex : exp (countScore n p t k.val)≤
          exp (-ell*T)*(exp (countScore n p tp k.val)+exp (countScore n p tm k.val)) := by
        rcases le_total 0 ((k.val j:ℝ)-(n j:ℝ)*p) with hd | hd
        · rw [abs_of_nonneg hd] at hk
          have hh : exp (countScore n p t k.val)≤exp (-ell*T)*exp (countScore n p tp k.val) := by
            rw [← exp_add,hsp]
            apply exp_le_exp.mpr
            nlinarith
          nlinarith [exp_pos (-ell*T),exp_pos (countScore n p tm k.val)]
        · rw [abs_of_nonpos hd] at hk
          have hh : exp (countScore n p t k.val)≤exp (-ell*T)*exp (countScore n p tm k.val) := by
            rw [← exp_add,hsm]
            apply exp_le_exp.mpr
            nlinarith
          nlinarith [exp_pos (-ell*T),exp_pos (countScore n p tp k.val)]
      have hh := mul_le_mul_of_nonneg_left hex ((conservedCountLaw n K).nonneg k)
      nlinarith
    · positivity
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hb k)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hsum
  apply hsum.trans
  calc
    _ ≤ exp (-ell*T)*(exp (((∑ i,n i:ℕ):ℝ)*(B+ell)^2)/conditioningMass n K p q+
        exp (((∑ i,n i:ℕ):ℝ)*(B+ell)^2)/conditioningMass n K p q) :=
      mul_le_mul_of_nonneg_left (add_le_add hpS hmS) (exp_nonneg _)
    _ = _ := by rw [exp_sub,show -ell*T= -(ell*T) by ring,exp_neg]; ring

/-- Simultaneous tail control for every block coordinate under the same tilt. -/
theorem conserved_weighted_box_tail {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)]
    (p q B ell T : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hB : 0≤B) (hell : 0≤ell) (hsmall : B+ell≤1)
    (t : ι → ℝ) (ht : ∀ i,|t i|≤B) :
    (∑ k : FeasibleCounts n K,if ∃ j,T≤|(k.val j:ℝ)-(n j:ℝ)*p| then
      (conservedCountLaw n K).mass k*exp (countScore n p t k.val) else 0)≤
      (Fintype.card ι:ℝ)*2*exp (((∑ i,n i:ℕ):ℝ)*(B+ell)^2-ell*T)/conditioningMass n K p q := by
  classical
  have hpoint : ∀ k : FeasibleCounts n K,
      (if ∃ j,T≤|(k.val j:ℝ)-(n j:ℝ)*p| then (conservedCountLaw n K).mass k*exp (countScore n p t k.val) else 0)≤
      ∑ j,if T≤|(k.val j:ℝ)-(n j:ℝ)*p| then (conservedCountLaw n K).mass k*exp (countScore n p t k.val) else 0 := by
    intro k
    have hp0 : 0≤(conservedCountLaw n K).mass k*exp (countScore n p t k.val) :=
      mul_nonneg ((conservedCountLaw n K).nonneg k) (exp_nonneg _)
    split_ifs with hk
    · obtain ⟨j,hj⟩ := hk
      have h := Finset.single_le_sum (f := fun j => if T≤|(k.val j:ℝ)-(n j:ℝ)*p| then
        (conservedCountLaw n K).mass k*exp (countScore n p t k.val) else 0)
        (fun i _ => by dsimp only; split_ifs; exact hp0; exact le_rfl) (Finset.mem_univ j)
      simpa only [if_pos hj] using h
    · exact Finset.sum_nonneg (fun i _ => by split_ifs; exact hp0; exact le_rfl)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hpoint k)
  rw [Finset.sum_comm] at h
  apply h.trans
  calc
    _ ≤ ∑ _j : ι,2*exp (((∑ i,n i:ℕ):ℝ)*(B+ell)^2-ell*T)/conditioningMass n K p q :=
      Finset.sum_le_sum (fun j _ => conserved_weighted_coordinate_tail n K p q B ell T hp hq hpq hB hell hsmall t ht j)
    _ = _ := by simp; ring

end
end OptimalQuadrature.LeCamBlock
