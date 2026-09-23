import OptimalQuadrature.LeCamCountLocalBound

/-! Exponential moments of the actual conserved count law, derived by comparison
with an explicitly normalized independent-binomial generating function. -/
namespace OptimalQuadrature.LeCamBlock
open Real
open scoped BigOperators
noncomputable section

def countScore {ι : Type*} [Fintype ι] (n : ι → ℕ) (p : ℝ) (t : ι → ℝ) (a : ι → ℕ) : ℝ :=
  ∑ i,t i*((a i:ℝ)-(n i:ℝ)*p)

def conditioningMass {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ) (p q : ℝ) : ℝ :=
  ((∑ i,n i).choose K:ℝ)*p^K*q^((∑ i,n i)-K)

theorem count_total_le {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ)
    [Nonempty (BlockSample n K)] : K≤∑ i,n i := by
  let x : BlockSample n K := Classical.choice inferInstance
  rw [← x.property]
  exact Finset.sum_le_sum (fun i _ => by simpa using (x.val i).card_le_univ)

theorem conditioningMass_pos {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ)
    [Nonempty (BlockSample n K)] (p q : ℝ) (hp : 0<p) (hq : 0<q) :
    0<conditioningMass n K p q := by
  have hc : (0:ℝ)<((∑ i,n i).choose K:ℝ) := by exact_mod_cast Nat.choose_pos (count_total_le n K)
  unfold conditioningMass
  positivity

theorem bernoulli_exp_bound (p q t : ℝ) (hp : 0≤p) (hq : 0≤q) (hpq : p+q=1)
    (ht : |t|≤1) : p*exp (q*t)+q*exp (-p*t)≤exp (t^2) := by
  have hp1 : p≤1 := by linarith
  have hq1 : q≤1 := by linarith
  have hqt : |q*t|≤1 := by rw [abs_mul,abs_of_nonneg hq]; nlinarith [abs_nonneg t]
  have hpt : |-p*t|≤1 := by rw [abs_mul,abs_neg,abs_of_nonneg hp]; nlinarith [abs_nonneg t]
  have heq := (abs_le.mp (abs_exp_sub_one_sub_id_le hqt)).2
  have hep := (abs_le.mp (abs_exp_sub_one_sub_id_le hpt)).2
  have h1 := mul_le_mul_of_nonneg_left heq hp
  have h2 := mul_le_mul_of_nonneg_left hep hq
  have he : p*exp (q*t)+q*exp (-p*t)≤1+t^2 := by
    have hpq0 : 0≤p*q := mul_nonneg hp hq
    have hpq1 : p*q≤1 := by nlinarith
    have hid : p*(q*t)^2+q*(-p*t)^2=p*q*t^2 := by nlinarith [congrArg (fun z => p*q*t^2*z) hpq]
    nlinarith [mul_le_mul_of_nonneg_right hpq1 (sq_nonneg t)]
  exact he.trans (by simpa [add_comm] using add_one_le_exp (t^2))

/-- Weighted Vandermonde upper bound, before estimating the Bernoulli factors. -/
theorem conserved_generating_bound {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ)
    [Nonempty (BlockSample n K)] (p q : ℝ) (hp : 0<p) (hq : 0<q)
    (hpq : p+q=1) (t : ι → ℝ) :
    (∑ k : FeasibleCounts n K,(conservedCountLaw n K).mass k*exp (countScore n p t k.val)) *
      conditioningMass n K p q ≤ ∏ i,(p*exp (q*t i)+q*exp (-p*t i))^(n i) := by
  classical
  let F := fun i (a : Fin (n i+1)) =>
    (p*exp (q*t i))^(a.val)*(q*exp (-p*t i))^(n i-a.val)*((n i).choose a.val:ℝ)
  let e : FeasibleCounts n K → (∀ i,Fin (n i+1)) :=
    fun k i => ⟨k.val i,Nat.lt_succ_of_le (feasibleCounts_le k i)⟩
  have he : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun h i)
  have hF : ∀ i a,0≤F i a := by intros; dsimp [F]; positivity
  have hsum : (∑ k : FeasibleCounts n K,∏ i,F i (e k i))≤∑ a : (∀ i,Fin (n i+1)),∏ i,F i (a i) := by
    rw [← Finset.sum_image (f := fun a : (∀ i,Fin (n i+1)) => ∏ i,F i (a i))
      (s := Finset.univ) (g := e) (fun a _ b _ h => he h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => Finset.prod_nonneg (fun i _ => hF i (a i)))
  have hprod : (∑ a : (∀ i,Fin (n i+1)),∏ i,F i (a i))=
      ∏ i,(p*exp (q*t i)+q*exp (-p*t i))^(n i) := by
    rw [← Fintype.prod_sum]
    apply Finset.prod_congr rfl
    intro i _
    dsimp [F]
    rw [Fin.sum_univ_eq_sum_range (fun a => (p*exp (q*t i))^a*(q*exp (-p*t i))^(n i-a)*((n i).choose a:ℝ)),← add_pow]
  rw [hprod] at hsum
  have hterm : ∀ k : FeasibleCounts n K,
      (conservedCountLaw n K).mass k*exp (countScore n p t k.val)*conditioningMass n K p q=
        ∏ i,F i (e k i) := by
    intro k
    have hc : ((∑ i,n i).choose K:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos (count_total_le n K)).ne'
    have hbs : ∑ i,(n i-k.val i)=(∑ i,n i)-K := by
      rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => feasibleCounts_le k i),feasibleCounts_total k]
    have hexp : ∀ i,
        (p*exp (q*t i))^(k.val i)*(q*exp (-p*t i))^(n i-k.val i)*((n i).choose (k.val i):ℝ)=
        ((n i).choose (k.val i):ℝ)*p^(k.val i)*q^(n i-k.val i)*
          exp (t i*((k.val i:ℝ)-(n i:ℝ)*p)) := by
      intro i
      rw [mul_pow,mul_pow,← exp_nat_mul,← exp_nat_mul]
      have hb : ((n i-k.val i:ℕ):ℝ)=(n i:ℝ)-(k.val i:ℝ) := Nat.cast_sub (feasibleCounts_le k i)
      rw [hb]
      have ht' : (k.val i:ℝ)*(q*t i)+((n i:ℝ)-(k.val i:ℝ))*(-p*t i)=
          t i*((k.val i:ℝ)-(n i:ℝ)*p) := by nlinarith [congrArg (fun z => (k.val i:ℝ)*t i*z) hpq]
      rw [show p^(k.val i)*exp ((k.val i:ℝ)*(q*t i))*(q^(n i-k.val i)*exp (((n i:ℝ)-(k.val i:ℝ))*(-p*t i)))*((n i).choose (k.val i):ℝ)=
        ((n i).choose (k.val i):ℝ)*p^(k.val i)*q^(n i-k.val i)*
          (exp ((k.val i:ℝ)*(q*t i))*exp (((n i:ℝ)-(k.val i:ℝ))*(-p*t i))) by ring,
        ← exp_add,ht']
    dsimp [F,e]
    simp_rw [hexp,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,feasibleCounts_total k,hbs,← exp_sum]
    rw [conservedCountLaw_mass_ratio]
    unfold countScore conditioningMass
    field_simp
    congr 2
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [Finset.sum_mul]
  simpa only [hterm] using hsum

/-- A derived exponential-moment bound. The conditioning penalty is explicit;
no conserved-law moment estimate is assumed. -/
theorem conserved_exponential_moment {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ)
    [Nonempty (BlockSample n K)] (p q : ℝ) (hp : 0<p) (hq : 0<q)
    (hpq : p+q=1) (t : ι → ℝ) (ht : ∀ i,|t i|≤1) :
    (∑ k : FeasibleCounts n K,(conservedCountLaw n K).mass k*exp (countScore n p t k.val))≤
      exp (∑ i,(n i:ℝ)*(t i)^2)/conditioningMass n K p q := by
  apply (le_div_iff₀ (conditioningMass_pos n K p q hp hq)).mpr
  apply (conserved_generating_bound n K p q hp hq hpq t).trans
  calc
    _ ≤ ∏ i,(exp ((t i)^2))^(n i) := Finset.prod_le_prod
      (fun i _ => by positivity) (fun i _ => pow_le_pow_left₀ (by positivity) (bernoulli_exp_bound p q (t i) hp.le hq.le hpq (ht i)) _)
    _ = _ := by simp_rw [← exp_nat_mul,← exp_sum]

end
end OptimalQuadrature.LeCamBlock
