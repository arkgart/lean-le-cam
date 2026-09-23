import OptimalQuadrature.LeCamConditioningPenalty

/-! Exact exponential tilting on the actual conservation fiber. -/
namespace OptimalQuadrature.LeCamBlock
open Real
open scoped BigOperators
noncomputable section

/-- Probability of the conservation fiber for independent binomial blocks. -/
def independentFiberMass {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ)
    (r s : ι → ℝ) : ℝ :=
  ∑ k : FeasibleCounts n K, ∏ i,
    ((n i).choose (k.val i):ℝ) * (r i)^(k.val i) * (s i)^(n i-k.val i)

def bernoulliTiltNormalizer (p q t : ℝ) : ℝ := p*exp (q*t)+q*exp (-p*t)
def tiltedSuccess (p q t : ℝ) : ℝ := p*exp (q*t)/bernoulliTiltNormalizer p q t
def tiltedFailure (p q t : ℝ) : ℝ := q*exp (-p*t)/bernoulliTiltNormalizer p q t

theorem bernoulliTiltNormalizer_pos (p q t : ℝ) (hp : 0<p) (hq : 0<q) :
    0<bernoulliTiltNormalizer p q t := by unfold bernoulliTiltNormalizer; positivity

theorem tiltedSuccess_add_failure (p q t : ℝ) (hp : 0<p) (hq : 0<q) :
    tiltedSuccess p q t+tiltedFailure p q t=1 := by
  unfold tiltedSuccess tiltedFailure
  rw [← add_div, ← bernoulliTiltNormalizer, div_self (bernoulliTiltNormalizer_pos p q t hp hq).ne']

theorem conserved_tilt_term {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ)
    [Nonempty (BlockSample n K)] (p q : ℝ) (hp : 0<p) (hq : 0<q)
    (hpq : p+q=1) (t : ι → ℝ) (k : FeasibleCounts n K) :
    (conservedCountLaw n K).mass k*exp (countScore n p t k.val)*conditioningMass n K p q=
      ∏ i, (p*exp (q*t i))^(k.val i)*(q*exp (-p*t i))^(n i-k.val i)*
        ((n i).choose (k.val i):ℝ) := by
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
  simp_rw [hexp,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,feasibleCounts_total k,hbs,← exp_sum]
  rw [conservedCountLaw_mass_ratio]
  unfold countScore conditioningMass
  field_simp
  congr 2
  apply Finset.sum_congr rfl
  intro i _; ring

/-- Exact identity retaining the tilted conditioning probability. -/
theorem conserved_tilted_conditioning {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ)
    [Nonempty (BlockSample n K)] (p q : ℝ) (hp : 0<p) (hq : 0<q)
    (hpq : p+q=1) (t : ι → ℝ) :
    (∑ k : FeasibleCounts n K,(conservedCountLaw n K).mass k*exp (countScore n p t k.val)) =
      (∏ i,bernoulliTiltNormalizer p q (t i)^(n i)) *
        independentFiberMass n K (fun i => tiltedSuccess p q (t i))
          (fun i => tiltedFailure p q (t i)) / conditioningMass n K p q := by
  classical
  apply (eq_div_iff (conditioningMass_pos n K p q hp hq).ne').mpr
  rw [Finset.sum_mul, independentFiberMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [conserved_tilt_term n K p q hp hq hpq t k, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hz := (bernoulliTiltNormalizer_pos p q (t i) hp hq).ne'
  have hn : n i = k.val i+(n i-k.val i) := (Nat.add_sub_of_le (feasibleCounts_le k i)).symm
  unfold tiltedSuccess tiltedFailure
  rw [div_pow,div_pow]
  conv_rhs => lhs; rw [hn,pow_add]
  field_simp

end
end OptimalQuadrature.LeCamBlock
