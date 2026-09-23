import OptimalQuadrature.LeCamTiltedConditioning

/-! Quantitative stability of Bernoulli variance under bounded exponential tilts. -/
namespace OptimalQuadrature.LeCamBlock
open Real
open scoped BigOperators
noncomputable section

theorem tiltedSuccess_pos (p q t : ℝ) (hp : 0<p) (hq : 0<q) :
    0<tiltedSuccess p q t := by
  unfold tiltedSuccess
  exact div_pos (mul_pos hp (exp_pos _)) (bernoulliTiltNormalizer_pos p q t hp hq)

theorem tiltedFailure_pos (p q t : ℝ) (hp : 0<p) (hq : 0<q) :
    0<tiltedFailure p q t := by
  unfold tiltedFailure
  exact div_pos (mul_pos hq (exp_pos _)) (bernoulliTiltNormalizer_pos p q t hp hq)

theorem tiltedSuccess_lt_one (p q t : ℝ) (hp : 0<p) (hq : 0<q) :
    tiltedSuccess p q t<1 := by
  linarith [tiltedSuccess_add_failure p q t hp hq,tiltedFailure_pos p q t hp hq]


/-- A global quadratic exponential bound; no small-tilt restriction. -/
theorem bernoulliTiltNormalizer_le_exp_sq (p q t : ℝ) (hp : 0<p) (hq : 0<q)
    (hpq : p+q=1) : bernoulliTiltNormalizer p q t≤exp (t^2) := by
  by_cases ht : |t|≤1
  · exact bernoulli_exp_bound p q t hp.le hq.le hpq ht
  have hlarge : 1≤|t| := (lt_of_not_ge ht).le
  have hp1 : p≤1 := by linarith
  have hq1 : q≤1 := by linarith
  have hqt : q*t≤|t| := by nlinarith [le_abs_self t,abs_nonneg t,mul_le_mul_of_nonneg_left (le_abs_self t) hq.le]
  have hpt : -p*t≤|t| := by nlinarith [neg_le_abs t,abs_nonneg t,mul_le_mul_of_nonneg_left (neg_le_abs t) hp.le]
  have hz : bernoulliTiltNormalizer p q t≤exp |t| := by
    unfold bernoulliTiltNormalizer
    calc
      _ ≤ p*exp |t|+q*exp |t| := add_le_add
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hqt) hp.le)
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hpt) hq.le)
      _ = _ := by rw [← add_mul,hpq,one_mul]
  exact hz.trans (exp_le_exp.mpr (by nlinarith [sq_abs t]))

/-- An elementary variance bound. The constant 3 avoids any logarithmic
branch or derivative assumptions; it suffices for sample-uniform moments. -/
theorem tilted_variance_lower (p q t b : ℝ) (hp : 0<p) (hq : 0<q)
    (hpq : p+q=1) (ht : |t|≤b) :
    exp (-3*b)*p*q ≤ tiltedSuccess p q t*tiltedFailure p q t := by
  have hb : 0≤b := (abs_nonneg t).trans ht
  have hp1 : p≤1 := by linarith
  have hq1 : q≤1 := by linarith
  have ht1 : q*t≤b := by
    have h := mul_le_mul_of_nonneg_left (le_abs_self t) hq.le
    nlinarith [abs_nonneg t]
  have ht2 : -p*t≤b := by
    have h := mul_le_mul_of_nonneg_left (neg_le_abs t) hp.le
    nlinarith [abs_nonneg t]
  have hz : bernoulliTiltNormalizer p q t≤exp b := by
    unfold bernoulliTiltNormalizer
    calc
      _ ≤ p*exp b+q*exp b := add_le_add
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht1) hp.le)
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht2) hq.le)
      _ = _ := by rw [← add_mul,hpq,one_mul]
  have hlow : -b≤q*t+(-p*t) := by
    have hc : |q-p|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hmul : |(q-p)*t|≤b := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hc (abs_nonneg t)).trans (by simpa using ht)
    have h := (abs_le.mp hmul).1
    nlinarith
  have hprod : p*q*exp (-b) ≤ (p*exp (q*t))*(q*exp (-p*t)) := by
    calc
      _ ≤ p*q*exp (q*t+(-p*t)) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hlow) (by positivity)
      _ = _ := by rw [exp_add]; ring
  have hsq : (bernoulliTiltNormalizer p q t)^2≤(exp b)^2 :=
    pow_le_pow_left₀ (bernoulliTiltNormalizer_pos p q t hp hq).le hz 2
  have he : exp (-3*b)*p*q*(exp b)^2=p*q*exp (-b) := by
    rw [pow_two,show exp (-3*b)*p*q*(exp b*exp b)=p*q*(exp (-3*b)*exp b*exp b) by ring,
      ← exp_add,← exp_add]
    congr 2
    ring
  unfold tiltedSuccess tiltedFailure
  rw [div_mul_div_comm]
  apply (le_div_iff₀ (mul_pos (bernoulliTiltNormalizer_pos p q t hp hq) (bernoulliTiltNormalizer_pos p q t hp hq))).mpr
  calc
    _ = exp (-3*b)*p*q*(bernoulliTiltNormalizer p q t)^2 := by ring
    _ ≤ exp (-3*b)*p*q*(exp b)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = p*q*exp (-b) := he
    _ ≤ _ := hprod

/-- The variance lower bound is uniform across blocks. -/
theorem tilted_total_variance_lower {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (p q b : ℝ) (t : ι → ℝ) (hp : 0<p) (hq : 0<q)
    (hpq : p+q=1) (ht : ∀ i,|t i|≤b) :
    exp (-3*b)*((∑ i,n i:ℕ):ℝ)*p*q ≤
      ∑ i,(n i:ℝ)*tiltedSuccess p q (t i)*(1-tiltedSuccess p q (t i)) := by
  have hf (i : ι) : 1-tiltedSuccess p q (t i)=tiltedFailure p q (t i) := by
    linarith [tiltedSuccess_add_failure p q (t i) hp hq]
  simp_rw [hf]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (tilted_variance_lower p q (t i) b hp hq hpq (ht i)) (Nat.cast_nonneg (n i)))
  convert h using 1
  · simp only [Nat.cast_sum,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

end
end OptimalQuadrature.LeCamBlock
