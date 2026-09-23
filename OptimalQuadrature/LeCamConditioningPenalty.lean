import OptimalQuadrature.LeCamConservedExponentialMoments

/-! The conditioning penalty is of square-root size at the conserved mean. -/
namespace OptimalQuadrature.LeCamBlock
open Real
open scoped BigOperators
noncomputable section

theorem binomial_at_mean_log_lower (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hpa : (a:ℝ)=((a+b:ℕ):ℝ)*p) (hqb : (b:ℝ)=((a+b:ℕ):ℝ)*q) :
    -(log (2*π)+log (a+b:ℕ)+log p+log q)/2-1/4≤
      log (((a+b).choose a:ℝ)*p^a*q^b) := by
  have hs : 0<((a+b:ℕ):ℝ)*p := by rw [← hpa]; exact_mod_cast ha
  have ht : 0<((a+b:ℕ):ℝ)*q := by rw [← hqb]; exact_mod_cast hb
  have hl := log_choose_local a b ha hb _ _ 0 0 hs ht (by norm_num) (by norm_num)
    (by simpa using hpa) (by simpa using hqb)
  rw [chooseGaussianLog_normal_form (a+b) (by omega) p q 0 0 hp hq hpq (by ring)] at hl
  have hE : chooseErrorBound a b (((a+b:ℕ):ℝ)*p) (((a+b:ℕ):ℝ)*q) 0 0≤1/4 := by
    have ha1 : (1:ℝ)≤a := by exact_mod_cast ha
    have hb1 : (1:ℝ)≤b := by exact_mod_cast hb
    have hn1 : (1:ℝ)≤(a+b:ℕ) := by exact_mod_cast (show 1≤a+b by omega)
    have h1 : 1/(12*((a+b:ℕ):ℝ))≤1/12 := by apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
    have h2 : 1/(12*(a:ℝ))≤1/12 := by apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
    have h3 : 1/(12*(b:ℝ))≤1/12 := by apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
    simp only [chooseErrorBound,abs_zero,zero_pow (by decide : 3≠0),mul_zero,add_zero]
    linarith
  have hc : ((a+b).choose a:ℝ)≠0 := by exact_mod_cast Nat.choose_ne_zero (Nat.le_add_right a b)
  rw [log_mul (mul_ne_zero hc (pow_ne_zero _ hp.ne')) (pow_ne_zero _ hq.ne'),
    log_mul hc (pow_ne_zero _ hp.ne'),log_pow,log_pow]
  have h := (abs_le.mp (hl.trans hE)).1
  simp only [mul_zero,zero_pow (by decide : 2≠0),add_zero,zero_div,sub_zero] at h
  rw [hpa,hqb]
  nlinarith

/-- A completely explicit O(sqrt N) reciprocal-conditioning bound. -/
theorem conditioningMass_inv_le {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)]
    (hK0 : 0<K) (hKN : K<∑ i,n i)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p) :
    1/conditioningMass n K p q≤
      exp (1/4)*sqrt (2*π*((∑ i,n i:ℕ):ℝ)*p*q) := by
  let N := ∑ i,n i
  have hNK : K+(N-K)=N := Nat.add_sub_of_le hKN.le
  have hqN : ((N-K:ℕ):ℝ)=(N:ℝ)*q := by
    rw [Nat.cast_sub hKN.le]
    dsimp [N] at *
    nlinarith [congrArg (fun a => ((∑ i,n i:ℕ):ℝ)*a) hpq]
  have h := binomial_at_mean_log_lower K (N-K) hK0 (Nat.sub_pos_of_lt hKN) p q hp hq hpq
    (by rw [hNK]; exact hK) (by rw [hNK]; exact hqN)
  rw [hNK] at h
  have hden : 0<conditioningMass n K p q := conditioningMass_pos n K p q hp hq
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hlog : log (2*π)+log (N:ℝ)+log p+log q=log (2*π*(N:ℝ)*p*q) := by
    rw [log_mul (by positivity : 2*π*(N:ℝ)*p≠0) hq.ne',
      log_mul (by positivity : 2*π*(N:ℝ)≠0) hp.ne',log_mul (by positivity : 2*π≠0) hN.ne']
  rw [hlog] at h
  change -(log (2*π*(N:ℝ)*p*q))/2-1/4≤log (conditioningMass n K p q) at h
  have he := exp_le_exp.mpr (show -log (conditioningMass n K p q)≤1/4+log (2*π*(N:ℝ)*p*q)/2 by linarith)
  rw [exp_neg,exp_log hden,exp_add,exp_half,exp_log (by positivity)] at he
  simpa only [one_div,N] using he

end
end OptimalQuadrature.LeCamBlock
