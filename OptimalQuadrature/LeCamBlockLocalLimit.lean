import OptimalQuadrature.LeCamStirlingBound

/-! A finite, explicit local Gaussian estimate for conserved block counts.
All bounds are derived from factorials and logarithmic Taylor remainders. -/
namespace OptimalQuadrature.LeCamBlock
open Real Filter
open scoped BigOperators Topology
noncomputable section

lemma log_jet_two (u : ℝ) (hu : |u| ≤ 1/2) :
    |log (1+u) - u + u^2/2| ≤ 2*|u|^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by simpa using (hu.trans_lt (by norm_num : (1:ℝ)/2 < 1))) 2
  norm_num [Finset.sum_range_succ, abs_neg] at h
  have hden : 0 < 1-|u| := by linarith
  have hb : |u|^3/(1-|u|) ≤ 2*|u|^3 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [pow_nonneg (abs_nonneg u) 3]
  calc
    _ = |(-u + u^2/2) + log (1+u)| := by congr 1; ring
    _ ≤ |u|^3/(1-|u|) := by simpa [sub_neg_eq_add] using h
    _ ≤ _ := hb

lemma log_jet_zero (u : ℝ) (hu : |u| ≤ 1/2) : |log (1+u)| ≤ 2*|u| := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u)
    (by simpa using (hu.trans_lt (by norm_num : (1:ℝ)/2 < 1))) 0
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, abs_neg, pow_one,
    sub_neg_eq_add] at h
  apply h.trans
  apply (div_le_iff₀ (by linarith : 0 < 1-|u|)).mpr
  nlinarith [abs_nonneg u]

/-- The entropy jet has a uniform cubic remainder on a half-radius disk. -/
lemma entropy_jet (u : ℝ) (hu : |u| ≤ 1/2) :
    |(1+u)*log (1+u)-u-u^2/2| ≤ 4*|u|^3 := by
  have h := log_jet_two u hu
  have hu' := (abs_le.mp hu)
  have hpow := pow_nonneg (abs_nonneg u) 3
  have h1 : |1+u| ≤ 3/2 := by rw [abs_of_nonneg (by linarith)]; linarith
  calc
    _ = |(1+u)*(log (1+u)-u+u^2/2)-u^3/2| := by congr 1; ring
    _ ≤ |1+u| *|log (1+u)-u+u^2/2| + |u|^3/2 := by
      have hh := abs_sub ((1+u)*(log (1+u)-u+u^2/2)) (u^3/2)
      rw [abs_mul, abs_div, abs_pow, abs_two] at hh
      exact hh
    _ ≤ _ := by nlinarith [mul_le_mul h1 h (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3/2)]

/-- Taylor estimate for the full Stirling main term, including the logarithmic
prefactor. The linear and quadratic terms are the Gaussian terms. -/
theorem factorialMain_jet (s u : ℝ) (hs : 0 < s) (hu : |u| ≤ 1/2) :
    |factorialMain (s*(1+u))-factorialMain s-s*u*log s-s*u^2/2| ≤
      4*s*|u|^3+|u| := by
  have hup : 0 < 1+u := by have := (abs_le.mp hu).1; linarith
  have hid : factorialMain (s*(1+u))-factorialMain s-s*u*log s-s*u^2/2 =
      s*((1+u)*log (1+u)-u-u^2/2)+log (1+u)/2 := by
    rw [factorialMain, factorialMain, log_mul hs.ne' hup.ne']
    ring
  rw [hid]
  calc
    _ ≤ s*|(1+u)*log (1+u)-u-u^2/2|+|log (1+u)|/2 := by
      have hh := abs_add_le (s*((1+u)*log (1+u)-u-u^2/2)) (log (1+u)/2)
      rw [abs_mul, abs_of_pos hs, abs_div, abs_two] at hh
      exact hh
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (entropy_jet u hu) hs.le,
      log_jet_zero u hu]

/-- Count-form Taylor bound: s is the expected count and s*u its displacement. -/
theorem log_factorial_jet (k : ℕ) (hk : 0 < k) (s u : ℝ)
    (hs : 0 < s) (hu : |u| ≤ 1/2) (hkval : (k:ℝ)=s*(1+u)) :
    |log (k.factorial:ℝ) - (factorialMain s+s*u*log s+s*u^2/2)| ≤
      1/(12*(k:ℝ))+4*s*|u|^3+|u| := by
  have h := factorialError_bounds k hk
  have hj := factorialMain_jet s u hs hu
  rw [← hkval] at hj
  have hid : log (k.factorial:ℝ) - (factorialMain s+s*u*log s+s*u^2/2) =
      factorialError k + (factorialMain k-factorialMain s-s*u*log s-s*u^2/2) := by
    unfold factorialError; ring
  rw [hid]
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg h.1]; linarith)

/-- A quadratic approximation to the log binomial coefficient. Here s,t are
expected successes/failures and u,v are their relative displacements. -/
def chooseGaussianLog (n : ℕ) (s t u v : ℝ) : ℝ :=
  factorialMain n - (factorialMain s+s*u*log s+s*u^2/2) -
    (factorialMain t+t*v*log t+t*v^2/2)

def chooseErrorBound (a b : ℕ) (s t u v : ℝ) : ℝ :=
  1/(12*((a+b:ℕ):ℝ))+1/(12*(a:ℝ))+1/(12*(b:ℝ))+
    4*s*|u|^3+|u|+4*t*|v|^3+|v|

lemma log_choose_eq (a b : ℕ) :
    log ((a+b).choose a : ℝ) = log ((a+b).factorial : ℝ) -
      log (a.factorial:ℝ)-log (b.factorial:ℝ) := by
  have he : ((a+b).choose a : ℝ)*(a.factorial:ℝ)*(b.factorial:ℝ) =
      ((a+b).factorial:ℝ) := by
    exact_mod_cast (show (a+b).choose a * a.factorial * b.factorial = (a+b).factorial by
      simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b))
  have hc : ((a+b).choose a : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (Nat.le_add_right a b)
  have ha : (a.factorial:ℝ) ≠ 0 := by positivity
  have hb : (b.factorial:ℝ) ≠ 0 := by positivity
  have hlog := congrArg log he
  rw [log_mul (mul_ne_zero hc ha) hb, log_mul hc ha] at hlog
  linarith

/-- Actual factorial/binomial local estimate, with no approximation premise. -/
theorem log_choose_local (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (s t u v : ℝ) (hs : 0<s) (ht : 0<t)
    (hu : |u|≤1/2) (hv : |v|≤1/2)
    (ha' : (a:ℝ)=s*(1+u)) (hb' : (b:ℝ)=t*(1+v)) :
    |log ((a+b).choose a : ℝ)-chooseGaussianLog (a+b) s t u v| ≤
      chooseErrorBound a b s t u v := by
  have hn := factorialError_bounds (a+b) (by omega)
  have h1 := log_factorial_jet a ha s u hs hu ha'
  have h2 := log_factorial_jet b hb t v ht hv hb'
  rw [log_choose_eq]
  have hid : log ((a+b).factorial:ℝ)-log (a.factorial:ℝ)-log (b.factorial:ℝ)-
      chooseGaussianLog (a+b) s t u v = factorialError (a+b)-
      (log (a.factorial:ℝ)-(factorialMain s+s*u*log s+s*u^2/2))-
      (log (b.factorial:ℝ)-(factorialMain t+t*v*log t+t*v^2/2)) := by
    unfold chooseGaussianLog factorialError; ring
  rw [hid]
  have hh := (abs_sub (factorialError (a+b)-
      (log (a.factorial:ℝ)-(factorialMain s+s*u*log s+s*u^2/2)))
      (log (b.factorial:ℝ)-(factorialMain t+t*v*log t+t*v^2/2))).trans
        (add_le_add (abs_sub (factorialError (a+b))
          (log (a.factorial:ℝ)-(factorialMain s+s*u*log s+s*u^2/2))) le_rfl)
  exact hh.trans (by rw [abs_of_nonneg hn.1]; unfold chooseErrorBound; linarith)

variable {ι : Type*} [Fintype ι]

/-- The exact conserved block mass, in success/failure coordinates. -/
def conditionedMass (a b : ι → ℕ) : ℝ :=
  (∏ i, ((a i+b i).choose (a i):ℝ)) /
    (((∑ i, a i)+(∑ i, b i)).choose (∑ i, a i):ℝ)

/-- Quadratic local profile with the conditioning denominator included. -/
def conditionedGaussianLog (a b : ι → ℕ) (s t u v : ι → ℝ) : ℝ :=
  (∑ i, chooseGaussianLog (a i+b i) (s i) (t i) (u i) (v i)) -
    chooseGaussianLog ((∑ i,a i)+(∑ i,b i)) (∑ i,a i) (∑ i,b i) 0 0

def conditionedErrorBound (a b : ι → ℕ) (s t u v : ι → ℝ) : ℝ :=
  (∑ i, chooseErrorBound (a i) (b i) (s i) (t i) (u i) (v i)) +
    chooseErrorBound (∑ i,a i) (∑ i,b i) (∑ i,a i) (∑ i,b i) 0 0

lemma conditionedMass_pos (a b : ι → ℕ) : 0 < conditionedMass a b := by
  unfold conditionedMass
  apply div_pos
  · exact Finset.prod_pos (fun i _ => by exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _))
  · exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)

/-- Conditioned block local-limit estimate: every error term is explicit,
including the cost of conditioning on the conserved total. -/
theorem conditioned_log_local_limit [Nonempty ι]
    (a b : ι → ℕ) (ha : ∀ i, 0<a i) (hb : ∀ i, 0<b i)
    (s t u v : ι → ℝ) (hs : ∀ i, 0<s i) (ht : ∀ i, 0<t i)
    (hu : ∀ i, |u i|≤1/2) (hv : ∀ i, |v i|≤1/2)
    (ha' : ∀ i, (a i:ℝ)=s i*(1+u i)) (hb' : ∀ i, (b i:ℝ)=t i*(1+v i)) :
    |log (conditionedMass a b)-conditionedGaussianLog a b s t u v| ≤
      conditionedErrorBound a b s t u v := by
  classical
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have hB : 0 < ∑ i, b i := Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  have hden := log_choose_local (∑ i,a i) (∑ i,b i) hA hB
    (∑ i,a i) (∑ i,b i) 0 0 (by exact_mod_cast hA) (by exact_mod_cast hB)
    (by norm_num) (by norm_num) (by simp) (by simp)
  have he : log (conditionedMass a b)-conditionedGaussianLog a b s t u v =
      (∑ i, (log ((a i+b i).choose (a i):ℝ)-chooseGaussianLog (a i+b i) (s i) (t i) (u i) (v i))) -
      (log (((∑ i,a i)+(∑ i,b i)).choose (∑ i,a i):ℝ)-
        chooseGaussianLog ((∑ i,a i)+(∑ i,b i)) (∑ i,a i) (∑ i,b i) 0 0) := by
    unfold conditionedMass conditionedGaussianLog
    rw [log_div (Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast Nat.choose_ne_zero (Nat.le_add_right (a i) (b i)))) (by exact_mod_cast Nat.choose_ne_zero (Nat.le_add_right _ _)),
      log_prod (fun i _ => by exact_mod_cast Nat.choose_ne_zero (Nat.le_add_right _ _))]
    rw [Finset.sum_sub_distrib]
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ =>
      log_choose_local (a i) (b i) (ha i) (hb i) (s i) (t i) (u i) (v i)
        (hs i) (ht i) (hu i) (hv i) (ha' i) (hb' i)))) hden)

/-- A common success probability removes the non-Gaussian entropy and linear
terms after conditioning. This identity exposes the Gaussian quadratic. -/
theorem chooseGaussianLog_normal_form (n : ℕ) (hn : 0<n)
    (p q u v : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hbal : p*u+q*v=0) :
    chooseGaussianLog n (n*p) (n*q) u v =
      -(n:ℝ)*(p*log p+q*log q) - (n:ℝ)*p*u*(log p-log q) -
      (log (2*π)+log n+log p+log q)/2 -
      ((n:ℝ)*p*u^2+(n:ℝ)*q*v^2)/2 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold chooseGaussianLog factorialMain
  rw [log_mul hn' hp.ne', log_mul hn' hq.ne']
  linear_combination
    (-(n:ℝ)*log n+(n:ℝ)) * hpq -
      (n:ℝ)*(log n+log q) * hbal

/-- Uniform envelope over a rectangular central window. -/
theorem chooseErrorBound_le (a b : ℕ) (s t u v L S ρ : ℝ)
    (hL : 0<L) (ha : L≤a) (hb : L≤b)
    (hs : 0≤s) (_ht : 0≤t) (hsS : s≤S) (htS : t≤S)
    (hu : |u|≤ρ) (hv : |v|≤ρ) :
    chooseErrorBound a b s t u v ≤ 3/(12*L)+8*S*ρ^3+2*ρ := by
  have hρ : 0≤ρ := (abs_nonneg u).trans hu
  have hS : 0≤S := hs.trans hsS
  have h1 : 1/(12*((a+b:ℕ):ℝ)) ≤ 1/(12*L) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  have h2 : 1/(12*(a:ℝ)) ≤ 1/(12*L) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3 : 1/(12*(b:ℝ)) ≤ 1/(12*L) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h4 := mul_le_mul hsS (pow_le_pow_left₀ (abs_nonneg u) hu 3)
    (pow_nonneg (abs_nonneg u) 3) hS
  have h5 := mul_le_mul htS (pow_le_pow_left₀ (abs_nonneg v) hv 3)
    (pow_nonneg (abs_nonneg v) 3) hS
  unfold chooseErrorBound
  have he : 3/(12*L) = 3*(1/(12*L)) := by ring
  rw [he]
  linarith only [h1, h2, h3, h4, h5, hu, hv]

/-- Explicit relative error from a logarithmic local estimate. -/
theorem relative_error_of_log_bound (w G ε : ℝ) (hw : 0<w)
    (h : |log w-G|≤ε) : |w/exp G-1|≤exp ε-1 := by
  have hε : 0≤ε := (abs_nonneg _).trans h
  have hl : exp (-ε) ≤ w/exp G := by
    rw [← exp_log hw, ← exp_sub]
    exact exp_le_exp.mpr (abs_le.mp h).1
  have hr : w/exp G ≤ exp ε := by
    rw [← exp_log hw, ← exp_sub]
    exact exp_le_exp.mpr (abs_le.mp h).2
  have hexp : 2 ≤ exp ε+exp (-ε) := by
    have h1 := Real.add_one_le_exp ε
    have h2 := Real.add_one_le_exp (-ε)
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end OptimalQuadrature.LeCamBlock
