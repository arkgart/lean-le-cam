import OptimalQuadrature.LeCamBlockLocalLimit

/-! Uniform central-window bounds and their vanishing limit. -/
namespace OptimalQuadrature.LeCamBlock
open Real Filter
open scoped BigOperators Topology
noncomputable section
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The conditioning denominator contributes one additional Stirling error. -/
theorem conditionedErrorBound_le (a b : ι → ℕ) (s t u v : ι → ℝ)
    (L S ρ : ℝ) (hL : 0<L) (ha : ∀ i, L≤a i) (hb : ∀ i, L≤b i)
    (hs : ∀ i, 0≤s i) (ht : ∀ i, 0≤t i)
    (hsS : ∀ i, s i≤S) (htS : ∀ i, t i≤S)
    (hu : ∀ i, |u i|≤ρ) (hv : ∀ i, |v i|≤ρ) :
    conditionedErrorBound a b s t u v ≤
      (Fintype.card ι:ℝ)*(3/(12*L)+8*S*ρ^3+2*ρ)+3/(12*L) := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  have hA : L ≤ ((∑ i,a i):ℕ) := (ha i₀).trans (by
    exact_mod_cast Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ i₀))
  have hB : L ≤ ((∑ i,b i):ℕ) := (hb i₀).trans (by
    exact_mod_cast Finset.single_le_sum (fun i _ => Nat.zero_le (b i)) (Finset.mem_univ i₀))
  have hden := chooseErrorBound_le (∑ i,a i) (∑ i,b i) (∑ i,a i) (∑ i,b i)
    0 0 L ((∑ i,a i:ℕ)+(∑ i,b i:ℕ)) 0 hL hA hB (by positivity) (by positivity)
    (by exact_mod_cast Nat.le_add_right (∑ i,a i) (∑ i,b i))
    (by exact_mod_cast Nat.le_add_left (∑ i,b i) (∑ i,a i)) (by simp) (by simp)
  simp only [zero_pow (by decide : 3≠0), mul_zero, add_zero] at hden
  unfold conditionedErrorBound
  apply add_le_add _ hden
  calc
    _ ≤ ∑ _i : ι, (3/(12*L)+8*S*ρ^3+2*ρ) := Finset.sum_le_sum (fun i _ =>
      chooseErrorBound_le (a i) (b i) (s i) (t i) (u i) (v i) L S ρ hL
        (ha i) (hb i) (hs i) (ht i) (hsS i) (htS i) (hu i) (hv i))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- At a square-root fluctuation scale, the log error is O(1/r).
The sample/block sizes are of order r². -/
def localRate (m : ℕ) (c C R r : ℝ) : ℝ :=
  3*((m:ℝ)+1)/(12*c*r^2)+(m:ℝ)*(8*C*R^3+2*R)/r

theorem conditioned_log_local_rate
    (a b : ι → ℕ) (ha0 : ∀ i, 0<a i) (hb0 : ∀ i, 0<b i)
    (s t u v : ι → ℝ) (hs : ∀ i, 0<s i) (ht : ∀ i, 0<t i)
    (hu0 : ∀ i, |u i|≤1/2) (hv0 : ∀ i, |v i|≤1/2)
    (ha' : ∀ i, (a i:ℝ)=s i*(1+u i)) (hb' : ∀ i, (b i:ℝ)=t i*(1+v i))
    (c C R r : ℝ) (hc : 0<c) (hr : 0<r)
    (ha : ∀ i, c*r^2≤a i) (hb : ∀ i, c*r^2≤b i)
    (hsS : ∀ i, s i≤C*r^2) (htS : ∀ i, t i≤C*r^2)
    (hu : ∀ i, |u i|≤R/r) (hv : ∀ i, |v i|≤R/r) :
    |log (conditionedMass a b)-conditionedGaussianLog a b s t u v| ≤
      localRate (Fintype.card ι) c C R r := by
  apply (conditioned_log_local_limit a b ha0 hb0 s t u v hs ht hu0 hv0 ha' hb').trans
  have he := conditionedErrorBound_le a b s t u v (c*r^2) (C*r^2) (R/r)
    (by positivity) ha hb (fun i => (hs i).le) (fun i => (ht i).le) hsS htS hu hv
  convert he using 1
  unfold localRate
  field_simp
  ring

/-- The displayed bound tends to zero, with fixed block number and constants. -/
theorem localRate_tendsto (m : ℕ) (c C R : ℝ) (hc : 0<c) :
    Tendsto (localRate m c C R) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => 3*((m:ℝ)+1)/(12*c*r^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2≠0)).const_mul_atTop (by positivity))
  have h2 : Tendsto (fun r : ℝ => (m:ℝ)*(8*C*R^3+2*R)/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa only [localRate, add_zero] using h1.add h2

/-- The multiplicative local error also vanishes. -/
theorem relative_localRate_tendsto (m : ℕ) (c C R : ℝ) (hc : 0<c) :
    Tendsto (fun r => exp (localRate m c C R r)-1) atTop (𝓝 0) := by
  simpa using ((Real.continuous_exp.tendsto 0).comp (localRate_tendsto m c C R hc)).sub
    (tendsto_const_nhds (x := (1:ℝ)))

/-- The Gaussian profile on the conservation hyperplane, written without a
matrix inverse. Its precision quadratic is the sum of block precisions. -/
def bridgeGaussianLog (n : ι → ℕ) (p q : ℝ) (u v : ι → ℝ) : ℝ :=
  (log ((∑ i,n i):ℕ) - (∑ i, log (n i)) -
    ((Fintype.card ι:ℝ)-1)*(log (2*π)+log p+log q) -
    (∑ i, ((n i:ℝ)*p*(u i)^2+(n i:ℝ)*q*(v i)^2)))/2

/-- Common p and exact conservation cancel the entropy and linear terms.
This identifies the local profile as a Gaussian quadratic, rather than an
arbitrary exponentiated Taylor polynomial. -/
theorem conditionedGaussianLog_eq_bridge
    (a b : ι → ℕ) (hn : ∀ i, 0<a i+b i)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1) (u v : ι → ℝ)
    (hbal : ∀ i, p*u i+q*v i=0)
    (hA : ((∑ i,a i):ℕ) = (((∑ i,a i)+(∑ i,b i):ℕ):ℝ)*p)
    (hB : ((∑ i,b i):ℕ) = (((∑ i,a i)+(∑ i,b i):ℕ):ℝ)*q)
    (hcon : ∑ i, ((a i+b i:ℕ):ℝ)*p*u i = 0) :
    conditionedGaussianLog a b (fun i => (a i+b i:ℕ)*p)
      (fun i => (a i+b i:ℕ)*q) u v = bridgeGaussianLog (fun i => a i+b i) p q u v := by
  have hN : 0 < (∑ i,a i)+(∑ i,b i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_pos (fun i _ => hn i) Finset.univ_nonempty
  have hden := chooseGaussianLog_normal_form ((∑ i,a i)+(∑ i,b i)) hN p q 0 0 hp hq hpq (by ring)
  rw [← hA, ← hB] at hden
  simp only [Nat.cast_sum] at hden
  unfold conditionedGaussianLog bridgeGaussianLog
  rw [hden]
  simp_rw [chooseGaussianLog_normal_form _ (hn _) p q _ _ hp hq hpq (hbal _)]
  simp only [mul_zero, zero_pow (by decide : 2≠0), add_zero]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [← Finset.sum_mul, hcon, zero_mul]
  simp only [Finset.sum_neg_distrib, Nat.cast_add, Nat.cast_sum, Finset.sum_add_distrib]
  ring

/-- Relative local-limit bound against the explicit conserved Gaussian profile.
The hypotheses concern counts, their means, and the central-window scale;
no Gaussian approximation or local-limit assertion is assumed. -/
theorem conditioned_relative_local_rate
    (a b : ι → ℕ) (ha0 : ∀ i, 0<a i) (hb0 : ∀ i, 0<b i)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1) (u v : ι → ℝ)
    (hu0 : ∀ i, |u i|≤1/2) (hv0 : ∀ i, |v i|≤1/2)
    (ha' : ∀ i, (a i:ℝ)=(a i+b i:ℕ)*p*(1+u i))
    (hb' : ∀ i, (b i:ℝ)=(a i+b i:ℕ)*q*(1+v i))
    (hA : ((∑ i,a i):ℕ) = (((∑ i,a i)+(∑ i,b i):ℕ):ℝ)*p)
    (hB : ((∑ i,b i):ℕ) = (((∑ i,a i)+(∑ i,b i):ℕ):ℝ)*q)
    (c C R r : ℝ) (hc : 0<c) (hr : 0<r)
    (ha : ∀ i, c*r^2≤a i) (hb : ∀ i, c*r^2≤b i)
    (hsS : ∀ i, ((a i+b i:ℕ):ℝ)*p≤C*r^2)
    (htS : ∀ i, ((a i+b i:ℕ):ℝ)*q≤C*r^2)
    (hu : ∀ i, |u i|≤R/r) (hv : ∀ i, |v i|≤R/r) :
    |conditionedMass a b / exp (bridgeGaussianLog (fun i => a i+b i) p q u v)-1| ≤
      exp (localRate (Fintype.card ι) c C R r)-1 := by
  have hn : ∀ i, 0<a i+b i := fun i => by have := ha0 i; omega
  have hbal : ∀ i, p*u i+q*v i=0 := by
    intro i
    have hai := ha' i
    have hbi := hb' i
    have hi : (0:ℝ)<(a i+b i:ℕ) := by exact_mod_cast hn i
    have he : ((a i+b i:ℕ):ℝ)*(p*u i+q*v i)=0 := by
      have hcast : ((a i+b i:ℕ):ℝ)=(a i:ℝ)+(b i:ℝ) := by push_cast; rfl
      nlinarith [mul_eq_mul_left_iff.mpr (Or.inl hpq : p+q=1 ∨ ((a i+b i:ℕ):ℝ)=0)]
    exact (mul_eq_zero.mp he).resolve_left hi.ne'
  have hcon : ∑ i, ((a i+b i:ℕ):ℝ)*p*u i=0 := by
    have he : ∀ i, ((a i+b i:ℕ):ℝ)*p*u i=(a i:ℝ)-((a i+b i:ℕ):ℝ)*p := by
      intro i; nlinarith [ha' i]
    simp_rw [he]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, ← Nat.cast_sum,
      Finset.sum_add_distrib, hA, sub_self]
  have h := conditioned_log_local_rate a b ha0 hb0
    (fun i => (a i+b i:ℕ)*p) (fun i => (a i+b i:ℕ)*q) u v
    (fun i => mul_pos (by exact_mod_cast hn i) hp)
    (fun i => mul_pos (by exact_mod_cast hn i) hq) hu0 hv0 ha' hb'
    c C R r hc hr ha hb hsS htS hu hv
  rw [conditionedGaussianLog_eq_bridge a b hn p q hp hq hpq u v hbal hA hB hcon] at h
  exact relative_error_of_log_bound _ _ _ (conditionedMass_pos a b) h

lemma block_precision_identity (n p q u v : ℝ) (hn : 0<n) (hp : 0<p) (hq : 0<q)
    (hpq : p+q=1) (hbal : p*u+q*v=0) :
    n*p*u^2+n*q*v^2 = (n*p*u)^2/(n*p*q) := by
  have hv : v= -(p*u)/q := by apply (eq_div_iff hq.ne').mpr; nlinarith
  rw [hv]
  field_simp
  linear_combination u^2 * hpq

/-- Log of the conserved Gaussian lattice profile in count-displacement
coordinates. The m-1 dimensional normalizing prefactor is explicit. -/
def bridgeLogDensity (n : ι → ℕ) (p q : ℝ) (d : ι → ℝ) : ℝ :=
  (log ((∑ i,n i):ℕ)-(∑ i,log (n i))-
    ((Fintype.card ι:ℝ)-1)*(log (2*π)+log p+log q))/2 -
      ∑ i, (d i)^2/(2*(n i:ℝ)*p*q)

omit [Nonempty ι] in
theorem bridgeGaussianLog_eq_density (n : ι → ℕ) (hn : ∀ i, 0<n i)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1) (u v : ι → ℝ)
    (hbal : ∀ i, p*u i+q*v i=0) :
    bridgeGaussianLog n p q u v = bridgeLogDensity n p q (fun i => (n i:ℝ)*p*u i) := by
  unfold bridgeGaussianLog bridgeLogDensity
  have hh : ∀ i, (n i:ℝ)*p*(u i)^2+(n i:ℝ)*q*(v i)^2 =
      ((n i:ℝ)*p*u i)^2/((n i:ℝ)*p*q) := fun i =>
    block_precision_identity (n i) p q (u i) (v i) (by exact_mod_cast hn i) hp hq hpq (hbal i)
  simp_rw [hh]
  have he : (∑ i, ((n i:ℝ)*p*u i)^2/((n i:ℝ)*p*q))/2 =
      ∑ i, ((n i:ℝ)*p*u i)^2/(2*(n i:ℝ)*p*q) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _; ring
  linarith

end
end OptimalQuadrature.LeCamBlock
