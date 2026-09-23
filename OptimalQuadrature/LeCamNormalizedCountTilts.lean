import OptimalQuadrature.LeCamUniformCountTilts

/-! Normalized exponential tilts of conserved counts and uniform tail control. -/
namespace OptimalQuadrature.LeCamBlock
open Real
open scoped BigOperators
noncomputable section
variable {X : Type*} [Fintype X]

def tiltNormalizer (P : FiniteLeCam.Law X) (s : X → ℝ) : ℝ := ∑ x,P.mass x*exp (s x)

theorem tiltNormalizer_pos (P : FiniteLeCam.Law X) (s : X → ℝ) : 0<tiltNormalizer P s := by
  have h : 0<∑ x,P.mass x := by rw [P.total]; norm_num
  obtain ⟨x,hx,hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun x _ => P.nonneg x)).mp h
  exact (Finset.sum_pos_iff_of_nonneg (fun x _ => mul_nonneg (P.nonneg x) (exp_nonneg _))).mpr
    ⟨x,hx,mul_pos hp (exp_pos _)⟩

def tiltedLaw (P : FiniteLeCam.Law X) (s : X → ℝ) : FiniteLeCam.Law X where
  mass x := P.mass x*exp (s x)/tiltNormalizer P s
  nonneg x := div_nonneg (mul_nonneg (P.nonneg x) (exp_nonneg _)) (tiltNormalizer_pos P s).le
  total := by rw [← Finset.sum_div]; exact div_self (tiltNormalizer_pos P s).ne'

/-- Reverse exponential moments control normalization without a centering
assumption. This is a finite Cauchy-Schwarz identity. -/
theorem tiltNormalizer_reciprocal (P : FiniteLeCam.Law X) (s : X → ℝ) :
    1≤tiltNormalizer P s*tiltNormalizer P (fun x => -s x) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => sqrt (P.mass x)*exp (s x/2)) (fun x => sqrt (P.mass x)*exp (-s x/2))
  have hprod : ∀ x,(sqrt (P.mass x)*exp (s x/2))*(sqrt (P.mass x)*exp (-s x/2))=P.mass x := by
    intro x
    calc _ = (sqrt (P.mass x))^2*exp (s x/2+-s x/2) := by rw [exp_add]; ring
         _ = P.mass x := by rw [sq_sqrt (P.nonneg x)]; ring_nf; simp
  have hsquare : ∀ x a,(sqrt (P.mass x)*exp (a/2))^2=P.mass x*exp a := by
    intro x a
    rw [mul_pow,sq_sqrt (P.nonneg x),← exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(a/2)=a by ring]
  simp_rw [hprod,hsquare] at h
  rw [P.total,one_pow] at h
  exact h

/-- Uniform normalizer bounds for an entire box of linear tilt coefficients. -/
theorem conserved_tiltNormalizer_bounds {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)]
    (p q B : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1) (hB : 0≤B) (hB1 : B≤1)
    (t : ι → ℝ) (ht : ∀ i,|t i|≤B) :
    let M := exp (((∑ i,n i:ℕ):ℝ)*B^2)/conditioningMass n K p q
    1/M≤tiltNormalizer (conservedCountLaw n K) (fun k => countScore n p t k.val) ∧
      tiltNormalizer (conservedCountLaw n K) (fun k => countScore n p t k.val)≤M := by
  dsimp only
  have hu := conserved_exponential_moment_uniform n K p q B hp hq hpq hB hB1 t ht
  have hn := conserved_exponential_moment_uniform n K p q B hp hq hpq hB hB1
    (fun i => -t i) (fun i => by simpa using ht i)
  have he : ∀ a,countScore n p (fun i => -t i) a= -countScore n p t a := by
    intro a; simp [countScore,neg_mul,Finset.sum_neg_distrib]
  simp_rw [he] at hn
  refine ⟨?_,hu⟩
  have hr := tiltNormalizer_reciprocal (conservedCountLaw n K) (fun k => countScore n p t k.val)
  have hmul := mul_le_mul_of_nonneg_left hn (tiltNormalizer_pos (conservedCountLaw n K) (fun k => countScore n p t k.val)).le
  apply (div_le_iff₀ (div_pos (exp_pos _) (conditioningMass_pos n K p q hp hq))).mpr
  exact hr.trans hmul

/-- Tail control for the normalized tilted law, uniform over the coefficient
box. Both normalization factors are explicit and derived. -/
theorem conserved_tilted_coordinate_tail {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)]
    (p q B ell T : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hB : 0≤B) (hell : 0≤ell) (hsmall : B+ell≤1)
    (t : ι → ℝ) (ht : ∀ i,|t i|≤B) (j : ι) :
    (∑ k : FeasibleCounts n K,if T≤|(k.val j:ℝ)-(n j:ℝ)*p| then
      (tiltedLaw (conservedCountLaw n K) (fun k => countScore n p t k.val)).mass k else 0)≤
      2*exp (((∑ i,n i:ℕ):ℝ)*((B+ell)^2+B^2)-ell*T)/(conditioningMass n K p q)^2 := by
  classical
  let Z := tiltNormalizer (conservedCountLaw n K) (fun k => countScore n p t k.val)
  let M := exp (((∑ i,n i:ℕ):ℝ)*B^2)/conditioningMass n K p q
  have hZ : 0<Z := tiltNormalizer_pos _ _
  have hM : 0<M := div_pos (exp_pos _) (conditioningMass_pos n K p q hp hq)
  have hnorm := (conserved_tiltNormalizer_bounds n K p q B hp hq hpq hB (by linarith) t ht).1
  have htail := conserved_weighted_coordinate_tail n K p q B ell T hp hq hpq hB hell hsmall t ht j
  change (∑ k,if T≤|(k.val j:ℝ)-(n j:ℝ)*p| then (conservedCountLaw n K).mass k*exp (countScore n p t k.val)/Z else 0)≤_
  have hif : ∀ k : FeasibleCounts n K,
      (if T≤|(k.val j:ℝ)-(n j:ℝ)*p| then (conservedCountLaw n K).mass k*exp (countScore n p t k.val)/Z else 0)=
      (if T≤|(k.val j:ℝ)-(n j:ℝ)*p| then (conservedCountLaw n K).mass k*exp (countScore n p t k.val) else 0)/Z := by
    intro k; split_ifs <;> simp
  simp_rw [hif]
  rw [← Finset.sum_div]
  calc
    _ ≤ (2*exp (((∑ i,n i:ℕ):ℝ)*(B+ell)^2-ell*T)/conditioningMass n K p q)/Z :=
      div_le_div_of_nonneg_right htail hZ.le
    _ ≤ (2*exp (((∑ i,n i:ℕ):ℝ)*(B+ell)^2-ell*T)/conditioningMass n K p q)*M := by
      have hi : 1/Z≤M := by
        apply (div_le_iff₀ hZ).mpr
        have h := (div_le_iff₀ hM).mp hnorm
        nlinarith
      have hh := mul_le_mul_of_nonneg_left hi
        (show 0≤2*exp (((∑ i,n i:ℕ):ℝ)*(B+ell)^2-ell*T)/conditioningMass n K p q by
          exact div_nonneg (by positivity) (conditioningMass_pos n K p q hp hq).le)
      simpa only [mul_one_div] using hh
    _ = _ := by
      dsimp [M]
      rw [show ((∑ i,n i:ℕ):ℝ)*((B+ell)^2+B^2)-ell*T=
        (((∑ i,n i:ℕ):ℝ)*(B+ell)^2-ell*T)+((∑ i,n i:ℕ):ℝ)*B^2 by ring,exp_add]
      ring

end
end OptimalQuadrature.LeCamBlock
