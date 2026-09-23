import OptimalQuadrature.LeCamJitterTailTransfer
import OptimalQuadrature.LeCamTiltedDensityAssembly

/-! Quantitative, uniform comparison of normalized tilted count and Gaussian
laws. Every local, coverage, normalizer and tail input is discharged. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators NNReal ENNReal
noncomputable section

/-- A common error budget for every tilt in the coefficient box `|t_i| ≤ B`.
`T` is the count displacement threshold and `ell` the Chernoff parameter. -/
def uniformTiltError (m : ℕ) (N : ℕ) (L S R U W B ell T penalty : ℝ) : ℝ :=
  (exp (windowLogError m L S R U W+((m:ℝ)+1)*B*(((m:ℝ)+1)/2))-1)*
    exp (2*((m:ℝ)+1)*U^2*B^2+(m:ℝ)*log 2/2)+
  ((m:ℝ)+1)*2*exp ((N:ℝ)*(B+ell)^2-ell*T)/penalty+
  exp (2*((m:ℝ)+1)*U^2*B^2+(m:ℝ)*log 2/2-R^2/8)

/-- Normalization cancels the central Gaussian moment factor exactly.
Only the tail terms retain the conservative existing estimates. -/
def practicalUniformTiltError (m : ℕ) (N : ℕ) (L S R U W B ell T penalty : ℝ) : ℝ :=
  (exp (windowLogError m L S R U W+((m:ℝ)+1)*B*(((m:ℝ)+1)/2))-1)+
  ((m:ℝ)+1)*2*exp ((N:ℝ)*(B+ell)^2-ell*T)/penalty+
  exp (2*((m:ℝ)+1)*U^2*B^2+(m:ℝ)*log 2/2-R^2/8)

/-- Uniform normalizer and normalized half-L1 bounds for the actual jittered
conserved experiment, with only explicit numerical hypotheses. -/
theorem conserved_tilted_global_sharp {m K : ℕ} (n : Fin (m+1) → ℕ)
    [Nonempty (BlockSample n K)] (p q L S R U W B ell T : ℝ)
    (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p)
    (hL : 0<L) (hS : 0≤S) (hR : 0≤R) (hU : 0≤U) (hW : 0<W)
    (hB : 0≤B) (hell : 0≤ell) (hsmall : B+ell≤1) (hT : 0≤T)
    (hsize : R*U+((m:ℝ)+1)/2≤L)
    (hpl : ∀ i,2*L≤(n i:ℝ)*p) (hql : ∀ i,2*L≤(n i:ℝ)*q)
    (hpu : ∀ i,(n i:ℝ)*p≤S) (hqu : ∀ i,(n i:ℝ)*q≤S)
    (hvl : ∀ i,W≤(n i:ℝ)*p*q) (hvu : ∀ i,(n i:ℝ)*p*q≤U^2)
    (hgap : ((m:ℝ)+1)*(T+((m:ℝ)+1)/2)^2<R^2*W)
    (t : Fin (m+1) → ℝ) (ht : ∀ i,|t i|≤B) :
    let P := conservedCountLaw n K
    let score := fun k : FeasibleCounts n K => countScore n p t k.val
    let f := centeredJitterDensity freeCountEmbedding (tiltedLaw P score) (fun i => (n i.castSucc:ℝ)*p)
    let g := gaussianTiltWeight (blockVariances n p q) t
    let E := uniformTiltError m (∑ i,n i) L S R U W B ell T (conditioningMass n K p q)
    |tiltNormalizer P score-(∫ x,g x)|≤E ∧
    (∫ x,|f x-g x/(∫ y,g y)|)/2≤
      practicalUniformTiltError m (∑ i,n i) L S R U W B ell T (conditioningMass n K p q) := by
  classical
  dsimp only
  let P := conservedCountLaw n K
  let score := fun k : FeasibleCounts n K => countScore n p t k.val
  let c := fun i : Fin m => (n i.castSucc:ℝ)*p
  let f := centeredJitterDensity freeCountEmbedding (tiltedLaw P score) c
  let Z := tiltNormalizer P score
  let v := blockVariances n p q
  let g := gaussianTiltWeight v t
  let ε := exp (windowLogError m L S R U W+((m:ℝ)+1)*B*(((m:ℝ)+1)/2))-1
  let M := exp (2*((m:ℝ)+1)*U^2*B^2+(m:ℝ)*log 2/2)
  let A := ((m:ℝ)+1)*2*exp (((∑ i,n i:ℕ):ℝ)*(B+ell)^2-ell*T)/conditioningMass n K p q
  let C := exp (2*((m:ℝ)+1)*U^2*B^2+(m:ℝ)*log 2/2-R^2/8)
  have hn : ∀ i,0<n i := by
    intro i
    have h := hvl i
    by_contra hh
    have hz : n i=0 := by omega
    simp only [hz,Nat.cast_zero,zero_mul] at h
    linarith
  have hv : ∀ i,v i≠0 := blockVariances_ne_zero n hn p q hp hq
  have hvc : ∀ i,(v i:ℝ)=(n i:ℝ)*p*q := congrFun (blockVariances_coe n p q hp.le hq.le)
  have hc : ∑ i,(n i:ℝ)*p=(K:ℝ) := by rw [← Finset.sum_mul,← Nat.cast_sum]; exact hK.symm
  have hZ : 0<Z := tiltNormalizer_pos P score
  have hf : Integrable f := centeredJitterDensity_integrable _ _ _
  have hf1 : ∫ x,f x=1 := centeredJitterDensity_integral _ _ _
  have hg : Integrable g := gaussianTiltWeight_integrable v hv t
  have hg0 : ∀ x,0<g x := fun x => mul_pos (exp_pos _) (exp_pos _)
  have hF : Integrable (fun x => f x*Z) := hf.mul_const Z
  have hFint : ∫ x,f x*Z=Z := by rw [integral_mul_const,hf1,one_mul]
  have henergy : ∑ i,(v i:ℝ)*(t i)^2≤((m:ℝ)+1)*U^2*B^2 := by
    calc _ ≤ ∑ _i : Fin (m+1),U^2*B^2 := Finset.sum_le_sum (fun i _ => by
           have hi : (t i)^2≤B^2 := by nlinarith [ht i,sq_abs (t i),abs_nonneg (t i)]
           exact mul_le_mul (by rw [hvc]; exact hvu i) hi (sq_nonneg _) (sq_nonneg _))
         _ = _ := by simp; ring
  let central := {x : Fin m → ℝ | bridgeEnergy v x<R^2}
  have hs : MeasurableSet central := measurableSet_lt (bridgeEnergy_measurable v) measurable_const
  have he : 0≤ε := by
    apply sub_nonneg.mpr
    apply one_le_exp_iff.mpr
    dsimp [windowLogError]
    positivity
  have hM : ∫ x,g x≤M := (gaussianTiltWeight_integral_le v hv t).trans
    (exp_le_exp.mpr (by nlinarith [henergy]))
  have hlocal : ∀ x∈central,|f x*Z-g x|≤ε*g x := by
    intro x hx
    have h := conserved_tilted_energy_window n p q L S R U W B hp hq hpq hK hL hR hU hW hB
      hsize hpl hql hpu hqu hvl hvu t ht x (le_of_lt hx)
    change |f x*Z/g x-1|≤ε at h
    rw [← div_self (hg0 x).ne',← sub_div,abs_div,abs_of_pos (hg0 x)] at h
    exact (div_le_iff₀ (hg0 x)).mp h
  have htailF : ∫ x in centralᶜ,f x*Z≤A := by
    have hevent := centeredJitter_weighted_event_le freeCountEmbedding P score c centralᶜ hs.compl
      (fun k => ∃ i,T≤|(k.val i:ℝ)-(n i:ℝ)*p|) (fun k x hx hcell =>
        energy_tail_cell_coverage n (fun i => (n i:ℝ)*p) hc v W R T hW hT
          (fun i => by rw [hvc]; exact hvl i) hgap k x (le_of_not_gt hx) hcell)
    apply hevent.trans
    have hb := conserved_weighted_box_tail n K p q B ell T hp hq hpq hB hell hsmall t ht
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hb
    convert hb using 1
    congr 1
    funext k
    split_ifs <;> rfl
  have htailG : ∫ x in centralᶜ,g x≤C := by
    have hset : centralᶜ={x | R^2≤bridgeEnergy v x} := by ext x; simp [central,not_lt]
    rw [hset]
    exact (gaussianTiltWeight_tail v hv t R).trans (exp_le_exp.mpr (by nlinarith [henergy]))
  have h := tilted_density_assembly volume (fun x => f x*Z) g hF hg
    (fun x => mul_nonneg ENNReal.toReal_nonneg hZ.le) (fun x => (hg0 x).le)
    (by rw [hFint]; exact hZ) (gaussianTiltWeight_integral_ge_one v hv t)
    central hs ε M A C he hM hlocal htailF htailG
  rw [hFint] at h
  have hcancel : (fun x => |f x*Z/Z-g x/(∫ y,g y)|)=(fun x => |f x-g x/(∫ y,g y)|) := by
    funext x
    rw [mul_div_cancel_right₀ _ hZ.ne']
  rw [hcancel] at h
  have hsharp := tilted_density_assembly_relative volume (fun x => f x*Z) g hF hg
    (fun x => mul_nonneg ENNReal.toReal_nonneg hZ.le) (fun x => (hg0 x).le)
    (by rw [hFint]; exact hZ)
    (lt_of_lt_of_le zero_lt_one (gaussianTiltWeight_integral_ge_one v hv t))
    central hs ε A C he hlocal htailF htailG
  rw [hFint,hcancel] at hsharp
  refine ⟨h.1,hsharp.trans ?_⟩
  have hAC : 0≤A+C := by
    dsimp [A,C]
    exact add_nonneg (div_nonneg (by positivity) (conditioningMass_pos n K p q hp hq).le) (exp_nonneg _)
  have hdiv := div_le_self hAC (gaussianTiltWeight_integral_ge_one v hv t)
  change ε+(A+C)/(∫ x,g x)≤ε+A+C
  linarith

/-- Backwards-compatible, more conservative joint bound. -/
theorem conserved_tilted_global {m K : ℕ} (n : Fin (m+1) → ℕ)
    [Nonempty (BlockSample n K)] (p q L S R U W B ell T : ℝ)
    (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p)
    (hL : 0<L) (hS : 0≤S) (hR : 0≤R) (hU : 0≤U) (hW : 0<W)
    (hB : 0≤B) (hell : 0≤ell) (hsmall : B+ell≤1) (hT : 0≤T)
    (hsize : R*U+((m:ℝ)+1)/2≤L)
    (hpl : ∀ i,2*L≤(n i:ℝ)*p) (hql : ∀ i,2*L≤(n i:ℝ)*q)
    (hpu : ∀ i,(n i:ℝ)*p≤S) (hqu : ∀ i,(n i:ℝ)*q≤S)
    (hvl : ∀ i,W≤(n i:ℝ)*p*q) (hvu : ∀ i,(n i:ℝ)*p*q≤U^2)
    (hgap : ((m:ℝ)+1)*(T+((m:ℝ)+1)/2)^2<R^2*W)
    (t : Fin (m+1) → ℝ) (ht : ∀ i,|t i|≤B) :
    let P := conservedCountLaw n K
    let score := fun k : FeasibleCounts n K => countScore n p t k.val
    let f := centeredJitterDensity freeCountEmbedding (tiltedLaw P score) (fun i => (n i.castSucc:ℝ)*p)
    let g := gaussianTiltWeight (blockVariances n p q) t
    let E := uniformTiltError m (∑ i,n i) L S R U W B ell T (conditioningMass n K p q)
    |tiltNormalizer P score-(∫ x,g x)|≤E ∧
    (∫ x,|f x-g x/(∫ y,g y)|)/2≤E := by
  have h := conserved_tilted_global_sharp n p q L S R U W B ell T hp hq hpq hK
    hL hS hR hU hW hB hell hsmall hT hsize hpl hql hpu hqu hvl hvu hgap t ht
  refine ⟨h.1,h.2.trans ?_⟩
  have he : 0≤exp (windowLogError m L S R U W+((m:ℝ)+1)*B*(((m:ℝ)+1)/2))-1 := by
    apply sub_nonneg.mpr
    apply one_le_exp_iff.mpr
    dsimp [windowLogError]
    positivity
  have hM : 1≤exp (2*((m:ℝ)+1)*U^2*B^2+(m:ℝ)*log 2/2) := by
    apply one_le_exp_iff.mpr
    positivity
  have hh := mul_le_mul_of_nonneg_left hM he
  dsimp [practicalUniformTiltError,uniformTiltError]
  nlinarith

end
end OptimalQuadrature.LeCamBlock
