import OptimalQuadrature.LeCamFiniteScoreStability

/-! A finite-sample likelihood certificate from three exact partition sums.
It applies directly to a conserved sampling law; there is no asymptotic or
Gaussian approximation in this bound. -/
namespace OptimalQuadrature.LeCamBlock
open Real
open scoped BigOperators
noncomputable section
variable {X : Type*} [Fintype X]

/-- Pearson's second moment bounds total variation in the half-L1 convention. -/
theorem tv_sq_le_pearson (P Q : FiniteLeCam.Law X) (hQ : ∀ x,0<Q.mass x) :
    (FiniteLeCam.tv P Q)^2 ≤ ((∑ x,(P.mass x)^2/Q.mass x)-1)/4 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (r := fun x => |P.mass x-Q.mass x|)
    (f := Q.mass) (g := fun x => (P.mass x-Q.mass x)^2/Q.mass x)
    (fun x _ => Q.nonneg x) (fun x _ => div_nonneg (sq_nonneg _) (Q.nonneg x))
    (fun x _ => by rw [sq_abs]; field_simp [(hQ x).ne'])
  have he : (∑ x,(P.mass x-Q.mass x)^2/Q.mass x) =
      (∑ x,(P.mass x)^2/Q.mass x)-1 := by
    have hx (x : X) : (P.mass x-Q.mass x)^2/Q.mass x =
        (P.mass x)^2/Q.mass x-2*P.mass x+Q.mass x := by
      field_simp [(hQ x).ne']; ring
    simp_rw [hx]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,P.total,Q.total]
    ring
  rw [Q.total,one_mul,he] at h
  unfold FiniteLeCam.tv
  nlinarith

/-- All three partition functions use the same actual reference law. In
particular, fixed-size conservation is retained rather than replaced by
independence. Choosing the better orientation can sharpen the certificate. -/
theorem tiltedLaw_tv_sq_le_partition (P : FiniteLeCam.Law X)
    (hP : ∀ x,0<P.mass x) (s t : X → ℝ) :
    (FiniteLeCam.tv (tiltedLaw P s) (tiltedLaw P t))^2 ≤
      (tiltNormalizer P t * tiltNormalizer P (fun x => 2*s x-t x) /
        (tiltNormalizer P s)^2-1)/4 := by
  have hZ := tiltNormalizer_pos P s
  have hW := tiltNormalizer_pos P t
  have hx (x : X) : ((tiltedLaw P s).mass x)^2/(tiltedLaw P t).mass x =
      (tiltNormalizer P t/(tiltNormalizer P s)^2)*
        (P.mass x*exp (2*s x-t x)) := by
    change (P.mass x*exp (s x)/tiltNormalizer P s)^2 /
      (P.mass x*exp (t x)/tiltNormalizer P t) = _
    rw [exp_sub,show 2*s x=s x+s x by ring,exp_add]
    field_simp [(hP x).ne',hZ.ne',hW.ne',(exp_pos (t x)).ne']
  have h := tv_sq_le_pearson (tiltedLaw P s) (tiltedLaw P t)
    (fun x => div_pos (mul_pos (hP x) (exp_pos _)) hW)
  simp_rw [hx] at h
  rw [← Finset.mul_sum] at h
  convert h using 1
  unfold tiltNormalizer
  ring

/-- A square-root-free certificate: interval arithmetic only has to verify a
partition-sum ratio, with no subtraction of nearly equal probability masses. -/
theorem tiltedLaw_tv_le_of_partition (P : FiniteLeCam.Law X)
    (hP : ∀ x,0<P.mass x) (s t : X → ℝ) (ε : ℝ) (hε : 0≤ε)
    (hcert : tiltNormalizer P t * tiltNormalizer P (fun x => 2*s x-t x) ≤
      (1+4*ε^2)*(tiltNormalizer P s)^2) :
    FiniteLeCam.tv (tiltedLaw P s) (tiltedLaw P t) ≤ ε := by
  have hz : 0<(tiltNormalizer P s)^2 := sq_pos_of_pos (tiltNormalizer_pos P s)
  have hr := (div_le_iff₀ hz).mpr hcert
  have ht := tiltedLaw_tv_sq_le_partition P hP s t
  nlinarith [FiniteLeCam.tv_nonneg (tiltedLaw P s) (tiltedLaw P t)]

/-- Partition sum of product weights with exactly `K` occupied sites. -/
def subsetPartition {α : Type*} (sites : Finset α) (K : ℕ) (w : α → ℝ) : ℝ :=
  ∑ I ∈ sites.powersetCard K, ∏ i ∈ I,w i

/-- The exact dynamic-programming recurrence, retaining fixed-count conservation. -/
theorem subsetPartition_insert {α : Type*} [DecidableEq α] (sites : Finset α)
    (x : α) (hx : x∉sites) (K : ℕ) (w : α → ℝ) :
    subsetPartition (insert x sites) (K+1) w =
      subsetPartition sites (K+1) w+w x*subsetPartition sites K w := by
  classical
  have hnot (I : Finset α) (hI : I⊆sites) : x∉I := fun h => hx (hI h)
  have hd : Disjoint (sites.powersetCard (K+1))
      ((sites.powersetCard K).image (insert x)) := by
    apply Finset.disjoint_left.mpr
    intro I hI hh
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hh
    exact hx ((Finset.mem_powersetCard.mp hI).1 (Finset.mem_insert_self x J))
  unfold subsetPartition
  rw [Finset.powersetCard_succ_insert hx,Finset.sum_union hd]
  congr 1
  rw [Finset.sum_image]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    exact Finset.prod_insert (hnot I (Finset.mem_powersetCard.mp hI).1)
  · intro I hI J hJ he
    have hi := hnot I (Finset.mem_powersetCard.mp hI).1
    have hj := hnot J (Finset.mem_powersetCard.mp hJ).1
    simpa [hi,hj] using congrArg (Finset.erase · x) he

@[simp] theorem subsetPartition_zero {α : Type*} (sites : Finset α) (w : α → ℝ) :
    subsetPartition sites 0 w=1 := by simp [subsetPartition]

@[simp] theorem subsetPartition_empty_succ {α : Type*} (K : ℕ) (w : α → ℝ) :
    subsetPartition ∅ (K+1) w=0 := by
  classical
  have h : (∅ : Finset α).powersetCard (K+1)=∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  simp [subsetPartition,h]

/-- Product weights are precisely exponential linear scores on subsets. -/
theorem subsetPartition_exp {α : Type*} (sites : Finset α) (K : ℕ) (a : α → ℝ) :
    subsetPartition sites K (fun i => exp (a i)) =
      ∑ I ∈ sites.powersetCard K,exp (∑ i ∈ I,a i) := by
  unfold subsetPartition
  apply Finset.sum_congr rfl
  intro I _
  exact (exp_sum I a).symm

/-- The same practical certificate expressed with unnormalized finite sums. -/
theorem exponentialLaw_tv_le_of_partition [Nonempty X] (s t : X → ℝ)
    (ε : ℝ) (hε : 0≤ε)
    (hcert : FiniteLeCam.partition t * FiniteLeCam.partition (fun x => 2*s x-t x) ≤
      (1+4*ε^2)*(FiniteLeCam.partition s)^2) :
    FiniteLeCam.tv (FiniteLeCam.exponentialLaw s) (FiniteLeCam.exponentialLaw t) ≤ ε := by
  let P := FiniteLeCam.exponentialLaw (fun _ : X => 0)
  have hp (x : X) : P.mass x=1/(Fintype.card X:ℝ) := by
    simp [P,FiniteLeCam.exponentialLaw,FiniteLeCam.partition]
  have hn (a : X → ℝ) : tiltNormalizer P a=FiniteLeCam.partition a/(Fintype.card X:ℝ) := by
    simp only [tiltNormalizer,hp,one_div,← Finset.mul_sum,FiniteLeCam.partition]
    ring
  have hc : (0:ℝ)<Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hl (a : X → ℝ) : tiltedLaw P a=FiniteLeCam.exponentialLaw a := by
    ext x
    change P.mass x*exp (a x)/tiltNormalizer P a = _
    rw [hp,hn]
    change _=exp (a x)/FiniteLeCam.partition a
    field_simp
  rw [← hl s,← hl t]
  apply tiltedLaw_tv_le_of_partition P (fun x => FiniteLeCam.exponentialLaw_positive _ x) s t ε hε
  simp only [hn]
  have hh := div_le_div_of_nonneg_right hcert (sq_nonneg (Fintype.card X:ℝ))
  convert hh using 1 <;> ring

/-- Finite partition sums control the actual fixed-occupancy subset laws.
No independence approximation or local-limit hypothesis appears. -/
theorem subset_likelihood_certificate {α : Type*} (sites : Finset α) (K : ℕ)
    [Nonempty {I : Finset α // I∈sites.powersetCard K}]
    (a b : α → ℝ) (ε : ℝ) (hε : 0≤ε)
    (hcert : subsetPartition sites K (fun i => exp (b i)) *
      subsetPartition sites K (fun i => exp (2*a i-b i)) ≤
      (1+4*ε^2)*(subsetPartition sites K (fun i => exp (a i)))^2) :
    FiniteLeCam.tv
      (FiniteLeCam.exponentialLaw (fun I : {I : Finset α // I∈sites.powersetCard K} => ∑ i ∈ I.val,a i))
      (FiniteLeCam.exponentialLaw (fun I : {I : Finset α // I∈sites.powersetCard K} => ∑ i ∈ I.val,b i)) ≤ ε := by
  classical
  apply exponentialLaw_tv_le_of_partition _ _ ε hε
  have hs (c : α → ℝ) :
      FiniteLeCam.partition (fun I : {I : Finset α // I∈sites.powersetCard K} => ∑ i ∈ I.val,c i) =
      subsetPartition sites K (fun i => exp (c i)) := by
    rw [subsetPartition_exp]
    exact Finset.sum_coe_sort (sites.powersetCard K) (fun I => exp (∑ i ∈ I,c i))
  have he : (fun I : {I : Finset α // I∈sites.powersetCard K} =>
      2*(∑ i ∈ I.val,a i)-(∑ i ∈ I.val,b i)) =
      (fun I => ∑ i ∈ I.val,(2*a i-b i)) := by
    funext I
    rw [Finset.sum_sub_distrib,Finset.mul_sum]
  rw [he,hs,hs,hs]
  exact hcert

end
end OptimalQuadrature.LeCamBlock
