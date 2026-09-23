import OptimalQuadrature.LeCamTiltedSufficiency

/-! Exact refinement of a conserved block sample into singleton sites. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

def BlockSite (n : ι → ℕ) := Σ i,Fin (n i)
instance (n : ι → ℕ) : Fintype (BlockSite n) := inferInstanceAs (Fintype (Σ i,Fin (n i)))

theorem singletonSiteCard (p : Prop) [Decidable p] :
    (if p then ({0} : Finset (Fin 1)) else ∅).card=if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

def siteSplit {n : ι → ℕ} {K : ℕ} (x : BlockSample n K) :
    BlockSample (fun _ : BlockSite n => 1) K := by
  classical
  refine ⟨fun z => if z.2∈x.val z.1 then {0} else ∅,?_⟩
  change (∑ z : Σ i,Fin (n i),(if z.2∈x.val z.1 then ({0} : Finset (Fin 1)) else ∅).card)=K
  simp only [Fintype.sum_sigma,singletonSiteCard]
  simpa using x.property

def siteMerge {n : ι → ℕ} {K : ℕ} (x : BlockSample (fun _ : BlockSite n => 1) K) :
    BlockSample n K := by
  classical
  refine ⟨fun i => Finset.univ.filter (fun s => (0:Fin 1)∈x.val ⟨i,s⟩),?_⟩
  have he (z : BlockSite n) : (x.val z).card=if (0:Fin 1)∈x.val z then 1 else 0 := by
    have hset : x.val z=if (0:Fin 1)∈x.val z then {0} else ∅ := by
      ext a
      have ha : a=0 := Fin.eq_zero a
      subst a
      split_ifs <;> simp_all
    conv_lhs => rw [hset]
    rw [singletonSiteCard]
  have h := x.property
  change (∑ z : Σ i,Fin (n i),(x.val z).card)=K at h
  simp_rw [he] at h
  rw [Fintype.sum_sigma] at h
  simpa only [Finset.sum_boole] using h

def siteSplitEquiv (n : ι → ℕ) (K : ℕ) :
    BlockSample n K ≃ BlockSample (fun _ : BlockSite n => 1) K where
  toFun := siteSplit
  invFun := siteMerge
  left_inv x := by
    classical
    apply Subtype.ext
    funext i
    ext s
    by_cases h : s∈x.val i <;> simp [siteMerge,siteSplit,h]
  right_inv x := by
    classical
    apply Subtype.ext
    funext z
    ext a
    have ha : a=0 := Fin.eq_zero a
    subst a
    by_cases h : (0:Fin 1)∈x.val z <;> simp [siteMerge,siteSplit,h]

theorem blockSite_card (n : ι → ℕ) : Fintype.card (BlockSite n)=∑ i,n i := by
  change Fintype.card (Σ i,Fin (n i))=_
  simp only [Fintype.card_sigma,Fintype.card_fin]

theorem siteSplit_count {n : ι → ℕ} {K : ℕ} (x : BlockSample n K) (i : ι) :
    (∑ s : Fin (n i),blockCount (siteSplit x) ⟨i,s⟩)=blockCount x i := by
  classical
  simp [blockCount,siteSplit,singletonSiteCard]

theorem uniformBlockLaw_equiv {α β : Type*} [Fintype α] [Fintype β]
    (P : FiniteLeCam.Law α) (Q : FiniteLeCam.Law β)
    (hP : ∀ x,P.mass x=1/(Fintype.card α:ℝ))
    (hQ : ∀ y,Q.mass y=1/(Fintype.card β:ℝ)) (e : α ≃ β) (s : β → ℝ) :
    tiltNormalizer P (s ∘ e)=tiltNormalizer Q s := by
  unfold tiltNormalizer
  have hc := Fintype.card_congr e
  simp_rw [hP,hQ,hc]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- The genuine fine-site score, normalized by total Bernoulli variance. -/
def normalizedSiteScore (n : ι → ℕ) (p q : ℝ) (a : BlockSite n → ℝ) {K : ℕ}
    (x : BlockSample n K) : ℝ :=
  normalizedCountScore (fun _ : BlockSite n => 1) p q a (blockCount (siteSplit x))

theorem normalizedSiteScore_block (n : ι → ℕ) (p q : ℝ) (a : ι → ℝ) {K : ℕ}
    (x : BlockSample n K) :
    normalizedSiteScore n p q (fun z => a z.1) x=normalizedCountScore n p q a (blockCount x) := by
  unfold normalizedSiteScore normalizedCountScore countScore
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,blockSite_card,Nat.cast_one]
  change (∑ z : Σ i,Fin (n i), _)=_
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Nat.cast_sum,siteSplit_count]
  ring

theorem normalizedSiteScore_smul (n : ι → ℕ) (p q u : ℝ) (a : BlockSite n → ℝ) {K : ℕ}
    (x : BlockSample n K) :
    normalizedSiteScore n p q (fun z => u*a z) x=u*normalizedSiteScore n p q a x :=
  normalizedCountScore_smul _ _ _ _ _ _

theorem normalizedSiteScore_sub (n : ι → ℕ) (p q : ℝ) (a b : BlockSite n → ℝ) {K : ℕ}
    (x : BlockSample n K) :
    normalizedSiteScore n p q (fun z => a z-b z) x=
      normalizedSiteScore n p q a x-normalizedSiteScore n p q b x :=
  normalizedCountScore_sub _ _ _ _ _ _

theorem normalizedSiteScore_moment (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)]
    (hK0 : 0<K) (hKN : K<∑ i,n i)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p) (d : ℝ) (hd : 0<d) (hpqd : d≤p*q)
    (a : BlockSite n → ℝ) (A u : ℝ)
    (hA : 0≤A) (ha : ∀ i,|a i|≤A) (hu : |u|≤2) :
    tiltNormalizer (uniformBlockLaw n K) (fun x => u*normalizedSiteScore n p q a x)≤
      normalizedScoreBudget A d := by
  letI : Nonempty (BlockSample (fun _ : BlockSite n => 1) K) :=
    ⟨siteSplit (Classical.choice (inferInstance : Nonempty (BlockSample n K)))⟩
  have hN : (∑ _ : BlockSite n,1)=∑ i,n i := by simp [blockSite_card]
  have hm := normalizedCountScore_moment (fun _ : BlockSite n => 1) K hK0
    (by rwa [hN]) p q hp hq hpq (by rwa [hN]) d hd hpqd a A u hA ha hu
  unfold conservedCountLaw at hm
  rw [tiltNormalizer_deterministic] at hm
  have he := uniformBlockLaw_equiv (uniformBlockLaw n K) (uniformBlockLaw (fun _ : BlockSite n => 1) K)
    (uniformBlockLaw_mass n K) (uniformBlockLaw_mass _ K) (siteSplitEquiv n K)
    ((fun x : FeasibleCounts (fun _ : BlockSite n => 1) K => u*normalizedCountScore
      (fun _ : BlockSite n => 1) p q a x.val) ∘ countStatistic)
  exact he.trans_le hm

end
end OptimalQuadrature.LeCamBlock
