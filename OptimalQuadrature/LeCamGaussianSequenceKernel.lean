import OptimalQuadrature.LeCamGaussianSequenceEnergy
import OptimalQuadrature.LeCamEventProduct

/-! Explicit finite-coordinate observation and Gaussian noise reconstruction. -/
namespace OptimalQuadrature.LeCamLikelihood
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section

/-- Retain the observed coordinates and repay all others with fresh Gaussian
noise. The function and its kernel do not depend on the unknown mean. -/
def gaussianFill (I : Finset ℕ) (yz : (I → ℝ) × (ℕ → ℝ)) (i : ℕ) : ℝ :=
  if h : i∈I then yz.1 ⟨i,h⟩ else yz.2 i

theorem measurable_gaussianFill (I : Finset ℕ) : Measurable (gaussianFill I) := by
  apply measurable_pi_lambda
  intro i
  unfold gaussianFill
  split_ifs <;> fun_prop

def gaussianFillKernel (I : Finset ℕ) : Kernel (I → ℝ) (ℕ → ℝ) :=
  (Kernel.prod Kernel.id (Kernel.const _ (gaussianSequence 0))).map (gaussianFill I)

instance gaussianFillKernel_markov (I : Finset ℕ) : IsMarkovKernel (gaussianFillKernel I) := by
  unfold gaussianFillKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_gaussianFill I)

def truncateMean (I : Finset ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ := if i∈I then u i else 0

/-- The explicit kernel is product noise followed by coordinate assembly. -/
theorem gaussianFillKernel_bind (I : Finset ℕ) (P : Measure (I → ℝ)) :
    P.bind (gaussianFillKernel I)=(P.prod (gaussianSequence 0)).map (gaussianFill I) := by
  ext A hA
  rw [Measure.bind_apply hA (Kernel.measurable _).aemeasurable,
    Measure.map_apply (measurable_gaussianFill I) hA,
    Measure.prod_apply ((measurable_gaussianFill I) hA)]
  apply lintegral_congr
  intro y
  rw [gaussianFillKernel,Kernel.map_apply _ (measurable_gaussianFill I),
    Measure.map_apply (measurable_gaussianFill I) hA,
    Kernel.id_prod_apply' _ _ ((measurable_gaussianFill I) hA),Kernel.const_apply]

/-- Exact output law of the parameter-independent reconstruction kernel. -/
theorem gaussianFillKernel_exact (I : Finset ℕ) (u : ℕ → ℝ) :
    (Measure.pi (fun i : I => gaussianReal (u i) 1)).bind (gaussianFillKernel I)=
      gaussianSequence (truncateMean I u) := by
  rw [gaussianFillKernel_bind]
  apply Measure.eq_infinitePi
  intro S t ht
  have hpre : (gaussianFill I) ⁻¹' ((S : Set ℕ).pi t)=
      (Set.univ.pi (fun i : I => if (i:ℕ)∈S then t i else Set.univ)) ×ˢ
        ((S \ I : Finset ℕ) : Set ℕ).pi t := by
    ext yz
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,mem_prod,mem_univ,forall_true_left,
      Finset.mem_sdiff,gaussianFill]
    constructor
    · intro h
      constructor
      · intro i
        split_ifs with hi
        · simpa only [dif_pos i.property] using h i hi
        · trivial
      · intro i hi
        simpa only [dif_neg hi.2] using h i hi.1
    · rintro ⟨h1,h2⟩ i hi
      split_ifs with hI
      · simpa only [if_pos hi] using h1 ⟨i,hI⟩
      · exact h2 i ⟨hi,hI⟩
  rw [Measure.map_apply (measurable_gaussianFill I) (.pi S.countable_toSet (fun i _ => ht i)),
    hpre,Measure.prod_prod,Measure.pi_pi]
  change (∏ i : I,(gaussianReal (u i) 1) (if (i:ℕ)∈S then t i else Set.univ))*
    (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)) (((S \ I : Finset ℕ) : Set ℕ).pi t)=_
  rw [Measure.infinitePi_pi _ (fun i _ => ht i)]
  have hobs : (∏ i : I,(gaussianReal (u i) 1) (if (i:ℕ)∈S then t i else Set.univ))=
      ∏ i∈S∩I,(gaussianReal (u i) 1) (t i) := by
    simp only [apply_ite,measure_univ]
    rw [← Finset.prod_subtype I (fun _ => Iff.rfl)
      (fun i => if i∈S then (gaussianReal (u i) 1) (t i) else 1),Finset.prod_ite_mem,Finset.inter_comm]
  rw [hobs,← Finset.prod_inter_mul_prod_diff S I]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp [truncateMean,(Finset.mem_inter.mp hi).2]
  · apply Finset.prod_congr rfl
    intro i hi
    simp [truncateMean,(Finset.mem_sdiff.mp hi).2]

/-- Projection is exact, and reconstruction costs only discarded energy. -/
theorem gaussianSequence_randomizations (I : Finset ℕ) (u : ℕ → ℝ) (r : ℝ)
    (hr : 0<r) (htail : ∀ S : Finset ℕ,∑ i∈S \ I,(u i)^2≤r^2) :
    (gaussianSequence u).map I.restrict=Measure.pi (fun i : I => gaussianReal (u i) 1) ∧
    EventError ((Measure.pi (fun i : I => gaussianReal (u i) 1)).bind (gaussianFillKernel I))
      (gaussianSequence u) (r/2) := by
  refine ⟨gaussianSequence_finite_marginal u I,?_⟩
  rw [gaussianFillKernel_exact]
  apply EventError.symm
  apply gaussianSequence_eventError u (truncateMean I u) r hr
  intro S
  have he : (∑ i∈S,(u i-truncateMean I u i)^2)=∑ i∈S \ I,(u i)^2 := by
    unfold truncateMean
    simp only [sub_ite,sub_self,sub_zero,ite_pow,zero_pow (by decide : 2≠0)]
    have hi : ∀ i,(if i∈I then (0:ℝ) else (u i)^2)=(if i∉I then (u i)^2 else 0) := by
      intro i
      by_cases h : i∈I <;> simp [h]
    simp_rw [hi]
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [he]
  exact htail S

/-- An additional weighted energy controls reconstruction uniformly, even
when infinitely many coefficients are nonzero. -/
theorem gaussianSequence_spectral_randomizations (u : ℕ → ℝ) (R : ℝ) (hR : 0<R)
    (henergy : ∀ S : Finset ℕ,∑ i∈S,((i:ℝ)+1)^2*(u i)^2≤R^2) (N : ℕ) :
    EventError ((Measure.pi (fun i : Finset.range N => gaussianReal (u i) 1)).bind
      (gaussianFillKernel (Finset.range N))) (gaussianSequence u) (R/(2*((N:ℝ)+1))) := by
  have h := (gaussianSequence_randomizations (Finset.range N) u (R/((N:ℝ)+1))
    (by positivity) ?_).2
  · simpa only [div_div,mul_comm ((N:ℝ)+1) 2] using h
  intro S
  have hN : 0<((N:ℝ)+1)^2 := by positivity
  rw [div_pow]
  apply (le_div_iff₀ hN).mpr
  calc
    _ = ∑ i∈S \ Finset.range N,((N:ℝ)+1)^2*(u i)^2 := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
    _ ≤ ∑ i∈S \ Finset.range N,((i:ℝ)+1)^2*(u i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : N ≤ i := by simpa only [Finset.mem_range,not_lt] using (Finset.mem_sdiff.mp hi).2
      have hic : (N:ℝ)+1≤(i:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hin 1
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [show 0≤(N:ℝ) by positivity]
    _ ≤ R^2 := henergy _

/-- The explicit Gaussian filling operation is contractive. -/
theorem gaussianFillKernel_stability (I : Finset ℕ) {P Q : Measure (I → ℝ)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε : ℝ} (h : EventError P Q ε) :
    EventError (P.bind (gaussianFillKernel I)) (Q.bind (gaussianFillKernel I)) ε := by
  rw [gaussianFillKernel_bind,gaussianFillKernel_bind]
  exact (h.prod_right (gaussianSequence 0)).map (gaussianFill I) (measurable_gaussianFill I)

/-- A certified finite comparison lifts to the full Gaussian sequence with
only the discarded-energy cost. Its finite comparison premise remains explicit. -/
theorem finite_to_gaussianSequence (I : Finset ℕ) (P : Measure (I → ℝ))
    [IsProbabilityMeasure P] (u : ℕ → ℝ) (ε r : ℝ) (hr : 0<r)
    (hfinite : EventError P (Measure.pi (fun i : I => gaussianReal (u i) 1)) ε)
    (htail : ∀ S : Finset ℕ,∑ i∈S \ I,(u i)^2≤r^2) :
    EventError (P.bind (gaussianFillKernel I)) (gaussianSequence u) (ε+r/2) :=
  (gaussianFillKernel_stability I hfinite).trans (gaussianSequence_randomizations I u r hr htail).2

end
end OptimalQuadrature.LeCamLikelihood
