import OptimalQuadrature.ConservedLeCamExperiment

/-! A proved finite approximation estimate for normalized exponential laws.
Uniform score error supplies an explicit TV budget; normalization is included.
This is useful for finite numerical approximations, not a Gaussian limit theorem. -/
namespace OptimalQuadrature.FiniteLeCam
open scoped BigOperators
noncomputable section
variable {X Θ : Type*} [Fintype X] [Nonempty X]

theorem exponentialLaw_mass_le (s t : X → ℝ) (δ : ℝ)
    (h : ∀ x, |s x-t x| ≤ δ) (x : X) :
    (exponentialLaw s).mass x ≤ Real.exp (2*δ) * (exponentialLaw t).mass x := by
  have hu (y : X) : Real.exp (s y) ≤ Real.exp δ * Real.exp (t y) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp (h y)).2]
  have hv : partition t ≤ Real.exp δ * partition s := by
    unfold partition
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp (h y)).1]
  change Real.exp (s x)/partition s ≤ Real.exp (2*δ)*(Real.exp (t x)/partition t)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (partition_pos s) (partition_pos t)).mpr
  calc
    _ ≤ (Real.exp δ * Real.exp (t x)) * (Real.exp δ * partition s) :=
      mul_le_mul (hu x) hv (partition_pos t).le (by positivity)
    _ = _ := by rw [show 2*δ=δ+δ by ring, Real.exp_add]; ring

theorem tv_exponentialLaw_le (s t : X → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ x, |s x-t x| ≤ δ) :
    tv (exponentialLaw s) (exponentialLaw t) ≤ Real.exp (2*δ)-1 := by
  have hc : 0 ≤ Real.exp (2*δ)-1 := by
    have he : Real.exp 0 ≤ Real.exp (2*δ) := Real.exp_le_exp.mpr (by positivity)
    simpa using sub_nonneg.mpr he
  have hst := exponentialLaw_mass_le s t δ h
  have hts := exponentialLaw_mass_le t s δ (fun x => by simpa [abs_sub_comm] using h x)
  let p := exponentialLaw s
  let q := exponentialLaw t
  let c := Real.exp (2*δ)-1
  have hpq (x : X) : |p.mass x-q.mass x| ≤ c*(p.mass x+q.mass x) := by
    apply abs_le.mpr
    constructor
    · have hh := hts x
      have hn : 0 ≤ c*q.mass x := mul_nonneg hc (q.nonneg x)
      dsimp [p,q,c] at *
      nlinarith
    · have hh := hst x
      have hn : 0 ≤ c*p.mass x := mul_nonneg hc (p.nonneg x)
      dsimp [p,q,c] at *
      nlinarith
  have hs : (∑ x, |p.mass x-q.mass x|) ≤ 2*c := calc
    _ ≤ ∑ x, c*(p.mass x+q.mass x) := Finset.sum_le_sum fun x _ => hpq x
    _ = 2*c := by rw [← Finset.mul_sum, Finset.sum_add_distrib, p.total,q.total]; ring
  change (∑ x, |p.mass x-q.mass x|)/2 ≤ c
  linarith

/-- Identity maps in both directions, with a proved error derived from scores. -/
def exponentialApproximation (s t : Θ → X → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ θ x, |s θ x-t θ x| ≤ δ) :
    Equivalence (fun θ => exponentialLaw (s θ)) (fun θ => exponentialLaw (t θ))
      (Real.exp (2*δ)-1) := by
  have he : 0 ≤ Real.exp (2*δ)-1 := by
    have hh : Real.exp 0 ≤ Real.exp (2*δ) := Real.exp_le_exp.mpr (by positivity)
    simpa using sub_nonneg.mpr hh
  refine ⟨⟨Kernel.deterministic id,he,?_⟩,⟨Kernel.deterministic id,he,?_⟩⟩
  · intro θ
    rw [Kernel.apply_id]
    exact tv_exponentialLaw_le _ _ δ hδ (h θ)
  · intro θ
    rw [Kernel.apply_id, tv_symm]
    exact tv_exponentialLaw_le _ _ δ hδ (h θ)

end
end OptimalQuadrature.FiniteLeCam
