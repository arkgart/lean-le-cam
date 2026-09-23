import OptimalQuadrature.LeCamCoupling
import OptimalQuadrature.LeCamSufficiency

/-! Actual conditional reconstruction kernels from a full-support reference
law. These are parameter-independent; conditional dependence certificates can
bound their reconstruction error rather than supply the kernel as a hypothesis. -/
namespace OptimalQuadrature.FiniteLeCam
open scoped BigOperators
noncomputable section
variable {X Y Θ : Type*} [Fintype X] [Fintype Y] [Fintype Θ]

theorem PositiveCoupling.forward_reference {p : Law X} {q : Law Y}
    (C : PositiveCoupling p q) : C.forward.apply p = q := by
  ext y
  change (∑ x, p.mass x*(C.mass x y/p.mass x)) = q.mass y
  simp_rw [mul_div_cancel₀ _ (ne_of_gt (C.positive_left _))]
  exact C.second y

theorem push_positive (p : Law X) (hp : ∀ x, 0 < p.mass x)
    (f : X → Y) (hf : Function.Surjective f) (y : Y) :
    0 < ((Kernel.deterministic f).apply p).mass y := by
  classical
  obtain ⟨x,hx⟩ := hf y
  apply lt_of_lt_of_le (hp x)
  have h := Finset.single_le_sum (fun i _ =>
    mul_nonneg (p.nonneg i) (((Kernel.deterministic f).row i).nonneg y)) (Finset.mem_univ x)
  simpa [Kernel.apply,Kernel.deterministic,Law.point,hx] using h

def statisticCoupling (p : Law X) (hp : ∀ x, 0 < p.mass x)
    (f : X → Y) (hf : Function.Surjective f) :
    PositiveCoupling p ((Kernel.deterministic f).apply p) := by
  classical
  exact {
    mass := fun x y => if f x=y then p.mass x else 0
    nonneg := fun x y => by split_ifs; exact p.nonneg x; exact le_rfl
    first := fun x => by simp
    second := fun y => by simp [Kernel.apply,Kernel.deterministic,Law.point,eq_comm]
    positive_left := hp
    positive_right := push_positive p hp f hf }

def referenceReconstruction (p : Law X) (hp : ∀ x, 0 < p.mass x)
    (f : X → Y) (hf : Function.Surjective f) : Kernel Y X :=
  (statisticCoupling p hp f hf).flip.forward

/-- Explicit conditional law: retain the reference mass inside the observed
fiber and normalize by that fiber's mass. -/
theorem referenceReconstruction_mass [DecidableEq Y] (p : Law X) (hp : ∀ x, 0 < p.mass x)
    (f : X → Y) (hf : Function.Surjective f) (y : Y) (x : X) :
    ((referenceReconstruction p hp f hf).row y).mass x =
      if f x=y then p.mass x/((Kernel.deterministic f).apply p).mass y else 0 := by
  classical
  simp only [referenceReconstruction,PositiveCoupling.forward,PositiveCoupling.flip,statisticCoupling]
  split_ifs <;> simp

theorem referenceReconstruction_baseline (p : Law X) (hp : ∀ x, 0 < p.mass x)
    (f : X → Y) (hf : Function.Surjective f) :
    (referenceReconstruction p hp f hf).apply ((Kernel.deterministic f).apply p) = p :=
  (statisticCoupling p hp f hf).flip.forward_reference

def reconstructionKernel (p : Law X) (hp : ∀ x, 0 < p.mass x)
    (f : X → Y) (hf : Function.Surjective f) : Kernel X X :=
  (referenceReconstruction p hp f hf).comp (Kernel.deterministic f)

theorem reconstructionKernel_baseline (p : Law X) (hp : ∀ x, 0 < p.mass x)
    (f : X → Y) (hf : Function.Surjective f) :
    (reconstructionKernel p hp f hf).apply p = p := by
  rw [reconstructionKernel,Kernel.apply_comp,referenceReconstruction_baseline]

/-- The reconstructed law has the experiment's observed quotient marginal
and the reference conditional distribution within each quotient fiber. -/
theorem reconstructionKernel_apply_mass (p : Law X) (hp : ∀ x, 0 < p.mass x)
    (f : X → Y) (hf : Function.Surjective f) (q : Law X) (x : X) :
    ((reconstructionKernel p hp f hf).apply q).mass x =
      ((Kernel.deterministic f).apply q).mass (f x)*
        (p.mass x/((Kernel.deterministic f).apply p).mass (f x)) := by
  classical
  rw [reconstructionKernel,Kernel.apply_comp]
  change (∑ y, ((Kernel.deterministic f).apply q).mass y *
    ((referenceReconstruction p hp f hf).row y).mass x) = _
  simp [referenceReconstruction_mass,mul_ite,eq_comm]

/-- A prior determines the reference law, and hence the reconstruction kernel,
once for the whole experiment. It is not changed after learning θ. -/
def priorReference (π : Law Θ) (P : Experiment Θ X) : Law X :=
  (Kernel.mk P).apply π

def reconstructionDefect (π : Law Θ) (P : Experiment Θ X) (K : Kernel X X)
    (θ : Θ) (x : X) : ℝ := π.mass θ*((P θ).mass x-(K.apply (P θ)).mass x)

theorem reconstructionDefect_row_zero (π : Law Θ) (P : Experiment Θ X) (K : Kernel X X)
    (θ : Θ) : ∑ x, reconstructionDefect π P K θ x = 0 := by
  simp [reconstructionDefect,← Finset.mul_sum,Finset.sum_sub_distrib,Law.total]

theorem reconstructionDefect_column_zero (π : Law Θ) (P : Experiment Θ X) (K : Kernel X X)
    (hK : K.apply (priorReference π P)=priorReference π P) (x : X) :
    ∑ θ, reconstructionDefect π P K θ x = 0 := by
  have he : (∑ θ, π.mass θ*(K.apply (P θ)).mass x) = (priorReference π P).mass x := by
    have hh := congrArg (fun q : Law X => q.mass x)
      (Kernel.apply_comp K (Kernel.mk P) π)
    change (∑ θ, π.mass θ*(K.apply (P θ)).mass x) = (K.apply (priorReference π P)).mass x at hh
    rw [hK] at hh
    exact hh
  simp only [reconstructionDefect,mul_sub,Finset.sum_sub_distrib]
  rw [he]
  simp [priorReference,Kernel.apply]

/-- A certified reconstruction error immediately yields both comparison maps:
the forward map is the statistic, the reverse map is the reference conditional. -/
def referenceQuotientApproximation (p : Law X) (hp : ∀ x, 0 < p.mass x)
    (f : X → Y) (hf : Function.Surjective f) (P : Experiment Θ X)
    (ε : ℝ) (hε : 0 ≤ ε)
    (herror : ∀ θ, tv ((reconstructionKernel p hp f hf).apply (P θ)) (P θ) ≤ ε) :
    Equivalence P (fun θ => (Kernel.deterministic f).apply (P θ)) ε where
  forward := ⟨Kernel.deterministic f,hε,fun θ => by simpa using hε⟩
  backward := ⟨referenceReconstruction p hp f hf,hε,fun θ => by
    simpa [reconstructionKernel,Kernel.apply_comp] using herror θ⟩

end
end OptimalQuadrature.FiniteLeCam
