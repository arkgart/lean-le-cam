import OptimalQuadrature.LeCamSufficiency
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Actual finite exponential experiments and conserved parameter directions

The laws here are normalized exponential probabilities, not arbitrary tables.
A constant score shift is invisible. On a conserved fiber this removes the
common log-odds direction exactly. Sufficient-score quotients admit the actual
uniform reconstruction kernels from LeCamSufficiency.
-/
namespace OptimalQuadrature.FiniteLeCam
open scoped BigOperators
noncomputable section
variable {X Y Θ ι : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype ι]

def partition (s : X → ℝ) : ℝ := ∑ x, Real.exp (s x)

theorem partition_pos (s : X → ℝ) : 0 < partition s := by
  exact Finset.sum_pos (fun x _ => Real.exp_pos (s x)) Finset.univ_nonempty

def exponentialLaw (s : X → ℝ) : Law X where
  mass x := Real.exp (s x) / partition s
  nonneg x := div_nonneg (Real.exp_pos _).le (partition_pos s).le
  total := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (partition_pos s))

theorem exponentialLaw_positive (s : X → ℝ) (x : X) :
    0 < (exponentialLaw s).mass x := div_pos (Real.exp_pos _) (partition_pos s)

omit [Nonempty X] in
theorem partition_add_const (s : X → ℝ) (c : ℝ) :
    partition (fun x => s x+c) = partition s * Real.exp c := by
  simp only [partition, Real.exp_add, Finset.sum_mul]

theorem exponentialLaw_add_const (s : X → ℝ) (c : ℝ) :
    exponentialLaw (fun x => s x+c) = exponentialLaw s := by
  ext x
  simp only [exponentialLaw, partition_add_const, Real.exp_add]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero c)

/-- Conservation removes the common coordinate coefficient for every u and scale.
Division is total in Lean; the identity itself remains true even at scale zero. -/
theorem conserved_common_shift (v : X → ι → ℝ) (K : ℝ)
    (hK : ∀ x, ∑ i, v x i = K) (g : ι → ℝ) (u c scale : ℝ) :
    exponentialLaw (fun x => u * (∑ i, (g i+c)*v x i) / scale) =
      exponentialLaw (fun x => u * (∑ i, g i*v x i) / scale) := by
  have hs : (fun x => u * (∑ i, (g i+c)*v x i) / scale) =
      (fun x => u * (∑ i, g i*v x i) / scale + u*c*K/scale) := by
    funext x
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hK]
    ring
  rw [hs]
  exact exponentialLaw_add_const _ _

omit [Fintype Y] in
/-- Equality of sufficient scores gives equality of the normalized masses. -/
theorem exponentialLaw_constant_on_fibers (f : X → Y) (s : Y → ℝ)
    (x x' : X) (h : f x=f x') :
    (exponentialLaw (s ∘ f)).mass x = (exponentialLaw (s ∘ f)).mass x' := by
  simp only [exponentialLaw, Function.comp_apply, h]

def exponentialQuotient (f : X → Y) (hf : Function.Surjective f) (s : Θ → Y → ℝ) :
    Equivalence (fun θ => exponentialLaw (s θ ∘ f))
      (fun θ => (Kernel.deterministic f).apply (exponentialLaw (s θ ∘ f))) 0 :=
  exactQuotient f hf _ (fun θ => exponentialLaw_constant_on_fibers f (s θ))

/-- Concrete four-state family, with a nonconstant parameter-dependent signal and
an ancillary binary coordinate. The same two-state reconstruction works for all θ. -/
def fourStateExperiment (θ : ℝ) : Law (Fin 2 × Fin 2) :=
  exponentialLaw (fun x => θ * (x.1 : ℝ))

def fourStateToTwo : Equivalence fourStateExperiment
    (fun θ => (Kernel.deterministic Prod.fst).apply (fourStateExperiment θ)) 0 := by
  exact exponentialQuotient (fun x : Fin 2 × Fin 2 => x.1)
    (fun s => ⟨(s,(0 : Fin 2)),rfl⟩) (fun θ (s : Fin 2) => θ*(s:ℝ))

theorem fourState_distance_zero : distance fourStateExperiment
    (fun θ => (Kernel.deterministic Prod.fst).apply (fourStateExperiment θ)) = 0 :=
  fourStateToTwo.distance_eq_zero

theorem exponential_log_likelihood (s t : X → ℝ) (x : X) :
    Real.log ((exponentialLaw s).mass x / (exponentialLaw t).mass x) =
      s x-t x-(Real.log (partition s)-Real.log (partition t)) := by
  rw [Real.log_div (ne_of_gt (exponentialLaw_positive s x))
    (ne_of_gt (exponentialLaw_positive t x))]
  simp only [exponentialLaw,
    Real.log_div (Real.exp_ne_zero _) (ne_of_gt (partition_pos _)), Real.log_exp]
  ring

/-- Actual fixed-count binary sample space. -/
def BinaryFiber (N K : ℕ) := {x : Fin N → Fin 2 // ∑ i, (x i : ℕ) = K}

instance (N K : ℕ) : Fintype (BinaryFiber N K) := by
  classical
  unfold BinaryFiber
  infer_instance

def binaryCoordinate {N K : ℕ} (x : BinaryFiber N K) (i : Fin N) : ℝ := (x.val i : ℕ)

theorem binaryCoordinate_total {N K : ℕ} (x : BinaryFiber N K) :
    ∑ i, binaryCoordinate x i = (K : ℝ) := by
  unfold binaryCoordinate
  exact_mod_cast x.property

def conservedBinaryExperiment (N K : ℕ) [Nonempty (BinaryFiber N K)]
    (scale : ℝ) (g : Fin N → ℝ) : Law (BinaryFiber N K) :=
  exponentialLaw (fun x => (∑ i, g i*binaryCoordinate x i)/scale)

theorem conservedBinaryExperiment_common_shift (N K : ℕ) [Nonempty (BinaryFiber N K)]
    (scale : ℝ) (g : Fin N → ℝ) (c : ℝ) :
    conservedBinaryExperiment N K scale (fun i => g i+c) =
      conservedBinaryExperiment N K scale g := by
  unfold conservedBinaryExperiment
  simpa using conserved_common_shift binaryCoordinate (K : ℝ)
    binaryCoordinate_total g 1 c scale

end
end OptimalQuadrature.FiniteLeCam
