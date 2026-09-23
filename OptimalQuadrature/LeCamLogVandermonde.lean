import OptimalQuadrature.LeCamDiscriminantDefect
import OptimalQuadrature.FiniteDiscriminantHessian

/-! Reconstruction certificates using actual circle log-Vandermonde curvature.
The weight is half the second derivative of -log of the squared chord length.
Collision-free circle configurations give an explicit lower bound 1/4. -/
namespace OptimalQuadrature.FiniteLeCam
open FiniteDiscriminantHessian
open scoped BigOperators
noncomputable section
variable {A X : Type*} [Fintype A] [Fintype X]

/-- The defect energy is the iterated Dirichlet energy of the two weighted
edge-difference operators. This identifies its normalization with OperatorCore. -/
theorem discriminantDefectEnergy_eq_iterated_dirichlet
    (u : A → A → ℝ) (v : X → X → ℝ) (d : A → X → ℝ) :
    discriminantDefectEnergy u v d =
      (∑ a, ∑ b, u a b*weightedGraphDirichletEnergy v
        (fun x => ((d a x-d b x : ℝ) : ℂ)))/2 := by
  have hn (a b : A) (x y : X) :
      Complex.normSq (((d a x-d b x : ℝ) : ℂ)-((d a y-d b y : ℝ) : ℂ)) =
        (mixedDifference d a b x y)^2 := by
    rw [← Complex.ofReal_sub,Complex.normSq_ofReal]
    unfold mixedDifference
    ring
  unfold discriminantDefectEnergy weightedGraphDirichletEnergy
  simp only [hn,mul_assoc,← Finset.mul_sum]
  simp only [div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
  ring

/-- For symmetric nonnegative metrics this is literally a sum of the existing
Hermitian graph-Laplacian quadratic forms, rather than a postulated norm. -/
theorem discriminantDefectEnergy_eq_laplacian_quadratic [DecidableEq X]
    (u : A → A → ℝ) (v : X → X → ℝ) (hv : RealSymmetricNonnegativeWeight v)
    (d : A → X → ℝ) :
    discriminantDefectEnergy u v d =
      (∑ a, ∑ b, u a b*(quadraticForm (weightedGraphLaplacian v)
        (fun x => ((d a x-d b x : ℝ) : ℂ))).re)/2 := by
  simp_rw [weightedGraphLaplacian_quadraticForm_eq_energy hv,Complex.ofReal_re]
  exact discriminantDefectEnergy_eq_iterated_dirichlet u v d

def logVandermondeWeight {I : Type*} (θ : I → ℝ) (i j : I) : ℝ :=
  (1/2 : ℝ)*pairCollisionCurvature (θ i-θ j)

theorem logVandermondeWeight_eq_inverse_chord {I : Type*} (θ : I → ℝ) (i j : I) :
    logVandermondeWeight θ i j =
      (Complex.normSq (Complex.exp (θ i*Complex.I)-Complex.exp (θ j*Complex.I)))⁻¹ := by
  rw [logVandermondeWeight,half_pairCollisionCurvature_eq_inv_unitChordSq,
    unitChordSq_sub_eq_normSq_exp_sub_exp]

theorem logVandermondeWeight_ge_quarter {I : Type*} (θ : I → ℝ) (i j : I)
    (h : Complex.exp (θ i*Complex.I) ≠ Complex.exp (θ j*Complex.I)) :
    (1/4 : ℝ) ≤ logVandermondeWeight θ i j := by
  have hp : 0 < unitChordSq (θ i-θ j) := by
    rw [unitChordSq_sub_eq_normSq_exp_sub_exp]
    exact Complex.normSq_pos.mpr (sub_ne_zero.mpr h)
  have hu : unitChordSq (θ i-θ j) ≤ 4 := by
    unfold unitChordSq
    linarith [Real.neg_one_le_cos (θ i-θ j)]
  rw [logVandermondeWeight,half_pairCollisionCurvature_eq_inv_unitChordSq,inv_eq_one_div]
  exact (le_div_iff₀ hp).mpr (by linarith)

/-- The two log-Vandermonde Hessians control the full doubly centered defect. -/
theorem logVandermonde_energy_gap (θ : A → ℝ) (φ : X → ℝ)
    (hθ : Function.Injective (fun a => Complex.exp (θ a*Complex.I)))
    (hφ : Function.Injective (fun x => Complex.exp (φ x*Complex.I)))
    (d : A → X → ℝ) (hr : ∀ a, ∑ x, d a x=0) (hc : ∀ x, ∑ a, d a x=0) :
    ((Fintype.card A : ℝ)*(Fintype.card X : ℝ)/16)*(∑ a, ∑ x, (d a x)^2) ≤
      discriminantDefectEnergy (logVandermondeWeight θ) (logVandermondeWeight φ) d := by
  have hb := discriminant_energy_coercive (logVandermondeWeight θ) (logVandermondeWeight φ)
    d (1/4) (1/4) (by norm_num) (by norm_num)
    (fun a b hab => logVandermondeWeight_ge_quarter θ a b (fun he => hab (hθ he)))
    (fun x y hxy => logVandermondeWeight_ge_quarter φ x y (fun he => hxy (hφ he))) hr hc
  convert hb using 1
  ring

/-- A finite sum using the actual log-Vandermonde weights certifies
both directions of comparison with the compressed experiment. -/
def referenceQuotient_of_logVandermonde {Y : Type*} [Fintype Y] [Nonempty X]
    (π : Law A) (P : Experiment A X) (hπ : ∀ a, 0 < π.mass a)
    (hp : ∀ x, 0 < (priorReference π P).mass x)
    (f : X → Y) (hf : Function.Surjective f)
    (θ : A → ℝ) (φ : X → ℝ)
    (hθ : Function.Injective (fun a => Complex.exp (θ a*Complex.I)))
    (hφ : Function.Injective (fun x => Complex.exp (φ x*Complex.I)))
    (ε : ℝ) (hε : 0 ≤ ε)
    (henergy : ∀ a, discriminantDefectEnergy (logVandermondeWeight θ) (logVandermondeWeight φ)
        (reconstructionDefect π P (reconstructionKernel (priorReference π P) hp f hf)) ≤
      (Fintype.card A : ℝ)/4*(π.mass a*ε)^2) :
    Equivalence P (fun a => (Kernel.deterministic f).apply (P a)) ε := by
  apply referenceQuotient_of_discriminant π P hπ hp f hf
    (logVandermondeWeight θ) (logVandermondeWeight φ) (1/4) (1/4) ε
    (by norm_num) (by norm_num) hε
    (fun a b hab => logVandermondeWeight_ge_quarter θ a b (fun he => hab (hθ he)))
    (fun x y hxy => logVandermondeWeight_ge_quarter φ x y (fun he => hxy (hφ he)))
  intro a
  convert henergy a using 1
  ring

end
end OptimalQuadrature.FiniteLeCam
