import OptimalQuadrature.LeCamReferenceReconstruction

/-! A quantitative discriminant-HSIC certificate for reconstruction defects.
The defect is measured relative to the reconstructed joint law, not to an
independent coupling of the two observations. -/
namespace OptimalQuadrature.FiniteLeCam
open scoped BigOperators
noncomputable section
variable {A X : Type*} [Fintype A] [Fintype X]

def mixedDifference (d : A → X → ℝ) (a b : A) (x y : X) : ℝ :=
  d a x-d b x-d a y+d b y

/-- The edge-difference expression for the squared Hilbert-Schmidt energy with
graph-Laplacian metrics. The factor 1/4 counts both edge orientations twice. -/
def discriminantDefectEnergy (u : A → A → ℝ) (v : X → X → ℝ) (d : A → X → ℝ) : ℝ :=
  (∑ a, ∑ b, ∑ x, ∑ y, u a b*v x y*(mixedDifference d a b x y)^2)/4

theorem pair_variance_identity (f : X → ℝ) :
    (∑ x, ∑ y, (f x-f y)^2) =
      2*(Fintype.card X : ℝ)*(∑ x, (f x)^2)-2*(∑ x, f x)^2 := by
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem mixed_difference_sum (d : A → X → ℝ)
    (hr : ∀ a, ∑ x, d a x=0) (hc : ∀ x, ∑ a, d a x=0) :
    (∑ a, ∑ b, ∑ x, ∑ y, (mixedDifference d a b x y)^2) =
      4*(Fintype.card A : ℝ)*(Fintype.card X : ℝ)*(∑ a, ∑ x, (d a x)^2) := by
  have hrow (a b : A) : (∑ x, ∑ y, (mixedDifference d a b x y)^2) =
      2*(Fintype.card X : ℝ)*(∑ x, (d a x-d b x)^2) := by
    have h := pair_variance_identity (fun x => d a x-d b x)
    simp only [Finset.sum_sub_distrib,hr,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at h
    have he (x y : X) : mixedDifference d a b x y = (d a x-d b x)-(d a y-d b y) := by
      unfold mixedDifference
      ring
    simp_rw [he]
    exact h
  have hcol (x : X) : (∑ a, ∑ b, (d a x-d b x)^2) =
      2*(Fintype.card A : ℝ)*(∑ a, (d a x)^2) := by
    simpa [hc] using pair_variance_identity (fun a => d a x)
  simp_rw [hrow,← Finset.mul_sum]
  have hswap : (∑ a, ∑ b, ∑ x, (d a x-d b x)^2) =
      ∑ x, ∑ a, ∑ b, (d a x-d b x)^2 := by
    calc
      _ = ∑ a, ∑ x, ∑ b, (d a x-d b x)^2 := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  simp_rw [hcol,← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x a => (d a x)^2)]
  ring

theorem discriminant_energy_coercive (u : A → A → ℝ) (v : X → X → ℝ)
    (d : A → X → ℝ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hu : ∀ a b, a ≠ b → α ≤ u a b) (hv : ∀ x y, x ≠ y → β ≤ v x y)
    (hr : ∀ a, ∑ x, d a x=0) (hc : ∀ x, ∑ a, d a x=0) :
    α*β*(Fintype.card A : ℝ)*(Fintype.card X : ℝ)*(∑ a, ∑ x, (d a x)^2) ≤
      discriminantDefectEnergy u v d := by
  have hterm (a b : A) (x y : X) :
      α*β*(mixedDifference d a b x y)^2 ≤ u a b*v x y*(mixedDifference d a b x y)^2 := by
    by_cases hab : a=b
    · simp [mixedDifference,hab]
    by_cases hxy : x=y
    · simp [mixedDifference,hxy]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hu a b hab) (hv x y hxy) hβ (hα.trans (hu a b hab))) (sq_nonneg _)
  have hs : (∑ a, ∑ b, ∑ x, ∑ y, α*β*(mixedDifference d a b x y)^2) ≤
      (∑ a, ∑ b, ∑ x, ∑ y, u a b*v x y*(mixedDifference d a b x y)^2) := Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
    Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hterm a b x y))))
  simp_rw [← Finset.mul_sum] at hs
  rw [mixed_difference_sum d hr hc] at hs
  unfold discriminantDefectEnergy
  nlinarith

/-- A square-root-energy bound for every individual row. All constants are
explicit, so a growing alphabet or a small prior atom cannot be hidden. -/
theorem row_l1_sq_le_energy [Nonempty X]
    (u : A → A → ℝ) (v : X → X → ℝ) (d : A → X → ℝ)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hu : ∀ a b, a ≠ b → α ≤ u a b) (hv : ∀ x y, x ≠ y → β ≤ v x y)
    (hr : ∀ a, ∑ x, d a x=0) (hc : ∀ x, ∑ a, d a x=0) (a : A) :
    α*β*(Fintype.card A : ℝ)*(∑ x, |d a x|)^2 ≤ discriminantDefectEnergy u v d := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => |d a x|) (fun _ => (1 : ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sq_abs] at hcs
  rw [mul_comm (∑ x, (d a x)^2)] at hcs
  have hrow : (∑ x, (d a x)^2) ≤ ∑ b, ∑ x, (d b x)^2 :=
    Finset.single_le_sum (fun b _ => Finset.sum_nonneg (fun x _ => sq_nonneg _)) (Finset.mem_univ a)
  have hbase := discriminant_energy_coercive u v d α β hα.le hβ.le hu hv hr hc
  have hn : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcoef : 0 ≤ α*β*(Fintype.card A : ℝ) := by positivity
  have hcs' := mul_le_mul_of_nonneg_left hcs hcoef
  have hrow' := mul_le_mul_of_nonneg_left hrow
    (show 0 ≤ α*β*(Fintype.card A : ℝ)*(Fintype.card X : ℝ) by positivity)
  nlinarith

/-- The HSIC energy is applied to the prior-weighted reconstruction residual.
This implication proves the per-parameter TV bound used by the Le Cam engine. -/
theorem reconstruction_tv_le_of_discriminant [Nonempty X]
    (π : Law A) (P : Experiment A X) (K : Kernel X X)
    (hK : K.apply (priorReference π P)=priorReference π P)
    (u : A → A → ℝ) (v : X → X → ℝ) (α β ε : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 ≤ ε)
    (hu : ∀ a b, a ≠ b → α ≤ u a b) (hv : ∀ x y, x ≠ y → β ≤ v x y)
    (a : A) (hπ : 0 < π.mass a)
    (henergy : discriminantDefectEnergy u v (reconstructionDefect π P K) ≤
      4*α*β*(Fintype.card A : ℝ)*(π.mass a*ε)^2) :
    tv (K.apply (P a)) (P a) ≤ ε := by
  have hb := row_l1_sq_le_energy u v (reconstructionDefect π P K) α β hα hβ hu hv
    (reconstructionDefect_row_zero π P K) (reconstructionDefect_column_zero π P K hK) a
  have hid : (∑ x, |reconstructionDefect π P K a x|) =
      π.mass a*(2*tv (K.apply (P a)) (P a)) := by
    simp only [reconstructionDefect,abs_mul,abs_of_pos hπ,← Finset.mul_sum,tv]
    simp_rw [abs_sub_comm]
    ring
  rw [hid] at hb
  have hn : 0 < (Fintype.card A : ℝ) := by
    haveI : Nonempty A := ⟨a⟩
    exact_mod_cast Fintype.card_pos
  have hc : 0 < α*β*(Fintype.card A : ℝ)*(π.mass a)^2 := by positivity
  have htv := tv_nonneg (K.apply (P a)) (P a)
  have hh : (α*β*(Fintype.card A : ℝ)*(π.mass a)^2) *
      (tv (K.apply (P a)) (P a))^2 ≤
      (α*β*(Fintype.card A : ℝ)*(π.mass a)^2) * ε^2 := by
    nlinarith only [hb.trans henergy]
  have hsq := (mul_le_mul_iff_right₀ hc).mp hh
  nlinarith

/-- An end-to-end quotient certificate: both Markov kernels are constructed
from the statistic and a reference prior; the discriminant bound supplies their
uniform error. The positive-prior factors are visible in the hypothesis. -/
def referenceQuotient_of_discriminant {Y : Type*} [Fintype Y] [Nonempty X]
    (π : Law A) (P : Experiment A X) (hπ : ∀ a, 0 < π.mass a)
    (hp : ∀ x, 0 < (priorReference π P).mass x)
    (f : X → Y) (hf : Function.Surjective f)
    (u : A → A → ℝ) (v : X → X → ℝ) (α β ε : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 ≤ ε)
    (hu : ∀ a b, a ≠ b → α ≤ u a b) (hv : ∀ x y, x ≠ y → β ≤ v x y)
    (henergy : ∀ a, discriminantDefectEnergy u v
        (reconstructionDefect π P (reconstructionKernel (priorReference π P) hp f hf)) ≤
      4*α*β*(Fintype.card A : ℝ)*(π.mass a*ε)^2) :
    Equivalence P (fun a => (Kernel.deterministic f).apply (P a)) ε :=
  referenceQuotientApproximation (priorReference π P) hp f hf P ε hε
    (fun a => reconstruction_tv_le_of_discriminant π P _
      (reconstructionKernel_baseline _ hp f hf) u v α β ε hα hβ hε hu hv a (hπ a) (henergy a))

/-- Sanity check: the fair independent binary coupling has zero independence
HSIC, yet its mean squared path discrepancy is 1/2. Independence HSIC cannot
be substituted for a strong-coupling error bound. -/
theorem independent_binary_hsic_does_not_control_displacement :
    discriminantDefectEnergy (fun _ _ : Fin 2 => (1 : ℝ))
      (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ _ => (1/4 : ℝ)-(1/2)*(1/2)) = 0 ∧
    (∑ a : Fin 2, ∑ x : Fin 2, (1/4 : ℝ)*((a : ℝ)-(x : ℝ))^2) = 1/2 := by
  norm_num [discriminantDefectEnergy,mixedDifference,Fin.sum_univ_two]

end
end OptimalQuadrature.FiniteLeCam
