import OptimalQuadrature.FiniteLeCam

/-!
# Explicit bidirectional randomization from a finite coupling

The two maps are constructed from a single reference coupling, independent of
the parameter. The error is the integrated discrepancy between likelihood
ratios. No approximation estimate is postulated inside the construction.
-/
namespace OptimalQuadrature.FiniteLeCam
open scoped BigOperators
noncomputable section
variable {X Y Θ : Type*} [Fintype X] [Fintype Y]

structure PositiveCoupling (p : Law X) (q : Law Y) where
  mass : X → Y → ℝ
  nonneg : ∀ x y, 0 ≤ mass x y
  first : ∀ x, ∑ y, mass x y = p.mass x
  second : ∀ y, ∑ x, mass x y = q.mass y
  positive_left : ∀ x, 0 < p.mass x
  positive_right : ∀ y, 0 < q.mass y

def PositiveCoupling.forward {p : Law X} {q : Law Y}
    (C : PositiveCoupling p q) : Kernel X Y where
  row x := {
    mass := fun y => C.mass x y / p.mass x
    nonneg := fun y => div_nonneg (C.nonneg x y) (p.nonneg x)
    total := by rw [← Finset.sum_div, C.first]; exact div_self (ne_of_gt (C.positive_left x)) }

def PositiveCoupling.flip {p : Law X} {q : Law Y}
    (C : PositiveCoupling p q) : PositiveCoupling q p where
  mass y x := C.mass x y
  nonneg y x := C.nonneg x y
  first := C.second
  second := C.first
  positive_left := C.positive_right
  positive_right := C.positive_left

def PositiveCoupling.discrepancy {p : Law X} {q : Law Y}
    (C : PositiveCoupling p q) (p' : Law X) (q' : Law Y) : ℝ :=
  (∑ x, ∑ y, C.mass x y * |p'.mass x / p.mass x - q'.mass y / q.mass y|) / 2

theorem PositiveCoupling.discrepancy_nonneg {p : Law X} {q : Law Y}
    (C : PositiveCoupling p q) (p' : Law X) (q' : Law Y) :
    0 ≤ C.discrepancy p' q' := by
  apply div_nonneg _ (by norm_num)
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (C.nonneg x y) (abs_nonneg _)

theorem PositiveCoupling.discrepancy_flip {p : Law X} {q : Law Y}
    (C : PositiveCoupling p q) (p' : Law X) (q' : Law Y) :
    C.flip.discrepancy q' p' = C.discrepancy p' q' := by
  unfold discrepancy flip
  rw [Finset.sum_comm]
  simp_rw [abs_sub_comm]

theorem PositiveCoupling.forward_error {p : Law X} {q : Law Y}
    (C : PositiveCoupling p q) (p' : Law X) (q' : Law Y) :
    tv (C.forward.apply p') q' ≤ C.discrepancy p' q' := by
  have he (y : Y) : (C.forward.apply p').mass y-q'.mass y =
      ∑ x, C.mass x y * (p'.mass x / p.mass x-q'.mass y / q.mass y) := by
    simp only [Kernel.apply, PositiveCoupling.forward]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, C.second]
    have hq : q.mass y ≠ 0 := ne_of_gt (C.positive_right y)
    rw [mul_div_cancel₀ _ hq]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hb (y : Y) : |(C.forward.apply p').mass y-q'.mass y| ≤
      ∑ x, C.mass x y * |p'.mass x / p.mass x-q'.mass y / q.mass y| := by
    rw [he]
    calc
      _ ≤ ∑ x, |C.mass x y * (p'.mass x / p.mass x-q'.mass y / q.mass y)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp_rw [abs_mul, abs_of_nonneg (C.nonneg _ _)]
  unfold tv discrepancy
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ y, ∑ x, C.mass x y * |p'.mass x / p.mass x-q'.mass y / q.mass y| :=
      Finset.sum_le_sum fun y _ => hb y
    _ = _ := Finset.sum_comm

/-- Both kernels are explicitly constructed from C, not supplied as hypotheses.
The only approximation input is the displayed likelihood discrepancy bound. -/
def PositiveCoupling.equivalence {p : Law X} {q : Law Y}
    (C : PositiveCoupling p q) (P : Experiment Θ X) (Q : Experiment Θ Y)
    (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ θ, C.discrepancy (P θ) (Q θ) ≤ ε) :
    Equivalence P Q ε where
  forward := ⟨C.forward,hε,fun θ => (C.forward_error _ _).trans (h θ)⟩
  backward := ⟨C.flip.forward,hε,fun θ => by
    have he := C.flip.forward_error (Q θ) (P θ)
    rw [C.discrepancy_flip] at he
    exact he.trans (h θ)⟩

end
end OptimalQuadrature.FiniteLeCam
