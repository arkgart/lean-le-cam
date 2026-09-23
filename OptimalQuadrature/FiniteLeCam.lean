import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Constructive comparison of finite statistical experiments

Every randomization below is an explicit stochastic matrix independent of the
parameter. Errors use TV = one half of the L1 distance. This module proves
finite decision transfer and composition; it assumes no Gaussian equivalence.
-/
namespace OptimalQuadrature.FiniteLeCam
open scoped BigOperators
noncomputable section

structure Law (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

variable {X Y Z Θ : Type*} [Fintype X] [Fintype Y] [Fintype Z]

@[ext] theorem Law.ext {p q : Law X} (h : ∀ x, p.mass x = q.mass x) : p = q := by
  cases p; cases q; simp_all
  exact funext h

structure Kernel (X Y : Type*) [Fintype X] [Fintype Y] where
  row : X → Law Y

def Kernel.apply (K : Kernel X Y) (p : Law X) : Law Y where
  mass y := ∑ x, p.mass x * (K.row x).mass y
  nonneg y := Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) ((K.row x).nonneg y)
  total := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Law.total, mul_one]
    exact p.total

def Kernel.comp (L : Kernel Y Z) (K : Kernel X Y) : Kernel X Z where
  row x := L.apply (K.row x)

theorem Kernel.apply_comp (L : Kernel Y Z) (K : Kernel X Y) (p : Law X) :
    (L.comp K).apply p = L.apply (K.apply p) := by
  ext z
  simp only [Kernel.apply, Kernel.comp]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

def tv (p q : Law X) : ℝ := (∑ x, |p.mass x - q.mass x|) / 2

theorem tv_nonneg (p q : Law X) : 0 ≤ tv p q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

@[simp] theorem tv_self (p : Law X) : tv p p = 0 := by simp [tv]

theorem tv_symm (p q : Law X) : tv p q = tv q p := by
  unfold tv
  simp_rw [abs_sub_comm]

theorem tv_triangle (p q r : Law X) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  rw [← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _ => abs_sub_le (p.mass x) (q.mass x) (r.mass x)) (by norm_num)

theorem tv_le_one (p q : Law X) : tv p q ≤ 1 := by
  have h : ∑ x, |p.mass x-q.mass x| ≤ 2 := calc
    _ ≤ ∑ x, (p.mass x+q.mass x) := Finset.sum_le_sum fun x _ => by
      exact abs_sub_le_iff.mpr ⟨by linarith [q.nonneg x], by linarith [p.nonneg x]⟩
    _ = 2 := by rw [Finset.sum_add_distrib, p.total, q.total]; norm_num
  unfold tv
  linarith

theorem tv_contract (K : Kernel X Y) (p q : Law X) :
    tv (K.apply p) (K.apply q) ≤ tv p q := by
  have h (y : Y) :
      |(K.apply p).mass y-(K.apply q).mass y| ≤
        ∑ x, |p.mass x-q.mass x| * (K.row x).mass y := by
    simp only [Kernel.apply, ← Finset.sum_sub_distrib, ← sub_mul]
    calc
      _ ≤ ∑ x, |(p.mass x-q.mass x) * (K.row x).mass y| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp_rw [abs_mul, abs_of_nonneg ((K.row _).nonneg _)]
  unfold tv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ y, ∑ x, |p.mass x-q.mass x| * (K.row x).mass y := Finset.sum_le_sum fun y _ => h y
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, Law.total, mul_one]

def mean (p : Law X) (f : X → ℝ) : ℝ := ∑ x, p.mass x * f x

theorem mean_kernel (K : Kernel X Y) (p : Law X) (f : Y → ℝ) :
    mean (K.apply p) f = mean p (fun x => mean (K.row x) f) := by
  unfold mean Kernel.apply
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem mean_nonneg (p : Law X) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ mean p f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (hf x)

theorem mean_le_one (p : Law X) {f : X → ℝ} (hf : ∀ x, f x ≤ 1) : mean p f ≤ 1 := by
  calc
    _ ≤ ∑ x, p.mass x * 1 := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) (p.nonneg x)
    _ = 1 := by simpa using p.total

/-- Sharp constant for losses in [0,1], not the looser full L1 bound. -/
theorem mean_sub_le_tv (p q : Law X) (f : X → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |mean p f-mean q f| ≤ tv p q := by
  have hz : ∑ x, (p.mass x-q.mass x) = 0 := by
    rw [Finset.sum_sub_distrib, p.total, q.total]; norm_num
  have he : mean p f-mean q f = ∑ x, (p.mass x-q.mass x)*(f x-1/2) := by
    have hc : (∑ x, (p.mass x-q.mass x)*(f x-1/2)) =
        (∑ x, (p.mass x-q.mass x)*f x) - (∑ x, (p.mass x-q.mass x))*(1/2) := by
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hc, hz]
    simp [mean, sub_mul, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ x, |(p.mass x-q.mass x)*(f x-1/2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |p.mass x-q.mass x| * (1/2) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [hf0 x], by linarith [hf1 x]⟩
    _ = tv p q := by rw [← Finset.sum_mul]; unfold tv; ring

abbrev Experiment (Θ X : Type*) [Fintype X] := Θ → Law X

/-- A parameter-independent map from P to Q with a uniform TV budget. -/
structure Randomization (P : Experiment Θ X) (Q : Experiment Θ Y) (ε : ℝ) where
  kernel : Kernel X Y
  error_nonneg : 0 ≤ ε
  bound : ∀ θ, tv (kernel.apply (P θ)) (Q θ) ≤ ε

def Randomization.trans {P : Experiment Θ X} {Q : Experiment Θ Y}
    {R : Experiment Θ Z} {ε δ : ℝ}
    (A : Randomization P Q ε) (B : Randomization Q R δ) : Randomization P R (ε+δ) where
  kernel := B.kernel.comp A.kernel
  error_nonneg := add_nonneg A.error_nonneg B.error_nonneg
  bound θ := by
    rw [Kernel.apply_comp]
    calc
      _ ≤ tv (B.kernel.apply (A.kernel.apply (P θ))) (B.kernel.apply (Q θ)) +
          tv (B.kernel.apply (Q θ)) (R θ) := tv_triangle _ _ _
      _ ≤ tv (A.kernel.apply (P θ)) (Q θ) + δ :=
        add_le_add (tv_contract _ _ _) (B.bound θ)
      _ ≤ ε+δ := add_le_add (A.bound θ) le_rfl

/-- Transfer any bounded conditional loss, including a randomized rule's loss. -/
theorem Randomization.risk_transfer {P : Experiment Θ X} {Q : Experiment Θ Y}
    {ε : ℝ} (A : Randomization P Q ε) (loss : Θ → Y → ℝ)
    (h0 : ∀ θ y, 0 ≤ loss θ y) (h1 : ∀ θ y, loss θ y ≤ 1) (θ : Θ) :
    |mean (P θ) (fun x => mean (A.kernel.row x) (loss θ)) - mean (Q θ) (loss θ)| ≤ ε := by
  rw [← mean_kernel]
  exact (mean_sub_le_tv _ _ _ (h0 θ) (h1 θ)).trans (A.bound θ)

structure Equivalence (P : Experiment Θ X) (Q : Experiment Θ Y) (ε : ℝ) where
  forward : Randomization P Q ε
  backward : Randomization Q P ε

def Equivalence.symm {P : Experiment Θ X} {Q : Experiment Θ Y} {ε : ℝ}
    (E : Equivalence P Q ε) : Equivalence Q P ε := ⟨E.backward,E.forward⟩

def Equivalence.trans {P : Experiment Θ X} {Q : Experiment Θ Y}
    {R : Experiment Θ Z} {ε δ : ℝ}
    (E : Equivalence P Q ε) (F : Equivalence Q R δ) : Equivalence P R (ε+δ) where
  forward := E.forward.trans F.forward
  backward := by simpa [add_comm] using F.backward.trans E.backward

end
end OptimalQuadrature.FiniteLeCam
