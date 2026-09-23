import OptimalQuadrature.FiniteLeCam

/-! Actual deficiency distance, and explicit exact randomization for finite sufficient statistics. -/
namespace OptimalQuadrature.FiniteLeCam
open scoped BigOperators
noncomputable section
variable {X Y Θ : Type*} [Fintype X] [Fintype Y]

def Law.point (x : X) : Law X := by
  classical
  exact ⟨fun y => if y=x then 1 else 0,fun y => by dsimp; split_ifs <;> norm_num,by simp⟩

def Kernel.deterministic (f : X → Y) : Kernel X Y := ⟨fun x => Law.point (f x)⟩

def Kernel.constant (q : Law Y) : Kernel X Y := ⟨fun _ => q⟩

@[simp] theorem Kernel.apply_constant (q : Law Y) (p : Law X) :
    (Kernel.constant q).apply p = q := by
  ext y
  simp only [Kernel.apply, Kernel.constant]
  rw [← Finset.sum_mul, p.total, one_mul]

@[simp] theorem Kernel.apply_id (p : Law X) :
    (Kernel.deterministic id).apply p = p := by
  classical
  ext x
  simp [Kernel.apply, Kernel.deterministic, Law.point]

def Randomization.identity (P : Experiment Θ X) : Randomization P P 0 :=
  ⟨Kernel.deterministic id,le_rfl,fun θ => by simp⟩

def deficiency (P : Experiment Θ X) (Q : Experiment Θ Y) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ Nonempty (Randomization P Q ε)}

theorem deficiency_le {P : Experiment Θ X} {Q : Experiment Θ Y} {ε : ℝ}
    (A : Randomization P Q ε) : deficiency P Q ≤ ε := by
  apply csInf_le
  · exact ⟨0,fun _ h => h.1⟩
  · exact ⟨A.error_nonneg,⟨A⟩⟩

theorem deficiency_nonneg [Nonempty Y] (P : Experiment Θ X) (Q : Experiment Θ Y) :
    0 ≤ deficiency P Q := by
  apply le_csInf
  · refine ⟨1,by norm_num,?_⟩
    exact ⟨⟨Kernel.constant (Law.point (Classical.choice ‹Nonempty Y›)),by norm_num,
      fun θ => tv_le_one _ _⟩⟩
  · exact fun _ h => h.1

def distance (P : Experiment Θ X) (Q : Experiment Θ Y) : ℝ :=
  max (deficiency P Q) (deficiency Q P)

theorem Equivalence.distance_le {P : Experiment Θ X} {Q : Experiment Θ Y}
    {ε : ℝ} (E : Equivalence P Q ε) : distance P Q ≤ ε :=
  max_le (deficiency_le E.forward) (deficiency_le E.backward)

theorem Equivalence.distance_eq_zero [Nonempty X] [Nonempty Y]
    {P : Experiment Θ X} {Q : Experiment Θ Y} (E : Equivalence P Q 0) :
    distance P Q = 0 := by
  apply le_antisymm E.distance_le
  exact (deficiency_nonneg P Q).trans (le_max_left _ _)

def fiberCount (f : X → Y) (y : Y) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => f x=y).card

omit [Fintype Y] in
theorem fiberCount_pos (f : X → Y) (hf : Function.Surjective f) (y : Y) :
    0 < fiberCount f y := by
  classical
  obtain ⟨x,hx⟩ := hf y
  exact Finset.card_pos.mpr ⟨x,by simpa using hx⟩

def Kernel.uniformFiber (f : X → Y) (hf : Function.Surjective f) : Kernel Y X := by
  classical
  exact ⟨fun y => {
    mass := fun x => if f x=y then 1/(fiberCount f y : ℝ) else 0
    nonneg := fun x => by split_ifs <;> positivity
    total := by
      simp only [← Finset.sum_filter]
      rw [Finset.sum_const]
      simp only [nsmul_eq_mul]
      change (fiberCount f y : ℝ) * (1/(fiberCount f y : ℝ)) = 1
      have hp : (fiberCount f y : ℝ) ≠ 0 := by exact_mod_cast (fiberCount_pos f hf y).ne'
      field_simp }⟩

/-- The pushed mass is the fiber size times any common mass in that fiber. -/
theorem push_mass_on_fiber (f : X → Y) (p : Law X)
    (hp : ∀ x x', f x=f x' → p.mass x=p.mass x') (x : X) :
    ((Kernel.deterministic f).apply p).mass (f x) = (fiberCount f (f x):ℝ)*p.mass x := by
  classical
  simp only [Kernel.apply, Kernel.deterministic, Law.point]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _y ∈ Finset.univ.filter (fun y => f x=f y), p.mass x := by
      apply Finset.sum_congr rfl
      intro y hy
      exact hp y x (Finset.mem_filter.mp hy).2.symm
    _ = _ := by simp [fiberCount, eq_comm]

theorem uniformFiber_reconstruct (f : X → Y) (hf : Function.Surjective f)
    (p : Law X) (hp : ∀ x x', f x=f x' → p.mass x=p.mass x') :
    (Kernel.uniformFiber f hf).apply ((Kernel.deterministic f).apply p) = p := by
  classical
  ext x
  simp only [Kernel.apply, Kernel.uniformFiber]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  rw [← show ((Kernel.deterministic f).apply p).mass (f x) =
    ∑ x_1, p.mass x_1 * ((Kernel.deterministic f).row x_1).mass (f x) from rfl]
  rw [push_mass_on_fiber f p hp]
  have hn : (fiberCount f (f x):ℝ) ≠ 0 := by exact_mod_cast (fiberCount_pos f hf (f x)).ne'
  field_simp
  simp

def exactQuotient (f : X → Y) (hf : Function.Surjective f) (P : Experiment Θ X)
    (hP : ∀ θ x x', f x=f x' → (P θ).mass x=(P θ).mass x') :
    Equivalence P (fun θ => (Kernel.deterministic f).apply (P θ)) 0 where
  forward := ⟨Kernel.deterministic f,le_rfl,fun θ => by simp⟩
  backward := ⟨Kernel.uniformFiber f hf,le_rfl,fun θ => by
    rw [uniformFiber_reconstruct f hf (P θ) (hP θ)]
    simp⟩

end
end OptimalQuadrature.FiniteLeCam
