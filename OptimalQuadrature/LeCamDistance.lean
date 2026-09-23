import OptimalQuadrature.LeCamSufficiency
import OptimalQuadrature.LeCamCoupling

namespace OptimalQuadrature.FiniteLeCam
open scoped BigOperators Topology
noncomputable section
variable {X Y Z Θ : Type*} [Fintype X] [Fintype Y] [Fintype Z]

private theorem errors_nonempty [Nonempty Y] (P : Experiment Θ X) (Q : Experiment Θ Y) :
    {ε : ℝ | 0 ≤ ε ∧ Nonempty (Randomization P Q ε)}.Nonempty := by
  refine ⟨1,by norm_num,?_⟩
  exact ⟨⟨Kernel.constant (Law.point (Classical.choice ‹Nonempty Y›)),by norm_num,
    fun θ => tv_le_one _ _⟩⟩

theorem exists_randomization_lt [Nonempty Y] (P : Experiment Θ X) (Q : Experiment Θ Y)
    {ε : ℝ} (hε : deficiency P Q < ε) :
    ∃ δ, δ < ε ∧ Nonempty (Randomization P Q δ) := by
  obtain ⟨δ,hδ,hlt⟩ := exists_lt_of_csInf_lt (errors_nonempty P Q) hε
  exact ⟨δ,hlt,hδ.2⟩

theorem deficiency_triangle [Nonempty Y] [Nonempty Z]
    (P : Experiment Θ X) (Q : Experiment Θ Y) (R : Experiment Θ Z) :
    deficiency P R ≤ deficiency P Q + deficiency Q R := by
  by_contra h
  have hg : deficiency P Q+deficiency Q R < deficiency P R := lt_of_not_ge h
  let e := (deficiency P R-(deficiency P Q+deficiency Q R))/3
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨a,ha,⟨A⟩⟩ := exists_randomization_lt P Q
    (show deficiency P Q < deficiency P Q+e by linarith)
  obtain ⟨b,hb,⟨B⟩⟩ := exists_randomization_lt Q R
    (show deficiency Q R < deficiency Q R+e by linarith)
  have ht := deficiency_le (A.trans B)
  dsimp [e] at ha hb
  linarith

theorem distance_nonneg [Nonempty Y] (P : Experiment Θ X) (Q : Experiment Θ Y) :
    0 ≤ distance P Q := (deficiency_nonneg P Q).trans (le_max_left _ _)

theorem distance_symm (P : Experiment Θ X) (Q : Experiment Θ Y) :
    distance P Q = distance Q P := max_comm _ _

theorem distance_self [Nonempty X] (P : Experiment Θ X) : distance P P = 0 :=
  (Equivalence.mk (Randomization.identity P) (Randomization.identity P)).distance_eq_zero

theorem distance_triangle [Nonempty X] [Nonempty Y] [Nonempty Z]
    (P : Experiment Θ X) (Q : Experiment Θ Y) (R : Experiment Θ Z) :
    distance P R ≤ distance P Q+distance Q R := by
  apply max_le
  · exact (deficiency_triangle P Q R).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · have h := deficiency_triangle R Q P
    exact h.trans (by
      unfold distance
      have h1 := le_max_right (deficiency P Q) (deficiency Q P)
      have h2 := le_max_right (deficiency Q R) (deficiency R Q)
      linarith)

/-- Exact quotients can be placed before and after a comparison without adding error. -/
def equivalence_via_exact_quotients {S T : Type*} [Fintype S] [Fintype T]
    {P : Experiment Θ X} {Q : Experiment Θ Y}
    {P' : Experiment Θ S} {Q' : Experiment Θ T} {ε : ℝ}
    (left : Equivalence P P' 0) (middle : Equivalence P' Q' ε)
    (right : Equivalence Q Q' 0) : Equivalence P Q ε := by
  simpa using (left.trans middle).trans right.symm

/-- A full-support finite coupling converts a uniform likelihood error into an
actual Le Cam distance bound, with both maps already constructed. -/
theorem PositiveCoupling.distance_bound {p : Law X} {q : Law Y}
    (C : PositiveCoupling p q) (P : Experiment Θ X) (Q : Experiment Θ Y)
    (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ θ, C.discrepancy (P θ) (Q θ) ≤ ε) :
    distance P Q ≤ ε := (C.equivalence P Q ε hε h).distance_le

/-- Varying finite sample spaces are allowed; a vanishing certified budget gives
asymptotic equivalence. This theorem does not assert that any Gaussian budget exists. -/
theorem distance_tendsto_zero_of_certificates
    {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    [∀ n, Nonempty (B n)]
    (P : ∀ n, Experiment Θ (A n)) (Q : ∀ n, Experiment Θ (B n))
    (ε : ℕ → ℝ) (E : ∀ n, Equivalence (P n) (Q n) (ε n))
    (hε : Filter.Tendsto ε Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n => distance (P n) (Q n)) Filter.atTop (𝓝 0) :=
  squeeze_zero (fun _ => distance_nonneg _ _) (fun n => (E n).distance_le) hε

end
end OptimalQuadrature.FiniteLeCam
