import OptimalQuadrature.LeCamDistance

/-! Randomized finite-action decisions and sharp minimax comparison. -/
namespace OptimalQuadrature.FiniteLeCam
noncomputable section
variable {X Y A Θ : Type*} [Fintype X] [Fintype Y] [Fintype A]

def risk (P : Experiment Θ X) (D : Kernel X A) (loss : Θ → A → ℝ) (θ : Θ) : ℝ :=
  mean (D.apply (P θ)) (loss θ)

/-- Compose a decision rule with the comparison kernel. The rule, like the
comparison kernel, is independent of the unknown parameter. -/
theorem Randomization.decision_transfer {P : Experiment Θ X} {Q : Experiment Θ Y}
    {ε : ℝ} (C : Randomization P Q ε) (D : Kernel Y A) (loss : Θ → A → ℝ)
    (h0 : ∀ θ a, 0 ≤ loss θ a) (h1 : ∀ θ a, loss θ a ≤ 1) (θ : Θ) :
    |risk P (D.comp C.kernel) loss θ - risk Q D loss θ| ≤ ε := by
  unfold risk
  rw [Kernel.apply_comp]
  exact (mean_sub_le_tv _ _ _ (h0 θ) (h1 θ)).trans
    ((tv_contract D _ _).trans (C.bound θ))

/-- Infimum of uniform risk bounds achieved by parameter-independent rules. -/
def minimax (P : Experiment Θ X) (loss : Θ → A → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ D : Kernel X A, ∀ θ, risk P D loss θ ≤ r}

private theorem risk_bounds_nonempty [Nonempty A] (P : Experiment Θ X)
    (loss : Θ → A → ℝ) (h1 : ∀ θ a, loss θ a ≤ 1) :
    {r : ℝ | ∃ D : Kernel X A, ∀ θ, risk P D loss θ ≤ r}.Nonempty := by
  exact ⟨1,Kernel.constant (Law.point (Classical.choice ‹Nonempty A›)),
    fun θ => mean_le_one _ (h1 θ)⟩

private theorem risk_bounds_bdd [Nonempty Θ] (P : Experiment Θ X)
    (loss : Θ → A → ℝ) (h0 : ∀ θ a, 0 ≤ loss θ a) :
    BddBelow {r : ℝ | ∃ D : Kernel X A, ∀ θ, risk P D loss θ ≤ r} := by
  refine ⟨0,?_⟩
  rintro r ⟨D,hD⟩
  let θ := Classical.choice ‹Nonempty Θ›
  exact (mean_nonneg _ (h0 θ)).trans (hD θ)

theorem minimax_le [Nonempty Θ] {P : Experiment Θ X} {loss : Θ → A → ℝ}
    (h0 : ∀ θ a, 0 ≤ loss θ a) (D : Kernel X A) (r : ℝ)
    (hr : ∀ θ, risk P D loss θ ≤ r) : minimax P loss ≤ r :=
  csInf_le (risk_bounds_bdd P loss h0) ⟨D,hr⟩

theorem Randomization.minimax_le [Nonempty Θ] [Nonempty A]
    {P : Experiment Θ X} {Q : Experiment Θ Y} {ε : ℝ} (C : Randomization P Q ε)
    (loss : Θ → A → ℝ) (h0 : ∀ θ a, 0 ≤ loss θ a) (h1 : ∀ θ a, loss θ a ≤ 1) :
    minimax P loss ≤ minimax Q loss+ε := by
  by_contra hh
  have hg : minimax Q loss+ε < minimax P loss := lt_of_not_ge hh
  let e := (minimax P loss-(minimax Q loss+ε))/2
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨r,⟨D,hD⟩,hr⟩ := exists_lt_of_csInf_lt (risk_bounds_nonempty Q loss h1)
    (show minimax Q loss < minimax Q loss+e by linarith)
  have hb : minimax P loss ≤ r+ε := OptimalQuadrature.FiniteLeCam.minimax_le h0
    (D.comp C.kernel) _ (fun θ => by
    have ht := (abs_le.mp (C.decision_transfer D loss h0 h1 θ)).2
    linarith [hD θ])
  dsimp [e] at hr
  linarith

theorem minimax_le_add_deficiency [Nonempty Θ] [Nonempty A] [Nonempty Y]
    (P : Experiment Θ X) (Q : Experiment Θ Y) (loss : Θ → A → ℝ)
    (h0 : ∀ θ a, 0 ≤ loss θ a) (h1 : ∀ θ a, loss θ a ≤ 1) :
    minimax P loss ≤ minimax Q loss+deficiency P Q := by
  by_contra hh
  have hg : minimax Q loss+deficiency P Q < minimax P loss := lt_of_not_ge hh
  let e := (minimax P loss-(minimax Q loss+deficiency P Q))/2
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨δ,hδ,⟨C⟩⟩ := exists_randomization_lt P Q
    (show deficiency P Q < deficiency P Q+e by linarith)
  have hb := C.minimax_le loss h0 h1
  dsimp [e] at hδ
  linarith

/-- The actual infimum-over-kernels Le Cam distance controls the optimal
worst-case risks for every bounded finite-action decision problem. -/
theorem minimax_sub_le_distance [Nonempty Θ] [Nonempty A] [Nonempty X] [Nonempty Y]
    (P : Experiment Θ X) (Q : Experiment Θ Y) (loss : Θ → A → ℝ)
    (h0 : ∀ θ a, 0 ≤ loss θ a) (h1 : ∀ θ a, loss θ a ≤ 1) :
    |minimax P loss-minimax Q loss| ≤ distance P Q := by
  have hp := minimax_le_add_deficiency P Q loss h0 h1
  have hq := minimax_le_add_deficiency Q P loss h0 h1
  have hd1 : deficiency P Q ≤ distance P Q := le_max_left _ _
  have hd2 : deficiency Q P ≤ distance P Q := le_max_right _ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end OptimalQuadrature.FiniteLeCam
