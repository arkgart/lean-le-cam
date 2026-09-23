import OptimalQuadrature.LeCamDirichletEnergy
import Mathlib.Data.Finsupp.Basic

/-! Deterministic spectral energy estimates, independent of random paths.
The weights `(k+1)^2` describe a normalized one-dimensional Dirichlet spectrum.
Identification with eigenfunctions on a chosen domain is not asserted here. -/
namespace OptimalQuadrature.LeCamLikelihood
open scoped BigOperators
noncomputable section

def spectralDirichletEnergy (c : ℕ →₀ ℝ) : ℝ :=
  c.sum (fun k a => ((k:ℝ)+1)^2*a^2)

def discardedDirichletEnergy (N : ℕ) (c : ℕ →₀ ℝ) : ℝ :=
  c.sum (fun k a => if N≤k then ((k:ℝ)+1)^2*a^2 else 0)

def higherSpectralEnergy (c : ℕ →₀ ℝ) : ℝ :=
  c.sum (fun k a => ((k:ℝ)+1)^4*a^2)

def unitDirichletMode (n : ℕ) : ℕ →₀ ℝ := Finsupp.single n (1/((n:ℝ)+1))

theorem unitDirichletMode_energy (n : ℕ) : spectralDirichletEnergy (unitDirichletMode n)=1 := by
  unfold spectralDirichletEnergy unitDirichletMode
  rw [Finsupp.sum_single_index (by simp)]
  field_simp

/-- Every finite cutoff misses a unit-energy mode. Hence a Dirichlet-energy
ball alone does not give uniform vanishing of the discarded energy. -/
theorem unitDirichletMode_discarded (N : ℕ) :
    discardedDirichletEnergy N (unitDirichletMode N)=1 := by
  unfold discardedDirichletEnergy unitDirichletMode
  rw [Finsupp.sum_single_index (by simp)]
  simp only [le_refl,ite_true]
  field_simp

theorem no_uniform_discarded_energy_below_one (N : ℕ) (ε : ℝ) (hε : ε<1) :
    ¬ (∀ c : ℕ →₀ ℝ,spectralDirichletEnergy c≤1 → discardedDirichletEnergy N c≤ε) := by
  intro h
  have hh := h (unitDirichletMode N) (by rw [unitDirichletMode_energy])
  rw [unitDirichletMode_discarded] at hh
  linarith

/-- One additional spectral energy bound supplies a uniform discarded-energy
rate, independently of the number of nonzero coordinates. -/
theorem discardedDirichletEnergy_le (N : ℕ) (c : ℕ →₀ ℝ) (R : ℝ)
    (hc : higherSpectralEnergy c≤R^2) :
    discardedDirichletEnergy N c≤R^2/((N:ℝ)+1)^2 := by
  have hN : 0<(N:ℝ)+1 := by positivity
  apply (le_div_iff₀ (sq_pos_of_pos hN)).mpr
  rw [mul_comm]
  have h : ((N:ℝ)+1)^2*discardedDirichletEnergy N c≤higherSpectralEnergy c := by
    unfold discardedDirichletEnergy higherSpectralEnergy Finsupp.sum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    dsimp only
    split_ifs with hk
    · have hnk : (N:ℝ)+1≤(k:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hk 1
      have hs : ((N:ℝ)+1)^2≤((k:ℝ)+1)^2 := by nlinarith
      calc
        _ ≤ ((k:ℝ)+1)^2*(((k:ℝ)+1)^2*(c k)^2) :=
          mul_le_mul_of_nonneg_right hs (by positivity)
        _ = _ := by ring
    · simp only [mul_zero]
      positivity
  exact h.trans hc

/-- The continuum coefficient estimate is already an energy estimate on the
derivative of a deterministic shift; it requires no random path realization. -/
theorem LipschitzScoreBall.dirichletResidual_le {R : ℝ} (g : LipschitzScoreBall R)
    (hR : 0≤R) (m : ℕ) (hm : 0<m) :
    (∫ t in Set.Icc (0:ℝ) 1,(g.score t-g.score (gridPoint m t))^2)≤(R/(m:ℝ))^2 :=
  g.grid_square_integral_le hR m hm

end
end OptimalQuadrature.LeCamLikelihood
