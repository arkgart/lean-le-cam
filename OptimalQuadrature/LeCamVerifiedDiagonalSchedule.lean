import OptimalQuadrature.LeCamBalancedBlockSchedule
import OptimalQuadrature.LeCamLipschitzContinuumCoordinates

/-! A diagonal schedule selected from proved numerical thresholds, uniform over
one fixed score ball. The schedule is existential, not a practical size bound. -/
namespace OptimalQuadrature.LeCamBlock
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Topology
noncomputable section

theorem balanced_schedule_exists (m j : ℕ) (R : ℝ) (hR : 0≤R) :
    ∃ k : ℕ, j≤k ∧ BalancedGaussianValid m R k ∧
      balancedGaussianBudget m (2*R) ((k:ℝ)+1) ≤ 1/((j:ℝ)+1) := by
  have ht := (tendsto_order.mp (balancedGaussianBudget_nat_tendsto m (2*R))).2
    (1/((j:ℝ)+1)) (by positivity)
  have he : ∀ᶠ k : ℕ in atTop, j≤k ∧ BalancedGaussianValid m R k ∧
      balancedGaussianBudget m (2*R) ((k:ℝ)+1) ≤ 1/((j:ℝ)+1) := by
    filter_upwards [eventually_ge_atTop j,balanced_gaussian_eventually m R hR,ht] with k hk hv he
    exact ⟨hk,hv,he.le⟩
  exact he.exists

/-- A single integer schedule; the search predicate is independent of the score. -/
def certifiedBlockSchedule (R : ℝ) (hR : 0≤R) (j : ℕ) : ℕ :=
  by
    classical
    exact Nat.find (balanced_schedule_exists (dyadicDim j-1) j R hR)

theorem certifiedBlockSchedule_spec (R : ℝ) (hR : 0≤R) (j : ℕ) :
    j≤certifiedBlockSchedule R hR j ∧
    BalancedGaussianValid (dyadicDim j-1) R (certifiedBlockSchedule R hR j) ∧
    balancedGaussianBudget (dyadicDim j-1) (2*R) ((certifiedBlockSchedule R hR j:ℝ)+1)≤1/((j:ℝ)+1) :=
  by
    classical
    exact Nat.find_spec (balanced_schedule_exists (dyadicDim j-1) j R hR)

theorem certifiedBlockSchedule_tendsto (R : ℝ) (hR : 0≤R) :
    Tendsto (certifiedBlockSchedule R hR) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with j hj
  exact hj.trans (certifiedBlockSchedule_spec R hR j).1

theorem dyadicDim_tendsto : Tendsto dyadicDim atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with j hj
  exact hj.trans (Nat.le_succ j |>.trans (dyadicDim_ge j))

def continuumTailRadius (R : ℝ) (j : ℕ) : ℝ := (R+1)/(dyadicDim j:ℝ)

theorem continuumTailRadius_pos {R : ℝ} (hR : 0≤R) (j : ℕ) :
    0<continuumTailRadius R j := by
  unfold continuumTailRadius
  have : (0:ℝ)<dyadicDim j := by exact_mod_cast dyadicDim_pos j
  positivity

theorem continuumTailRadius_tendsto (R : ℝ) :
    Tendsto (continuumTailRadius R) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp dyadicDim_tendsto)

/-- The final published bound, simultaneously valid for all scores in the ball. -/
def continuumAssemblyBudget (R : ℝ) (j : ℕ) : ℝ :=
  1/((j:ℝ)+1)+continuumTailRadius R j/2

theorem continuumAssemblyBudget_tendsto (R : ℝ) :
    Tendsto (continuumAssemblyBudget R) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop balancedScale_tendsto
  simpa only [continuumAssemblyBudget,zero_div,zero_add] using
    h.add ((continuumTailRadius_tendsto R).div_const 2)

end
end OptimalQuadrature.LeCamBlock
