import OptimalQuadrature.LeCamLipschitzDiscretization
import OptimalQuadrature.LeCamSufficiency
import OptimalQuadrature.ConservedLeCamExperiment

/-! Barrier corrections alone cannot establish equivalence of path experiments.
The counterexample has conserved binary increments and full-support exponential
laws: all maxima agree exactly while uniform reconstruction has positive error. -/
namespace OptimalQuadrature.FiniteLeCam
open scoped BigOperators
noncomputable section

/-- Two six-step bridges, each with three +1 and three -1 increments. -/
def barrierBlindPath (x : Fin 2) : Fin 7 → ℝ :=
  if x=0 then ![0,1,2,1,0,1,0] else ![0,1,0,1,2,1,0]

theorem barrierBlindPath_conserved (x : Fin 2) :
    barrierBlindPath x 0=0 ∧ barrierBlindPath x 6=0 ∧
      (∀ i : Fin 6,|barrierBlindPath x i.succ-barrierBlindPath x i.castSucc|=1) := by
  fin_cases x
  all_goals refine ⟨rfl,rfl,?_⟩
  all_goals intro i; fin_cases i <;> norm_num [barrierBlindPath,Matrix.cons_val_two]

/-- Both upper and lower barriers see identical extrema and terminal values. -/
theorem barrierBlindPath_same_extrema (x : Fin 2) :
    (∀ i,0≤barrierBlindPath x i ∧ barrierBlindPath x i≤2) ∧
      (∃ i,barrierBlindPath x i=2) := by
  fin_cases x
  · constructor
    · intro i; fin_cases i <;> norm_num [barrierBlindPath,Matrix.cons_val_two]
    · exact ⟨2,rfl⟩
  · constructor
    · intro i; fin_cases i <;> norm_num [barrierBlindPath,Matrix.cons_val_two]
    · exact ⟨4,rfl⟩

def barrierBlindLaw (θ : Fin 2) : Law (Fin 2) where
  mass x := if x=θ then 3/4 else 1/4
  nonneg x := by split_ifs <;> norm_num
  total := by fin_cases θ <;> norm_num [Fin.sum_univ_two]

theorem barrierBlindLaw_exponential (θ : Fin 2) :
    barrierBlindLaw θ=exponentialLaw (fun x : Fin 2 => if x=θ then Real.log 3 else 0) := by
  ext x
  fin_cases θ <;> fin_cases x <;>
    norm_num [barrierBlindLaw,exponentialLaw,partition,Fin.sum_univ_two,Real.exp_log]

def barrierBlindStatistic : Experiment (Fin 2) Unit := fun _ =>
  ⟨fun _ => 1,fun _ => by norm_num,by simp⟩

/-- Every payoff of the corrected maximum has exactly the same expectation,
for every deterministic shift (including any proposed zeta correction). -/
theorem barrierBlind_corrected_payoff (θ : Fin 2) (shift : ℝ) (payoff : ℝ → ℝ) :
    mean (barrierBlindLaw θ) (fun _ => payoff (2+shift))=payoff (2+shift) := by
  unfold mean
  rw [← Finset.sum_mul,(barrierBlindLaw θ).total,one_mul]

theorem barrierBlind_tv : tv (barrierBlindLaw 0) (barrierBlindLaw 1)=1/2 := by
  norm_num [tv,barrierBlindLaw,Fin.sum_univ_two]

/-- Even perfect barrier agreement leaves a reconstruction error of at least
1/4 for one parameter. The randomization must be independent of the parameter. -/
theorem barrierBlind_reconstruction_lower_bound (K : Kernel Unit (Fin 2)) :
    (1:ℝ)/4≤max (tv (K.apply (barrierBlindStatistic 0)) (barrierBlindLaw 0))
      (tv (K.apply (barrierBlindStatistic 1)) (barrierBlindLaw 1)) := by
  have ht := tv_triangle (barrierBlindLaw 0) (K.apply (barrierBlindStatistic 0)) (barrierBlindLaw 1)
  rw [barrierBlind_tv,tv_symm (barrierBlindLaw 0)] at ht
  have he : barrierBlindStatistic 0=barrierBlindStatistic 1 := rfl
  rw [he] at ht
  have h1 := le_max_left (tv (K.apply (barrierBlindStatistic 0)) (barrierBlindLaw 0))
    (tv (K.apply (barrierBlindStatistic 1)) (barrierBlindLaw 1))
  have h2 := le_max_right (tv (K.apply (barrierBlindStatistic 0)) (barrierBlindLaw 0))
    (tv (K.apply (barrierBlindStatistic 1)) (barrierBlindLaw 1))
  rw [he] at h1 h2 ⊢
  linarith

theorem barrierBlind_no_small_randomization (ε : ℝ) (hε : ε<1/4) :
    ¬ Nonempty (Randomization barrierBlindStatistic barrierBlindLaw ε) := by
  rintro ⟨A⟩
  have hl := barrierBlind_reconstruction_lower_bound A.kernel
  have hu := max_le (A.bound 0) (A.bound 1)
  linarith

/-- A genuinely path-dependent score using the deterministic function `a*t²`. -/
def barrierBlindPathScore (a : ℝ) (x : Fin 2) : ℝ :=
  ∑ i : Fin 6,a*((i:ℝ)/6)^2*(barrierBlindPath x i.succ-barrierBlindPath x i.castSucc)

theorem barrierBlindPathScore_values (a : ℝ) (x : Fin 2) :
    barrierBlindPathScore a x=if x=0 then -(21:ℝ)/36*a else -(29:ℝ)/36*a := by
  fin_cases x <;> norm_num [barrierBlindPathScore,barrierBlindPath,Fin.sum_univ_succ,Matrix.cons_val_two] <;> ring

def barrierBlindCoefficient (θ : Fin 2) : ℝ :=
  if θ=0 then (9:ℝ)/2*Real.log 3 else -(9:ℝ)/2*Real.log 3

/-- The two parameters belong to one fixed bounded Lipschitz ball. -/
def barrierBlindScoreBall (θ : Fin 2) : LeCamLikelihood.LipschitzScoreBall (9*|Real.log 3|) :=
  LeCamLikelihood.quadraticScoreBall (barrierBlindCoefficient θ) _ (by
    unfold barrierBlindCoefficient
    split_ifs <;> rw [abs_mul] <;> norm_num [abs_div] <;> ring_nf <;> exact le_rfl)

/-- The obstruction already occurs for smooth deterministic path-score tilts,
not just for arbitrarily assigned laws on paths. -/
theorem barrierBlindLaw_path_exponential (θ : Fin 2) :
    barrierBlindLaw θ=exponentialLaw (barrierBlindPathScore (barrierBlindCoefficient θ)) := by
  let c := if θ=0 then -(29:ℝ)/8*Real.log 3 else (21:ℝ)/8*Real.log 3
  have he : barrierBlindPathScore (barrierBlindCoefficient θ)=
      (fun x => (if x=θ then Real.log 3 else 0)+c) := by
    funext x
    rw [barrierBlindPathScore_values]
    fin_cases θ <;> fin_cases x <;> norm_num [barrierBlindCoefficient,c] <;> ring
  rw [he,exponentialLaw_add_const]
  exact barrierBlindLaw_exponential θ

end
end OptimalQuadrature.FiniteLeCam
