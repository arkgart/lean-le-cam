import OptimalQuadrature.LeCamFiniteScoreStability
import OptimalQuadrature.LeCamUniformConservedMoments
import OptimalQuadrature.LeCamLipschitzDiscretization

/-! Population-uniform discretization of actual conserved exponential scores. -/
namespace OptimalQuadrature.LeCamBlock
open Real
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

def normalizedCountScore (n : ι → ℕ) (p q : ℝ) (a : ι → ℝ) (k : ι → ℕ) : ℝ :=
  countScore n p (fun i => a i/sqrt (((∑ j,n j:ℕ):ℝ)*p*q)) k

theorem normalizedCountScore_smul (n : ι → ℕ) (p q u : ℝ) (a : ι → ℝ) (k : ι → ℕ) :
    normalizedCountScore n p q (fun i => u*a i) k=u*normalizedCountScore n p q a k := by
  unfold normalizedCountScore countScore
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem normalizedCountScore_sub (n : ι → ℕ) (p q : ℝ) (a b : ι → ℝ) (k : ι → ℕ) :
    normalizedCountScore n p q (fun i => a i-b i) k=
      normalizedCountScore n p q a k-normalizedCountScore n p q b k := by
  unfold normalizedCountScore countScore
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

/-- One common constant for moments of orders -2 through 2. -/
def normalizedScoreBudget (A d : ℝ) := conservedMomentBudget (2*A/sqrt d) ((2*A)^2/d)

variable (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)]
    (hK0 : 0<K) (hKN : K<∑ i,n i)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p)
    (d : ℝ) (hd : 0<d) (hpqd : d≤p*q)

include hK0 hKN hp hq hpq hK hd hpqd

theorem normalizedCountScore_moment (a : ι → ℝ) (A u : ℝ)
    (hA : 0≤A) (ha : ∀ i,|a i|≤A) (hu : |u|≤2) :
    tiltNormalizer (conservedCountLaw n K)
      (fun k => u*normalizedCountScore n p q a k.val) ≤ normalizedScoreBudget A d := by
  have h := conserved_normalized_score_moment n K hK0 hKN p q hp hq hpq hK
    a A 2 u d hA (by norm_num) hd hpqd ha hu
  change (∑ k : FeasibleCounts n K, _ * exp (normalizedCountScore n p q (fun i => u*a i) k.val)) ≤ _ at h
  simp_rw [normalizedCountScore_smul] at h
  exact h

/-- Sup-norm coefficient error becomes an L2 score error with no population
factor. This follows from the proved conserved exponential moments. -/
theorem normalizedCountScore_square_error (a b : ι → ℝ) (η : ℝ) (hη : 0<η)
    (hab : ∀ i,|a i-b i|≤η) :
    (∑ k : FeasibleCounts n K,(conservedCountLaw n K).mass k*
      (normalizedCountScore n p q a k.val-normalizedCountScore n p q b k.val)^2) ≤
        (2*normalizedScoreBudget 1 d)*η^2 := by
  let c := fun i => (a i-b i)/η
  have hc : ∀ i,|c i|≤1 := by
    intro i
    dsimp [c]
    rw [abs_div,abs_of_pos hη]
    exact (div_le_one hη).mpr (hab i)
  have hplus := normalizedCountScore_moment n K hK0 hKN p q hp hq hpq hK d hd hpqd
    c 1 2 (by norm_num) hc (by norm_num)
  have hminus := normalizedCountScore_moment n K hK0 hKN p q hp hq hpq hK d hd hpqd
    c 1 (-2) (by norm_num) hc (by norm_num)
  have he (k : ι → ℕ) : normalizedCountScore n p q a k-normalizedCountScore n p q b k=
      η*normalizedCountScore n p q c k := by
    rw [← normalizedCountScore_sub,← normalizedCountScore_smul]
    congr 1
    funext i
    dsimp [c]
    field_simp
  simp_rw [he,mul_pow]
  calc
    _ = η^2*(∑ k : FeasibleCounts n K,(conservedCountLaw n K).mass k*(normalizedCountScore n p q c k.val)^2) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ ≤ η^2*(∑ k : FeasibleCounts n K,(conservedCountLaw n K).mass k*
        (exp (2*normalizedCountScore n p q c k.val)+exp (-2*normalizedCountScore n p q c k.val))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (square_le_two_exponentials _) ((conservedCountLaw n K).nonneg k))) (sq_nonneg _)
    _ ≤ η^2*(normalizedScoreBudget 1 d+normalizedScoreBudget 1 d) := by
      simp only [mul_add,Finset.sum_add_distrib]
      simpa only [mul_add] using mul_le_mul_of_nonneg_left (add_le_add hplus hminus) (sq_nonneg η)
    _ = _ := by ring

/-- Uniform TV stability for the actual conserved count experiment. -/
theorem conserved_score_discretization (a b : ι → ℝ) (A η : ℝ) (hA : 0≤A) (hη : 0<η)
    (ha : ∀ i,|a i|≤A) (hb : ∀ i,|b i|≤A) (hab : ∀ i,|a i-b i|≤η) :
    FiniteLeCam.tv
      (tiltedLaw (conservedCountLaw n K) (fun k => normalizedCountScore n p q a k.val))
      (tiltedLaw (conservedCountLaw n K) (fun k => normalizedCountScore n p q b k.val)) ≤
      normalizedScoreBudget A d*η*(normalizedScoreBudget 1 d+2*normalizedScoreBudget A d) := by
  have hs := normalizedCountScore_moment n K hK0 hKN p q hp hq hpq hK d hd hpqd a A 2 hA ha (by norm_num)
  have ht := normalizedCountScore_moment n K hK0 hKN p q hp hq hpq hK d hd hpqd b A 2 hA hb (by norm_num)
  have hr := normalizedCountScore_moment n K hK0 hKN p q hp hq hpq hK d hd hpqd a A (-1) hA ha (by norm_num)
  simp only [neg_one_mul] at hr
  have he := normalizedCountScore_square_error n K hK0 hKN p q hp hq hpq hK d hd hpqd a b η hη hab
  convert tiltedLaw_tv_le_of_square (conservedCountLaw n K) _ _ (normalizedScoreBudget A d)
    (2*normalizedScoreBudget 1 d) η hη hs ht hr he using 1
  ring

/-- The fixed Lipschitz ball: discretization costs O(1/m), uniformly in the
population, conserved total with pq≥d, and score in the ball. -/
theorem conserved_lipschitz_grid_tv (R : ℝ) (hR : 0<R)
    (g : LeCamLikelihood.LipschitzScoreBall R) (time : ι → ℝ)
    (htime : ∀ i,time i ∈ Set.Icc (0:ℝ) 1) (m : ℕ) (hm : 0<m) :
    FiniteLeCam.tv
      (tiltedLaw (conservedCountLaw n K) (fun k => normalizedCountScore n p q (fun i => g.score (time i)) k.val))
      (tiltedLaw (conservedCountLaw n K) (fun k => normalizedCountScore n p q
        (fun i => g.score (LeCamLikelihood.gridPoint m (time i))) k.val)) ≤
      normalizedScoreBudget R d*(R/(m:ℝ))*(normalizedScoreBudget 1 d+2*normalizedScoreBudget R d) := by
  apply conserved_score_discretization n K hK0 hKN p q hp hq hpq hK d hd hpqd _ _ R (R/m) hR.le (by positivity)
  · exact fun i => g.bound _ (htime i)
  · exact fun i => g.bound _ (LeCamLikelihood.gridPoint_mem m hm _ (htime i))
  · exact fun i => g.grid_error hR.le m hm _ (htime i)

end
end OptimalQuadrature.LeCamBlock
