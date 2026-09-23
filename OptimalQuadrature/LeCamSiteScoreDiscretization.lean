import OptimalQuadrature.LeCamSiteRefinement

/-! Uniform stability of the genuine individual-site score experiment. -/
namespace OptimalQuadrature.LeCamBlock
open Real
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]
variable (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)]
    (hK0 : 0<K) (hKN : K<∑ i,n i)
    (p q : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p)
    (d : ℝ) (hd : 0<d) (hpqd : d≤p*q)
include hK0 hKN hp hq hpq hK hd hpqd

theorem normalizedSiteScore_square_error (a b : BlockSite n → ℝ) (η : ℝ) (hη : 0<η)
    (hab : ∀ i,|a i-b i|≤η) :
    (∑ k : BlockSample n K,(uniformBlockLaw n K).mass k*
      (normalizedSiteScore n p q a k-normalizedSiteScore n p q b k)^2) ≤
        (2*normalizedScoreBudget 1 d)*η^2 := by
  let c := fun i => (a i-b i)/η
  have hc : ∀ i,|c i|≤1 := by
    intro i
    dsimp [c]
    rw [abs_div,abs_of_pos hη]
    exact (div_le_one hη).mpr (hab i)
  have hplus := normalizedSiteScore_moment n K hK0 hKN p q hp hq hpq hK d hd hpqd
    c 1 2 (by norm_num) hc (by norm_num)
  have hminus := normalizedSiteScore_moment n K hK0 hKN p q hp hq hpq hK d hd hpqd
    c 1 (-2) (by norm_num) hc (by norm_num)
  have he (k : BlockSample n K) : normalizedSiteScore n p q a k-normalizedSiteScore n p q b k=
      η*normalizedSiteScore n p q c k := by
    rw [← normalizedSiteScore_sub,← normalizedSiteScore_smul]
    congr 1
    funext i
    dsimp [c]
    field_simp
  simp_rw [he,mul_pow]
  calc
    _ = η^2*(∑ k : BlockSample n K,(uniformBlockLaw n K).mass k*(normalizedSiteScore n p q c k)^2) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ ≤ η^2*(∑ k : BlockSample n K,(uniformBlockLaw n K).mass k*
        (exp (2*normalizedSiteScore n p q c k)+exp (-2*normalizedSiteScore n p q c k))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (square_le_two_exponentials _) ((uniformBlockLaw n K).nonneg k))) (sq_nonneg _)
    _ ≤ η^2*(normalizedScoreBudget 1 d+normalizedScoreBudget 1 d) := by
      simp only [mul_add,Finset.sum_add_distrib]
      simpa only [mul_add] using mul_le_mul_of_nonneg_left (add_le_add hplus hminus) (sq_nonneg η)
    _ = _ := by ring

/-- Uniform TV stability for the actual conserved count experiment. -/
theorem conserved_site_score_discretization (a b : BlockSite n → ℝ) (A η : ℝ) (hA : 0≤A) (hη : 0<η)
    (ha : ∀ i,|a i|≤A) (hb : ∀ i,|b i|≤A) (hab : ∀ i,|a i-b i|≤η) :
    FiniteLeCam.tv
      (tiltedLaw (uniformBlockLaw n K) (fun k => normalizedSiteScore n p q a k))
      (tiltedLaw (uniformBlockLaw n K) (fun k => normalizedSiteScore n p q b k)) ≤
      normalizedScoreBudget A d*η*(normalizedScoreBudget 1 d+2*normalizedScoreBudget A d) := by
  have hs := normalizedSiteScore_moment n K hK0 hKN p q hp hq hpq hK d hd hpqd a A 2 hA ha (by norm_num)
  have ht := normalizedSiteScore_moment n K hK0 hKN p q hp hq hpq hK d hd hpqd b A 2 hA hb (by norm_num)
  have hr := normalizedSiteScore_moment n K hK0 hKN p q hp hq hpq hK d hd hpqd a A (-1) hA ha (by norm_num)
  simp only [neg_one_mul] at hr
  have he := normalizedSiteScore_square_error n K hK0 hKN p q hp hq hpq hK d hd hpqd a b η hη hab
  convert tiltedLaw_tv_le_of_square (uniformBlockLaw n K) _ _ (normalizedScoreBudget A d)
    (2*normalizedScoreBudget 1 d) η hη hs ht hr he using 1
  ring


end
end OptimalQuadrature.LeCamBlock
