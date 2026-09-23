import OptimalQuadrature.LeCamNormalizedCountTilts
import OptimalQuadrature.LeCamLikelihood

/-! Normalized finite likelihood stability, without a centering assumption. -/
namespace OptimalQuadrature.LeCamBlock
open Real
open scoped BigOperators
noncomputable section
variable {X : Type*} [Fintype X]

/-- A two-sided exponential bound controls a second moment. -/
theorem square_le_two_exponentials (x : ℝ) : x^2 ≤ exp (2*x)+exp (-2*x) := by
  have h (y : ℝ) (hy : 0 ≤ y) : y^2 ≤ exp (2*y) := by
    have he : y ≤ exp y := by linarith [add_one_le_exp y]
    rw [show 2*y=y+y by ring, exp_add]
    simpa only [pow_two] using mul_self_le_mul_self hy he
  rcases le_total 0 x with hx | hx
  · linarith [h x hx, exp_pos (-2*x)]
  · have hh := h (-x) (by linarith)
    rw [neg_sq] at hh
    have he : 2*(-x)= -2*x := by ring
    rw [he] at hh
    linarith [exp_pos (2*x)]

/-- Normalizing positive weights costs at most their raw L1 error divided by
one normalizer, in the half-L1 convention for total variation. -/
theorem tiltedLaw_tv_le_raw (P : FiniteLeCam.Law X) (s t : X → ℝ) :
    FiniteLeCam.tv (tiltedLaw P s) (tiltedLaw P t) ≤
      (∑ x,P.mass x*|exp (s x)-exp (t x)|)/tiltNormalizer P s := by
  let Z := tiltNormalizer P s
  let W := tiltNormalizer P t
  let D := ∑ x,P.mass x*|exp (s x)-exp (t x)|
  have hZ : 0 < Z := tiltNormalizer_pos _ _
  have hW : 0 < W := tiltNormalizer_pos _ _
  have hnorm : |W-Z| ≤ D := by
    change |(∑ x,P.mass x*exp (t x))-(∑ x,P.mass x*exp (s x))| ≤ _
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ x,|P.mass x*exp (t x)-P.mass x*exp (s x)| := Finset.abs_sum_le_sum_abs _ _
      _ = D := by simp_rw [← mul_sub,abs_mul,abs_of_nonneg (P.nonneg _),abs_sub_comm]; rfl
  have hx (x : X) :
      |P.mass x*exp (s x)/Z-P.mass x*exp (t x)/W| ≤
        P.mass x*|exp (s x)-exp (t x)|/Z+
        (P.mass x*exp (t x)/W)*(|W-Z|/Z) := by
    have he : P.mass x*exp (s x)/Z-P.mass x*exp (t x)/W =
        P.mass x*(exp (s x)-exp (t x))/Z+
        (P.mass x*exp (t x)/W)*((W-Z)/Z) := by field_simp; ring
    rw [he]
    calc
      _ ≤ |P.mass x*(exp (s x)-exp (t x))/Z|+
          |(P.mass x*exp (t x)/W)*((W-Z)/Z)| := abs_add_le _ _
      _ = _ := by rw [abs_div,abs_mul,abs_of_nonneg (P.nonneg x),abs_of_pos hZ,
        abs_mul,abs_of_nonneg (div_nonneg (mul_nonneg (P.nonneg x) (exp_nonneg _)) hW.le),
        abs_div,abs_of_pos hZ]
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hx x)
  have ht : ∑ x,P.mass x*exp (t x)/W=1 := by
    rw [← Finset.sum_div]; exact div_self hW.ne'
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul,ht,one_mul] at hsum
  have hd := div_le_div_of_nonneg_right hnorm hZ.le
  change (∑ x,|P.mass x*exp (s x)/Z-P.mass x*exp (t x)/W|)/2 ≤ D/Z
  dsimp only [D] at *
  linarith

/-- A finite likelihood bound using a reverse moment and second exponential
moments. The score error need only be small in mean square. -/
theorem tiltedLaw_tv_le_of_square (P : FiniteLeCam.Law X) (s t : X → ℝ)
    (M C a : ℝ) (ha : 0 < a)
    (hs : tiltNormalizer P (fun x => 2*s x) ≤ M)
    (ht : tiltNormalizer P (fun x => 2*t x) ≤ M)
    (hreverse : tiltNormalizer P (fun x => -s x) ≤ M)
    (herr : (∑ x,P.mass x*(s x-t x)^2) ≤ C*a^2) :
    FiniteLeCam.tv (tiltedLaw P s) (tiltedLaw P t) ≤ M*a*(C/2+2*M) := by
  have hM : 0 < M := (tiltNormalizer_pos _ _).trans_le hreverse
  have hraw : (∑ x,P.mass x*|exp (s x)-exp (t x)|) ≤ a*(C/2+2*M) := by
    calc
      _ ≤ ∑ x,P.mass x*((s x-t x)^2/(2*a)+a*(exp (2*s x)+exp (2*t x))) :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
          (LeCamLikelihood.exp_difference_young (s x) (t x) a ha) (P.nonneg x))
      _ = (∑ x,P.mass x*(s x-t x)^2)/(2*a)+
          a*(tiltNormalizer P (fun x => 2*s x)+tiltNormalizer P (fun x => 2*t x)) := by
        simp only [mul_add,Finset.sum_add_distrib,tiltNormalizer]
        rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div]
        apply congrArg₂ (· + ·)
        · apply Finset.sum_congr rfl; intros; ring
        · apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intros <;> ring
      _ ≤ C*a^2/(2*a)+a*(M+M) := add_le_add
        (div_le_div_of_nonneg_right herr (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hs ht) ha.le)
      _ = _ := by field_simp; ring
  have hinv : 1/tiltNormalizer P s ≤ M := by
    apply (div_le_iff₀ (tiltNormalizer_pos _ _)).mpr
    have h := (tiltNormalizer_reciprocal P s).trans
      (mul_le_mul_of_nonneg_left hreverse (tiltNormalizer_pos _ _).le)
    nlinarith
  calc
    _ ≤ (∑ x,P.mass x*|exp (s x)-exp (t x)|)/tiltNormalizer P s := tiltedLaw_tv_le_raw P s t
    _ ≤ (∑ x,P.mass x*|exp (s x)-exp (t x)|)*M := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (Finset.sum_nonneg (fun x _ => mul_nonneg (P.nonneg x) (abs_nonneg _)))
    _ ≤ (a*(C/2+2*M))*M := mul_le_mul_of_nonneg_right hraw hM.le
    _ = _ := by ring

end
end OptimalQuadrature.LeCamBlock
