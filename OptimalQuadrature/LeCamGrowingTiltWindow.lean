import OptimalQuadrature.LeCamTiltWindowRate

/-! An explicit growing-window schedule with a vanishing uniform error budget.
The eighth-power count scale is a reparameterization chosen to keep every
power integral: count standard deviations scale as r⁴ and window radii as r. -/
namespace OptimalQuadrature.LeCamBlock
open Real Filter
open scoped Topology
noncomputable section

/-- The tilted central error still vanishes when the energy window grows. -/
theorem growing_tilt_window_log_tendsto (m : ℕ) (l s rho u w B : ℝ)
    (hl : 0<l) (hw : 0<w) :
    Tendsto (fun r : ℝ => windowLogError m (l*r^8) (s*r^8) (rho*r) (u*r^4) (w*r^8)+
      ((m:ℝ)+1)*(B/r^4)*(((m:ℝ)+1)/2)) atTop (𝓝 0) := by
  let b : ℝ := (m:ℝ)+1
  let H := b/2
  let A := b*s*(rho*u)^3/l^3
  let C := b*(rho*u)/l+b*(rho*u)*H/w
  let D := b*B*H
  let E := 3*b*s*(rho*u)^2*H/l^3
  let F := (b+1)/(4*l)+b*H/l+b*H^2/(2*w)
  let G := 3*b*s*(rho*u)*H^2/l^3
  let I := b*s*H^3/l^3
  have he : ∀ r : ℝ,r≠0 → windowLogError m (l*r^8) (s*r^8) (rho*r) (u*r^4) (w*r^8)+
      ((m:ℝ)+1)*(B/r^4)*(((m:ℝ)+1)/2)=
      A/r+C/r^3+D/r^4+E/r^6+F/r^8+G/r^11+I/r^16 := by
    intro r hr
    dsimp [windowLogError,A,C,D,E,F,G,I,H,b]
    field_simp
    ring
  have hp (a : ℝ) (k : ℕ) (hk : k≠0) : Tendsto (fun r : ℝ => a/r^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hk)
  have ha : Tendsto (fun r : ℝ => A/r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun r : ℝ => A/r+C/r^3+D/r^4+E/r^6+F/r^8+G/r^11+I/r^16) atTop (𝓝 0) := by
    simpa using (((((ha.add (hp C 3 (by decide))).add (hp D 4 (by decide))).add
      (hp E 6 (by decide))).add (hp F 8 (by decide))).add (hp G 11 (by decide))).add (hp I 16 (by decide))
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (he r hr.ne').symm

/-- Explicit upper budget after the square-root conditioning penalty is
bounded by `C0*r⁴` and the Chernoff exponent has positive slack. -/
def growingTiltBudget (m : ℕ) (l s rho u w B nu a tau C0 r : ℝ) : ℝ :=
  (exp (windowLogError m (l*r^8) (s*r^8) (rho*r) (u*r^4) (w*r^8)+
      ((m:ℝ)+1)*(B/r^4)*(((m:ℝ)+1)/2))-1)*
    exp (2*((m:ℝ)+1)*u^2*B^2+(m:ℝ)*log 2/2)+
  ((m:ℝ)+1)*2*C0*exp (2*nu*B^2)*(r^4*exp (-(a*tau-2*nu*a^2)*r^2))+
  exp (2*((m:ℝ)+1)*u^2*B^2+(m:ℝ)*log 2/2-(rho*r)^2/8)

/-- A polynomial prefactor cannot defeat the Gaussian tail exponent. -/
theorem fourth_power_gaussian_tail_tendsto (k : ℝ) (hk : 0<k) :
    Tendsto (fun r : ℝ => r^4*exp (-k*r^2)) atTop (𝓝 0) := by
  have harg : Tendsto (fun r : ℝ => k*r^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2≠0)).const_mul_atTop hk
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp harg).div_const (k^2)
  apply (show Tendsto (fun r : ℝ => (k*r^2)^2*exp (-(k*r^2))/k^2) atTop (𝓝 0) by simpa using h).congr
  intro r
  rw [show -(k*r^2)= -k*r^2 by ring]
  field_simp

/-- The same deterministic budget works for every tilt in the coefficient
box, and tends to zero with a growing energy window. -/
theorem growingTiltBudget_tendsto (m : ℕ) (l s rho u w B nu a tau C0 : ℝ)
    (hl : 0<l) (hw : 0<w) (hrho : 0<rho) (hslack : 0<a*tau-2*nu*a^2) :
    Tendsto (growingTiltBudget m l s rho u w B nu a tau C0) atTop (𝓝 0) := by
  have hcentral := (((Real.continuous_exp.tendsto 0).comp
    (growing_tilt_window_log_tendsto m l s rho u w B hl hw)).sub_const 1).mul_const
      (exp (2*((m:ℝ)+1)*u^2*B^2+(m:ℝ)*log 2/2))
  have hcount := (fourth_power_gaussian_tail_tendsto (a*tau-2*nu*a^2) hslack).const_mul
    (((m:ℝ)+1)*2*C0*exp (2*nu*B^2))
  have harg : Tendsto (fun r : ℝ => (rho^2/8)*r^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2≠0)).const_mul_atTop (by positivity)
  have hg := (tendsto_exp_neg_atTop_nhds_zero.comp harg).const_mul
    (exp (2*((m:ℝ)+1)*u^2*B^2+(m:ℝ)*log 2/2))
  have hgauss : Tendsto (fun r : ℝ => exp (2*((m:ℝ)+1)*u^2*B^2+(m:ℝ)*log 2/2-(rho*r)^2/8)) atTop (𝓝 0) := by
    apply (show Tendsto (fun r : ℝ => exp (2*((m:ℝ)+1)*u^2*B^2+(m:ℝ)*log 2/2)*exp (-((rho^2/8)*r^2))) atTop (𝓝 0) by simpa using hg).congr
    intro r
    rw [← exp_add]
    congr 1
    ring
  simpa only [exp_zero,sub_self,zero_mul,mul_zero,add_zero,growingTiltBudget] using (hcentral.add hcount).add hgauss

/-- The finite-sample budget is bounded by the vanishing growing-window budget.
The inverse conditioning bound is available from `conditioningMass_inv_le`. -/
theorem uniformTiltError_le_growingTiltBudget (m N : ℕ)
    (l s rho u w B nu a tau C0 r penalty : ℝ)
    (hr : 0<r) (hnu : 0≤nu) (hN : (N:ℝ)≤nu*r^8)
    (hpenalty : 0<penalty) (hcond : 1/penalty≤C0*r^4) :
    uniformTiltError m N (l*r^8) (s*r^8) (rho*r) (u*r^4) (w*r^8)
      (B/r^4) (a/r^3) (tau*r^5) penalty≤growingTiltBudget m l s rho u w B nu a tau C0 r := by
  have hquad : (u*r^4)^2*(B/r^4)^2=u^2*B^2 := by field_simp
  have hgauss : 2*((m:ℝ)+1)*(u*r^4)^2*(B/r^4)^2=2*((m:ℝ)+1)*u^2*B^2 := by
    calc _ = 2*((m:ℝ)+1)*((u*r^4)^2*(B/r^4)^2) := by ring
         _ = _ := by rw [hquad]; ring
  have halg : nu*r^8*(B/r^4+a/r^3)^2-(a/r^3)*(tau*r^5)=
      nu*(B+a*r)^2-a*tau*r^2 := by field_simp
  have hexp : (N:ℝ)*(B/r^4+a/r^3)^2-(a/r^3)*(tau*r^5)≤
      2*nu*B^2-(a*tau-2*nu*a^2)*r^2 := by
    calc _ ≤ nu*r^8*(B/r^4+a/r^3)^2-(a/r^3)*(tau*r^5) :=
           sub_le_sub_right (mul_le_mul_of_nonneg_right hN (sq_nonneg _)) _
         _ = nu*(B+a*r)^2-a*tau*r^2 := halg
         _ ≤ _ := by nlinarith [mul_nonneg hnu (sq_nonneg (B-a*r))]
  have htail : ((m:ℝ)+1)*2*exp ((N:ℝ)*(B/r^4+a/r^3)^2-(a/r^3)*(tau*r^5))/penalty≤
      ((m:ℝ)+1)*2*C0*exp (2*nu*B^2)*(r^4*exp (-(a*tau-2*nu*a^2)*r^2)) := by
    calc _ = (((m:ℝ)+1)*2*exp ((N:ℝ)*(B/r^4+a/r^3)^2-(a/r^3)*(tau*r^5)))*(1/penalty) := by ring
         _ ≤ (((m:ℝ)+1)*2*exp (2*nu*B^2-(a*tau-2*nu*a^2)*r^2))*(C0*r^4) := by
           apply mul_le_mul
           · gcongr
           · exact hcond
           · positivity
           · positivity
         _ = _ := by
           rw [exp_sub,show -(a*tau-2*nu*a^2)*r^2= -((a*tau-2*nu*a^2)*r^2) by ring,exp_neg]
           ring
  unfold uniformTiltError growingTiltBudget
  rw [hgauss]
  linarith [htail]

/-- The conditioning penalty has exactly the polynomial growth allowed by the
vanishing budget; no exponential moment or tail hypothesis is needed. -/
theorem conditioningMass_inv_scaled {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (K : ℕ) [Nonempty (BlockSample n K)]
    (hK0 : 0<K) (hKN : K<∑ i,n i)
    (p q nu r : ℝ) (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p)
    (hnu : 0≤nu) (hN : ((∑ i,n i:ℕ):ℝ)≤nu*r^8) :
    1/conditioningMass n K p q≤exp (1/4)*sqrt (2*π*nu*p*q)*r^4 := by
  apply (conditioningMass_inv_le n K hK0 hKN p q hp hq hpq hK).trans
  have hs : sqrt (2*π*((∑ i,n i:ℕ):ℝ)*p*q)≤sqrt (2*π*nu*p*q)*r^4 := by
    calc _ ≤ sqrt ((2*π*nu*p*q)*(r^4)^2) := by
           apply sqrt_le_sqrt
           have h := mul_le_mul_of_nonneg_left hN (show 0≤2*π*p*q by positivity)
           nlinarith only [h]
         _ = _ := by rw [sqrt_mul (by positivity),sqrt_sq (by positivity)]
  calc _ ≤ exp (1/4)*(sqrt (2*π*nu*p*q)*r^4) := mul_le_mul_of_nonneg_left hs (exp_nonneg _)
       _ = _ := by ring

/-- The common budget for the actual conserved law is bounded by an explicitly
vanishing function on the growing-window schedule. -/
theorem conserved_uniformTiltError_le_growing {m K : ℕ} (n : Fin (m+1) → ℕ)
    [Nonempty (BlockSample n K)] (hK0 : 0<K) (hKN : K<∑ i,n i)
    (p q l s rho u w B nu a tau r : ℝ)
    (hp : 0<p) (hq : 0<q) (hpq : p+q=1)
    (hK : (K:ℝ)=((∑ i,n i:ℕ):ℝ)*p)
    (hr : 0<r) (hnu : 0≤nu) (hN : ((∑ i,n i:ℕ):ℝ)≤nu*r^8) :
    uniformTiltError m (∑ i,n i) (l*r^8) (s*r^8) (rho*r) (u*r^4) (w*r^8)
      (B/r^4) (a/r^3) (tau*r^5) (conditioningMass n K p q)≤
      growingTiltBudget m l s rho u w B nu a tau (exp (1/4)*sqrt (2*π*nu*p*q)) r :=
  uniformTiltError_le_growingTiltBudget m (∑ i,n i) l s rho u w B nu a tau _ r _ hr hnu hN
    (conditioningMass_pos n K p q hp hq)
    (conditioningMass_inv_scaled n K hK0 hKN p q nu r hp hq hpq hK hnu hN)

end
end OptimalQuadrature.LeCamBlock
