import OptimalQuadrature.LeCamUniformTiltedGlobal

/-! Vanishing central error uniformly over bounded standardized linear tilts. -/
namespace OptimalQuadrature.LeCamBlock
open Real Filter
open scoped Topology
noncomputable section

/-- With counts of order `r²` and tilt coefficients bounded by `B/r`, the
whole-window tilted relative error tends to zero. This includes the lattice
versus continuous score error, not merely the untilted local limit. -/
theorem tilted_window_rate_tendsto (m : ℕ) (l s R u w B : ℝ)
    (hl : 0<l) (hw : 0<w) :
    Tendsto (fun r : ℝ => exp (windowLogError m (l*r^2) (s*r^2) R (u*r) (w*r^2)+
      ((m:ℝ)+1)*(B/r)*(((m:ℝ)+1)/2))-1) atTop (𝓝 0) := by
  have hcell : Tendsto (fun r : ℝ => ((m:ℝ)+1)*(B/r)*(((m:ℝ)+1)/2)) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => (((m:ℝ)+1)*B*(((m:ℝ)+1)/2))/r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    convert h using 1
    funext r
    ring
  have h := ((Real.continuous_exp.tendsto 0).comp
    (by simpa using (windowLogError_scaled_tendsto m l s R u w hl hw).add hcell)).sub_const 1
  simpa using h

end
end OptimalQuadrature.LeCamBlock
