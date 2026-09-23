import OptimalQuadrature.LeCamFullContinuum
import OptimalQuadrature.LeCamGaussianGridRandomization
import OptimalQuadrature.LeCamCosecantCorrection
import OptimalQuadrature.LeCamGaussianEnergyAffinity
import OptimalQuadrature.LeCamCosecantSpectralSchedule

/-!
# Uniform conserved binary-to-continuum equivalence

For one fixed bounded Lipschitz score ball, the actual fine-grid conserved
binary experiment is uniformly equivalent to one fixed infinite Gaussian
sequence on the certified balanced diagonal design (occupied fraction 1/2).

`full_continuum_leCam_equivalence` supplies two parameter-independent
randomizations with error tending to zero. Its proof discharges score
discretization, exact count reconstruction, the finite local limit, whitening,
compatible integral coordinates, Gaussian normalization, and uniform tails.
`continuumEnergy_eq_centeredL2` identifies the limiting energy exactly.

The diagonal schedule is selected from proved eventual thresholds; it is
an existence theorem, not a practical numerical sample-size bound. See
`LeCamFullContinuum.md` for the precise model and scope.
-/
