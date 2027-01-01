import LCMA

/- Import the elliptic library on its own. These interfaces are used
by families of metrics before an evolution is chosen. -/
set_option autoImplicit false
set_option warningAsError true

#check Kahler.pointExtension_scaled
#check Kahler.ComplexCover.pointL2
#check LCMA.CoverEstimates.of_smooth
#check LCMA.UniformResolvent.traceEstimate
#check LCMA.UniformDecay.poissonHolder
#check LCMA.SmoothClass.estimates
#print axioms LCMA.UniformResolvent.traceEstimate
