import PCF.Main

/- Public surface of the standalone archive. Each command must resolve
with the one import above. Read the types as well as the axiom report. -/
set_option autoImplicit false
set_option warningAsError true

#check PCF.Flow.manifold_global_and_limit
#check PCF.Flow.manifold_curve_global_and_limit
#check PCF.Flow.manifold_higher_global_and_limit
#print PCF.Flow.GlobalReferences
#print PCF.Flow.LimitReferences
#print LCMA.SpatialInputs
#print LCMA.HeatTheory
#print PCF.Flow.MetricPath
#print PCF.Flow.MetricEquationAt
#print PCF.Flow.TangentFlow
#check PCF.Flow.TangentFlow.unique_potential
#check PCF.Flow.TangentFlow.mixed_normalized
#check PCF.Flow.TangentFlow.curvatureAt
#print PCF.Flow.CurvatureAt
#print PCF.Flow.PressureFlowWith
#print PCF.Flow.MovingPressure
#print Kahler.ComplexCover.Form.ProperModulo
#print PCF.Flow.TangentLimit
#check PCF.Flow.TangentLimit.mixed_normalized
#print PCF.Flow.tangentFormNorm
#print Kahler.ComplexCover.BallReference
#print Kahler.ComplexCover.Potential.RiemannianHeat
#print Kahler.ComplexCover.LiYauReference
#check Kahler.pointExtension_chart
#check Kahler.pointExtension_scaled
#check Kahler.ComplexCover.pointL2
#check Kahler.ComplexCoordinates.gram_pairing_eq_leviForm
#print Kahler.DemaillyC2
#print Kahler.ComplexCover.LiSchoen
#print Kahler.Schauder.Lunardi
#print Kahler.ComplexCover.Potential.NashSobolevAt
#print Kahler.ComplexCover.Potential.ChenHeReference
#print Kahler.ComplexCover.Form.YauEquation
#print Kahler.ComplexCover.Form.DarvasPathBound
#print Kahler.ComplexCover.Form.BermanMinimum
#print Kahler.ComplexCover.Form.BermanUniqueness
