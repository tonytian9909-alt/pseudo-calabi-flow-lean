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
#print PCF.Flow.FormLimitReferences
#check PCF.Flow.FormLimitReferences.toLocal
#check PCF.Flow.GlobalReferences.poisson
#check PCF.Flow.TangentFlow.curvaturePath
#check PCF.Flow.TangentFlow.potential_iff
#check PCF.Flow.TangentLimit.potential_iff
#check Kahler.ComplexCover.Form.LocallyKahler.properModulo_iff
#check Kahler.ComplexCover.Form.LocallyKahler.unitWedge_mass
#check Kahler.ComplexCover.Form.LocallyKahler.energySlice_eq
#check Kahler.ComplexCover.Form.LocallyKahler.kEnergy_eq
#check Kahler.ComplexCover.Form.LocallyKahler.lengthsL1_eq
#check Kahler.ComplexCover.Form.LocallyKahler.orbitSlice_eq
#check Kahler.ComplexCover.Form.LocallyKahler.orbitDistance_eq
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

#print Kahler.ComplexCoordinates.IsRealVolumeSolution
#print Kahler.ComplexCover.Form.RealVolume
#print Kahler.ComplexCover.Form.PositiveSlopeVolume
#check Kahler.ComplexCover.Form.positiveSlopeVolume_iff_yauEquation
#check PCF.Flow.manifold_curve_of_volume
#check PCF.Flow.manifold_higher_of_volume
#check PCF.Flow.CoverModel.Analysis.extend_of_scalar_defect
#check PCF.Flow.CoverModel.Analysis.extend_of_ricci
#check PCF.Flow.CoverModel.Analysis.ricci_window

#check Kahler.ComplexCover.RealFrame.volume_iff
#check Kahler.ComplexCover.modelAtlas_smooth
#check Kahler.ComplexCover.modelJ_chart
#check Kahler.ComplexCover.Form.modelOmega_chart
#check Kahler.ComplexCover.Form.IsKahler.modelTangentMetric_smooth
#check Kahler.ComplexCover.Form.IsKahler.modelMetric_riemannian
