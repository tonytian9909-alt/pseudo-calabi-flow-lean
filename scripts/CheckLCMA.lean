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
#check LCMA.ChartResolvent.distanceCriterion
#check LCMA.BoundedRelativePSH.exists_unique_power
#check LCMA.UniformWeakEstimates.boundedNormalizedSource
#check LCMA.UniformWeakEstimates.boundedPower
#check LCMA.UniformWeakEstimates.continuousPower
#check LCMA.UniformWeakEstimates.truncation
#check LCMA.UniformWeakEstimates.conditionA
#check LCMA.UniformWeakEstimates.superPotential
#check LCMA.SuperTest.comparison
#check LCMA.SuperTest.holder_iff_error
#check LCMA.SuperTest.prescribed_iff
#check LCMA.SuperTest.seminorm_identity
#check LCMA.MixedStrictness.square_example
#check LCMA.LogSharpness.proposition_5_24

-- Elliptic statements added in the source-based formulation.
#check Kahler.measure_le_of_integral_smooth
#check LCMA.lcmaTest_chart_deriv
#check LCMA.lcmaTest_volume_deriv
#check LCMA.lcmaTest_eventually_positive
#check LCMA.lcmaTest_symm
#check LCMA.lcmaTest_mean
#check LCMA.lcmaTest_energy
#check LCMA.chartSolution_iff_smooth
#check LCMA.ChartSolution.of_classical
#check LCMA.ChartSolution.unique_ae
#check LCMA.normalized_solvable_iff
#check LCMA.shifted_iff_dual
#check LCMA.UniformWeakEstimates.classical_trace
#check LCMA.MixedEstimates.trace_norm
#check LCMA.SourceEstimates.solve_trace
#check LCMA.SourceEstimates.bounded_iff
#check LCMA.SourceEstimates.continuous_iff
#check LCMA.SourceEstimates.holder_iff
#check LCMA.ChartResolvent.distanceMomentCriterion
#check LCMA.distanceMomentCriterion
#check LCMA.firstMoment_isGreatest
#check LCMA.BoundedRelativePSH.exists_unique_mixed
#check LCMA.IsMixedMeasure.dominates_iff
#check LCMA.IsMixedMeasure.source_iff
#check LCMA.BoundedUnitPower.source_iff
#check LCMA.MixedEstimates.bounded_mixed
#check LCMA.MixedEstimates.continuous_mixed
#check LCMA.MixedEstimates.truncation_of_excess
#check LCMA.SourceEstimates.solve_L2
#check LCMA.SourceEstimates.solve_lp
#check LCMA.SourceEstimates.solve_mixed_lp
#check LCMA.UniformSourceEstimates.solve_conditionA
#check LCMA.UniformSourceEstimates.solve_higher_log
#check LCMA.LogSharpness.prescribed_moment
#check LCMA.SuperEstimates.lipschitz_iff
#check LCMA.SuperEstimates.quotient_identity
#check LCMA.SuperEstimates.sharp_attained
#check LCMA.SuperEstimates.dualSeminorm_eq_top_iff
