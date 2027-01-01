import ProofAudit
import LCMA
import PCF.Applications
import PCF.StaticEstimates

/- Audit the additional results independently of smooth long-time existence.
This also enumerates their actual Lean imports for the source archive. -/
set_option autoImplicit false
set_option warningAsError true
open Lean ProofAudit

run_cmd do
  let env ← getEnv
  for name in #[`PCF.Flow.manifold_volume_form, `PCF.Flow.manifold_window_moments,
      `PCF.Flow.CoverModel.ContactEstimates.contact_eq, `PCF.Flow.manifold_stability,
      `PCF.Flow.manifold_strong, `PCF.Flow.manifold_short_time, `PCF.Flow.manifold_lcma,
      `PCF.Flow.manifold_lcma_sources,
      `LCMA.lcmaTest_chart_deriv,
      `LCMA.lcmaTest_volume_deriv,
      `LCMA.lcmaTest_eventually_positive,
      `LCMA.lcmaTest_symm,
      `LCMA.lcmaTest_mean,
      `LCMA.lcmaTest_energy,
      `LCMA.chartSolution_iff_smooth,
      `LCMA.ChartSolution.of_classical,
      `LCMA.ChartSolution.unique_ae,
      `LCMA.normalized_solvable_iff,
      `LCMA.shifted_iff_dual,
      `LCMA.UniformWeakEstimates.classical_trace,
      `LCMA.MixedEstimates.trace_norm,
      `LCMA.SourceEstimates.solve_trace,
      `LCMA.SourceEstimates.bounded_iff,
      `LCMA.SourceEstimates.continuous_iff,
      `LCMA.SourceEstimates.holder_iff,
      `LCMA.ChartResolvent.distanceMomentCriterion,
      `LCMA.distanceMomentCriterion,
      `LCMA.firstMoment_isGreatest,
      `LCMA.BoundedRelativePSH.exists_unique_mixed,
      `LCMA.IsMixedMeasure.dominates_iff,
      `LCMA.IsMixedMeasure.source_iff,
      `LCMA.BoundedUnitPower.source_iff,
      `LCMA.MixedEstimates.bounded_mixed,
      `LCMA.MixedEstimates.continuous_mixed,
      `LCMA.MixedEstimates.truncation_of_excess,
      `LCMA.SourceEstimates.solve_L2,
      `LCMA.SourceEstimates.solve_lp,
      `LCMA.SourceEstimates.solve_mixed_lp,
      `LCMA.UniformSourceEstimates.solve_conditionA,
      `LCMA.UniformSourceEstimates.solve_higher_log,
      `LCMA.LogSharpness.prescribed_moment,
      `LCMA.SuperEstimates.lipschitz_iff,
      `LCMA.SuperEstimates.quotient_identity,
      `LCMA.SuperEstimates.sharp_attained,
      `LCMA.SuperEstimates.dualSeminorm_eq_top_iff,
      `PCF.Flow.manifold_lcma_lp, `PCF.Flow.manifold_lcma_curve_log,
      `PCF.Flow.manifold_lcma_higher_log, `LCMA.ChartResolvent.distanceCriterion,
      `LCMA.distanceCriterion, `LCMA.MixedSource.of_bounded_power,
      `LCMA.SuperTest.probe_bijective, `LCMA.SuperTest.norm_identity,
      `LCMA.SuperTest.oscillation_identity, `LCMA.SuperTest.comparison,
      `Kahler.Little.classical_endpoint_obstruction, `PCF.Flow.manifold_classical_short_time,
      `PCF.Flow.manifold_classical_initial, `PCF.Flow.manifold_classical_potential,
      `PCF.Flow.manifold_classical_flow,
      `PCF.Flow.manifold_classical_stability, `LCMA.UniformWeakEstimates.boundedPower,
      `LCMA.BoundedRelativePSH.exists_unique_power, `LCMA.UniformWeakEstimates.boundedNormalizedSource,
      `LCMA.UniformWeakEstimates.truncation, `LCMA.UniformWeakEstimates.continuousPower,
      `LCMA.UniformWeakEstimates.conditionA, `LCMA.SuperTest.bounded_iff,
      `LCMA.SuperTest.continuous_iff, `LCMA.SuperTest.holder_iff,
      `LCMA.SuperTest.holder_iff_error, `LCMA.SuperTest.prescribed_iff,
      `LCMA.SuperTest.dualDistance_eq_zero, `LCMA.SuperTest.seminorm_identity,
      `PCF.Flow.manifold_lcma_superpotential, `LCMA.MixedStrictness.product_no_power_bound,
      `LCMA.MixedStrictness.square_example, `LCMA.LogSharpness.quotient_example,
      `LCMA.LogSharpness.proposition_5_24,
      `LCMA.LogSharpness.potential_sharp, `LCMA.LogSharpness.potential_unbounded] do
    let some decl := env.checked.get.find? name | throwError "Missing {name}"
    unless decl.isTheorem do throwError "Expected theorem {name}"
  for (root, steps) in #[
      (`PCF.Flow.manifold_lcma_sources, #[
        `LCMA.UniformWeakEstimates.withSources, `LCMA.normalized_solvable_iff,
        `LCMA.shifted_iff_dual, `Kahler.ComplexCover.Potential.uniform_green]),
      (`LCMA.MixedEstimates.trace_norm, #[
        `LCMA.MixedEstimates.trace_source, `LCMA.ChartSolution.of_classical,
        `LCMA.holderSeminorm_le_iff]),
      (`LCMA.SourceEstimates.solve_trace, #[
        `LCMA.SourceEstimates.solve_L2, `LCMA.MixedEstimates.trace_source,
        `LCMA.MixedEstimates.pointwise_error]),
      (`LCMA.ChartResolvent.distanceMomentCriterion, #[
        `LCMA.ChartResolvent.distanceCriterion, `LCMA.firstMoment_isGreatest]),
      (`LCMA.MixedEstimates.continuous_mixed, #[
        `LCMA.IsMixedMeasure.dominates_iff, `Kahler.measure_le_of_integral_smooth,
        `LCMA.MixedEstimates.holder]),
      (`LCMA.UniformSourceEstimates.solve_conditionA, #[
        `LCMA.UniformWeakEstimates.conditionA, `LCMA.SourceEstimates.solve_L2]),
      (`LCMA.UniformSourceEstimates.solve_higher_log, #[
        `LCMA.memLp_two_of_log_moment, `LCMA.SourceEstimates.solve_L2]),
      (`LCMA.LogSharpness.prescribed_moment, #[
        `LCMA.LogSharpness.proposition_5_24, `LCMA.LogModulus.bad_pairs,
        `LCMA.LogSharpness.contract_moment]),
      (`LCMA.SuperEstimates.quotient_identity, #[
        `LCMA.SuperEstimates.bestBound_eq_dualSeminorm,
        `LCMA.SuperTest.dualSeminorm_le_iff]),
      (`PCF.Flow.manifold_classical_flow, #[
        `PCF.Flow.manifold_classical_potential,
        `PCF.Flow.CoverChart.c2Flow_of_solution]),
      (`PCF.Flow.manifold_lcma_superpotential, #[
        `LCMA.SmoothElliptic.of_gilbargTrudinger,
        `LCMA.SuperTest.comparison,
        `LCMA.SuperTest.seminorm_identity,
        `LCMA.Probe.holder_iff_dual]),
      (`LCMA.UniformWeakEstimates.boundedPower, #[
        `LCMA.MixedSource.of_bounded_power,
        `LCMA.BoundedUnitPower.dominates]),
      (`LCMA.UniformWeakEstimates.conditionA, #[
        `LCMA.KolodziejConditionA.normalized,
        `LCMA.ConditionA.exterior]),
      (`LCMA.ChartResolvent.distanceCriterion, #[
        `LCMA.ChartResolvent.distance_to_trace,
        `LCMA.ChartResolvent.trace_to_modulus]),
      (`LCMA.MixedStrictness.square_example, #[
        `LCMA.SquarePeriods.chart,
        `LCMA.MixedStrictness.cone_product_psh_at,
        `LCMA.MixedStrictness.product_mixed,
        `Kahler.memLp_of_power_domination]),
      (`LCMA.LogSharpness.proposition_5_24, #[
        `LCMA.LogSharpness.potential_sharp,
        `LCMA.LogSharpness.potential_unbounded,
        `LCMA.SmallQuotientBall.clipped_weak,
        `LCMA.SmallQuotientBall.directional_pairing]),
      (`LCMA.UniformWeakEstimates.truncation, #[
        `LCMA.MixedEstimates.power_truncation,
        `LCMA.MixedSource.of_bounded_power]),
      (`LCMA.BoundedUnitPower.of_psh, #[
        `LCMA.BoundedRelativePSH.regularize]),
      (`LCMA.BoundedRelativePSH.exists_unique_power, #[
        `LCMA.BoundedRelativePSH.regularize,
        `Kahler.ComplexCover.Potential.decreasing_probability,
        `Kahler.ComplexCover.Potential.Represents.aubinMabuchi_segment_bound,
        `Kahler.ComplexCover.Potential.DecreasesTo.common_segment_energy,
        `Kahler.weakProbabilityLimit]),
      (`PCF.Flow.manifold_volume_form, #[
        `PCF.Flow.DensityMoments.volume_form,
        `PCF.Flow.DensityMoments.Bounds.of_model]),
      (`PCF.Flow.manifold_window_moments, #[
        `PCF.Flow.DensityMoments.windows,
        `PCF.Flow.CoverModel.ContactEstimates.window_moments]),
      (`PCF.Flow.CoverModel.ContactEstimates.contact_eq, #[
        `Kahler.ComplexCover.Potential.DiNezzaTrapani.contactRestriction,
        `Kahler.ComplexCover.Potential.contactLaw_of_restriction]),
      (`PCF.Flow.manifold_lcma_higher_log, #[
        `Kahler.InverseCapacity.DomainMaximality.toLocal,
        `Kahler.InverseCapacity.boundedPSH.compactMaximal_iff_extended,
        `Kahler.InverseCapacity.ConnectedMaximality.toLocal])] do
    let deps := proofs env root
    for step in steps do
      unless deps.contains step do throwError "{root} no longer uses {step}"

run_cmd checkClosure `PCF.Applications fun n =>
  #[`PCF, `PCF.Main, `PCF.Projection].contains n
