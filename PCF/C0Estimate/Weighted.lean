module

public import PCF.C0Estimate.ScalarComparison

/-! Compatibility exports for the original flow namespace. -/

public section
namespace PCF.Flow

export PCF.Estimates (exp_bound_of_deriv entropy_growth_of_deriv logMoment_decay_of_deriv
  logMoment_finite_bound logMoment_window_bound)

end PCF.Flow
