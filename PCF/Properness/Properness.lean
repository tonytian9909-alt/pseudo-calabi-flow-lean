module

public import PCF.Properness.OrbitSelection

/-! Compatibility exports for the flow namespace. -/

public section
namespace PCF.Flow

export PCF.Estimates (orbitDist ProperModulo orbitDist_nonneg orbitDist_le
  exists_approx_gauge transition_displacement inverse_displacement)

namespace ProperModulo
export PCF.Estimates.ProperModulo (sublevel_bound exists_gauges exists_gauges_one
  gauges_of_antitoneOn)
end ProperModulo
end PCF.Flow
