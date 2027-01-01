module

public import PCF.Dissipation.IntegralIdentity

/-! Compatibility exports for the original flow namespace. -/

public section
namespace PCF.Flow

export PCF.Estimates (energy_antitone energy_has_limit dissipation_times)

end PCF.Flow
