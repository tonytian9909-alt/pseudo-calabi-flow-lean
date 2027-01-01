module

public import Kahler.Modulus

/-! # Common moduli of continuity and uniform approximation

Cheng–Tian, Definition 4.3. -/

public section
namespace PCF.ContinuationEstimates

export Kahler (Modulus Near CommonModulus)

namespace Modulus
export Kahler.Modulus (mk at_zero zero monotone nonneg radius)
end Modulus

namespace CommonModulus
export Kahler.CommonModulus (mono of_power)
end CommonModulus

end PCF.ContinuationEstimates
