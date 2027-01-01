# Shared Kähler geometry and analysis

The flow and the elliptic theory use the same geometric definitions. Modules here can be imported individually. They do not import `LCMA` or `PCF`.

| Topic | Modules |
| --- | --- |
| Compact complex manifolds, Hermitian metrics and finite covers | [ManifoldHermitian](ManifoldHermitian.lean) · [ManifoldKahler](ManifoldKahler.lean) · [ComplexCover](ComplexCover.lean) |
| Potentials, Monge–Ampère measures and envelopes | [MongeAmpere](MongeAmpere) · [Pluripotential](Pluripotential) |
| Covariant derivatives and coordinate norms | [Covariant](Covariant) · [HolderSpaces](HolderSpaces) |
| Heat equations, parabolic regularity and Sobolev inequalities | [Heat](Heat) · [Parabolic](Parabolic) · [Sobolev](Sobolev) |
| Weighted $\bar\partial$ estimates and product geometry | [Dbar](Dbar) · [ProductGeometry](ProductGeometry) |
| Energies, the $d_1$ distance and properness modulo automorphisms | [Energy](Energy) · [PathDistance](PathDistance) · [FormProper](FormProper.lean) |

Examples of reusable results include the [Levi form and complex Hessian pairing](UpperClassical.lean), [equivalence of PSH conventions](Pluripotential/ExtensionPSH.lean) and [weighted point extension](Dbar/ChartPointExtension.lean). See the [library comparison](../PCF/Dependencies.md) for normalizations and the [hypothesis table](../PCF/Release.md) for the sources used by the main theorem. Each Lean declaration specifies its precise assumptions.
