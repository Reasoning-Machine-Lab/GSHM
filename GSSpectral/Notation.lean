module

public import GSSpectral.Defs

/-!
# Canonical notations of the project

The only place where project notations are declared (CLAUDE.md §4). Each notation is
`scoped` in `GSSpectral` (active inside `namespace GSSpectral` or after
`open scoped GSSpectral`), has precedence `max`, and gets the `app_unexpander` that `notation`
generates automatically (its right side is a constant applied to the notation's variables), so
goals and `#check` print the notation, also when applied to further arguments (`Ψ̂[D] j x`).

| Notation   | Meaning        | Blueprint        |
|------------|----------------|------------------|
| `Ψ̂[D] j`   | `D.Ψ j`        | `\Ps j`          |
| `Θ̂[D] j`   | `D.Θ j`        | `\Th j`          |
| `ρ[D] j`   | `D.ρ j`        | `\rho_j`         |
-/

@[expose] public section

namespace GSSpectral

/-- `Ψ̂[D] j` : the cutoff `Ψ_j` of the Littlewood–Paley data `D` (blueprint `\Ps j`). -/
scoped notation:max "Ψ̂[" D "] " j:max => LPData.Ψ D j

/-- `Θ̂[D] j` : `Θ_j = Ψ_{j-1} + Ψ_j + Ψ_{j+1}` for the data `D` (blueprint `\Th j`). -/
scoped notation:max "Θ̂[" D "] " j:max => LPData.Θ D j

/-- `ρ[D] j` : the scale `ρ_j` of band `j` in the endpoint data `D` (blueprint `\rho_j`). -/
scoped notation:max "ρ[" D "] " j:max => EndpointData.ρ D j

end GSSpectral
