/-
The root and the level of the upper wall of the Weyl alcove at a root of unity.
-/
import Canon.RootSystem.Highest

/-!
# The upper wall of the fundamental alcove

Let `C` be the Cartan datum of a simple Lie algebra with lacing number `D`, and let `ℓ` be the
order of the square of the parameter of its quantum group.  The fundamental alcove of the affine
Weyl group at `ℓ` lies in the dominant chamber, and exactly one of its walls is not a wall of that
chamber.  This upper wall is orthogonal to the highest root `θ` if `D` divides `ℓ`, and to the
highest short root `φ` otherwise.

## Main definitions

* `Published.RootSystem.upperWallRoot`: the root `θ₀` to which the upper wall is orthogonal.
* `Published.RootSystem.upperWallLevel`: the value of `⟨x + ρ, θ₀^∨⟩` on the upper wall.
-/

namespace Published.RootSystem

variable {I : Type*} [Fintype I] (C : QuantumGroup.CartanDatum I)

/-- The root `θ₀` to which the upper wall of the fundamental alcove at `ℓ` is orthogonal: the
highest root if the lacing number divides `ℓ`, and the highest short root otherwise.  In the
simply laced types the two roots agree, and `θ₀` is the highest root for every `ℓ`.

See more: sawin-roots-of-unity p.18
Convention: `ℓ` is the `l′` of the source, the order of `q ^ 2`; a datum that is not indecomposable or not of finite type, which the source does not consider, may have no highest root or no highest short root, and the value is then `0`. -/
noncomputable def upperWallRoot (ℓ : ℕ) : I → ℤ :=
  if C.lacingNumber ∣ ℓ then C.highestRoot else C.highestShortRoot

/-- The level of the upper wall of the fundamental alcove at `ℓ`: the upper wall consists of the
points `x` with `⟨x + ρ, θ₀^∨⟩ = ℓ / D` if the lacing number `D` divides `ℓ`, and of those with
`⟨x + ρ, θ₀^∨⟩ = ℓ` otherwise, where `θ₀` is the root `upperWallRoot C ℓ`.

See more: sawin-roots-of-unity p.18
Convention: `ℓ` is the `l′` of the source, whose equation `⟨x + ρ, θ₀⟩ = l′` for the wall has the root itself, in the form with short roots of square length `2`, in the place of its coroot; as `θ = D θ^∨` and `φ = φ^∨` in that form, the coroot has the level `l′ / D` or `l′`. -/
noncomputable def upperWallLevel (ℓ : ℕ) : ℕ :=
  if C.lacingNumber ∣ ℓ then ℓ / C.lacingNumber else ℓ

end Published.RootSystem
