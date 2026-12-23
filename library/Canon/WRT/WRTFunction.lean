/-
The WRT function of an integral homology sphere.
-/
import Canon.WRT.HomologySphereValue

/-!
# The WRT function of an integral homology sphere

The invariants `τ_ζ(M)` of Witten, Reshetikhin and Turaev of an integral homology sphere `M` at
the roots of unity `ζ` make up one function on the set `𝒵` of all roots of unity, the WRT
function of `M`.  At `ζ = 1` it takes the value `1`.

The invariant `τ_ζ(M)` is the relation `WRT.IsHomologySphereValue`, so the notion here is a
relation as well: a map on `𝒵` is a WRT function of `M` when each of its values is a value of
`τ_ζ(M)`.

## Main definitions

* `WRT.IsWRTFunction M o τ`: the map `τ : 𝒵 → ℂ` is a WRT function of the integral homology
  sphere `M`, oriented by `o`.
-/

open scoped Manifold ContDiff

namespace WRT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The map `τ` from the set `𝒵` of all complex roots of unity to the complex numbers is a WRT
function of the integral homology sphere `M` with the orientation `o`: it sends every root of
unity `ζ` to a value of the invariant `τ_ζ(M)` of Witten, Reshetikhin and Turaev of `M` at `ζ`,
the relation `WRT.IsHomologySphereValue ζ M o`.  So `τ 1 = 1`, and `τ_r(M)` is the value of `τ`
at `exp(2πi/r)`.  The set `𝒵` is the set of the complex numbers of finite multiplicative order.

See more: habiro-unified-wrt p.1
See more: habiro-unified-wrt p.1
Convention: a relation, as `τ_ζ(M)` is one: that an integral homology sphere has a value at every root of unity, and one only, are theorems; a manifold that is no integral homology sphere has no WRT function. -/
def IsWRTFunction (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (τ : {ζ : ℂ // IsOfFinOrder ζ} → ℂ) : Prop :=
  ∀ ζ : {ζ : ℂ // IsOfFinOrder ζ}, IsHomologySphereValue (ζ : ℂ) M o (τ ζ)

end WRT
