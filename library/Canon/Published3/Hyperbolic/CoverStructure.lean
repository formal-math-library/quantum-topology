/-
The covering of a complete hyperbolic 3-manifold that belongs to a subgroup of its group.
-/
import Canon.Hyperbolic.Manifold

/-!
# Coverings of complete hyperbolic 3-manifolds

Let `X = H³/Γ` be a complete hyperbolic 3-manifold and `Δ` a subgroup of `Γ`.  Then `Δ` acts freely
and properly discontinuously on `H³` as well, and `H³/Δ` is a complete hyperbolic 3-manifold, the
covering of `X` with the fundamental group `Δ`.

## Main definitions

* `Published3.hyperbolicCover S Δ hΔ`: the complete hyperbolic structure on `H³/Δ`.
-/

open Hyperbolic

namespace Published3

/-- The **hyperbolic covering corresponding to a subgroup**.  Let `S` be a complete hyperbolic
structure that presents the space `X` as the orbit space `H³/Γ`, and let `Δ` be a subgroup of `Γ`.
The value is the complete hyperbolic structure on the orbit space `H³/Δ`, which covers `X`, by the
group `Δ`.

See more: purcell-hyperbolic-knot-theory p.73
See more: purcell-hyperbolic-knot-theory p.99
Convention: the covering space is given as the orbit space of H³ by the subgroup of the holonomy group, its projection to `X` sending the orbit under `Δ` to the orbit under `Γ`. -/
noncomputable def hyperbolicCover {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    (Δ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (hΔ : Δ ≤ S.Γ) :
    CompleteStructure (MulAction.orbitRel.Quotient Δ UpperHalfSpace) where
  Γ := Δ
  free g hg := S.free g (hΔ hg)
  properlyDiscontinuous c r :=
    (S.properlyDiscontinuous c r).subset fun _ hg => ⟨hΔ hg.1, hg.2⟩
  homeomorph := Homeomorph.refl _

end Published3
