/-
The first symmetric product of a Riemann surface.
-/
import Canon.Lemmas.Links3.HeegaardFloer.OneEntryTuples
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The first symmetric product of a Riemann surface

The points of the first symmetric product of a Riemann surface are the unordered tuples with one
entry. So it is the surface itself, also as a complex manifold.

## Main definition

* `Published3.symmetricProductOne S`: the biholomorphic map from `S` to `Sym¹(S)`.
-/

namespace Published3

open scoped Manifold ContDiff

open SymmetricProductSpace

/-- The **identification of a Riemann surface `S` with its first symmetric product** `Sym¹(S)`: the
biholomorphic map that sends a point of `S` to the unordered tuple with this one entry.

See more: standard textbooks -/
noncomputable def symmetricProductOne (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] :
    S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯ SymmetricProductSpace S 1 where
  toEquiv := .ofBijective (fun x => mk fun _ => x) bijective_mk_const
  contMDiff_toFun := contMDiff_mk_const
  contMDiff_invFun := contMDiff_entry (Equiv.ofBijective _ bijective_mk_const).symm_apply_apply

end Published3
