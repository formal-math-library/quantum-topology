/-
The biholomorphism of symmetric products induced by a biholomorphism of Riemann surfaces.
-/
import Canon.Lemmas.Links2.SymmetricProduct.Biholomorphism

/-!
# Biholomorphisms of symmetric products

The symmetric product `Sym^d(S)` of a Riemann surface `S` is a complex manifold of dimension `d`,
whose points are the unordered `d`-tuples of points of `S`.  A biholomorphism `S → S'` sends
unordered tuples to unordered tuples, and in this way it gives a biholomorphism
`Sym^d(S) → Sym^d(S')`.

## Main definition

* `Published2.SymmetricProduct.biholomorphism f d`: the biholomorphism `Sym^d(f)`.
-/

open scoped Manifold ContDiff

namespace Published2.SymmetricProduct

/-- The **biholomorphism `Sym^d(S) → Sym^d(S')` of symmetric products induced by a biholomorphism**
`f : S → S'` of Riemann surfaces: it sends the unordered tuple `{x_1, …, x_d}` to
`{f(x_1), …, f(x_d)}`.

See more: standard textbooks -/
noncomputable def biholomorphism {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] (f : S ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') (d : ℕ) :
    SymmetricProductSpace S d ≃ₘ^ω⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d where
  toFun := SymmetricProductSpace.map f
  invFun := SymmetricProductSpace.map f.symm
  left_inv s := (SymmetricProductSpace.map_map _ _ s).trans
    ((SymmetricProductSpace.map_congr fun x _ => f.symm_apply_apply x).trans
      (SymmetricProductSpace.map_id' s))
  right_inv s := (SymmetricProductSpace.map_map _ _ s).trans
    ((SymmetricProductSpace.map_congr fun x _ => f.apply_symm_apply x).trans
      (SymmetricProductSpace.map_id' s))
  contMDiff_toFun := SymmetricProductSpace.contMDiff_map f d
  contMDiff_invFun := SymmetricProductSpace.contMDiff_map f.symm d

end Published2.SymmetricProduct
