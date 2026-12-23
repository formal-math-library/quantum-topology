/-
Decorated cobordisms with a reparametrised incoming end.
-/
import Canon.Lemmas.CGP.RelabelIn
import Canon.Published2.DecoratedSurface.DiffeoOperations

/-!
# Reparametrising the incoming end of a decorated cobordism

The boundary of a decorated cobordism from `S` to `T` is parametrised by the surfaces of `S` and
`T`.  Composed with a diffeomorphism that carries the decorations, the parametrisation of the
incoming end becomes one by another decorated surface.

## Main definitions

* `Published2.DecoratedCobordism.reparamIn M f hf`: for a diffeomorphism `f` from `S'` onto `S`
  that carries the decorations, the decorated cobordism `M` from `S` to `T` as one from `S'` to
  `T`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.DecoratedCobordism

open DecoratedSurface

variable {r : ℕ} [NeZero r] {S S' T : CGP.DecoratedSurface r}

/-- The decorated cobordism `M` from `S` to `T` with its **incoming end reparametrised** by a
diffeomorphism `f` from the surface of `S'` onto that of `S` that carries the decorations: the same
manifold with the same ribbon graph, cohomology class and integer, as a decorated cobordism from
`S'` to `T`, where a point `x` of `S'` is the point `f x` of the incoming end.

See more: bcgp-non-semisimple-tqft p.13 -/
def reparamIn (M : CGP.DecoratedCobordism S T)
    (f : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) (hf : CarriesDecorations S' S f) :
    CGP.DecoratedCobordism S' T :=
  M.relabelIn f hf.preserves hf.image_marks hf.base_mem hf.isPullbackOn

end Published2.DecoratedCobordism

end
