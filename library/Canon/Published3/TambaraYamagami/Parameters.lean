import Canon.Lemmas.Links3.TambaraYamagami.SimpleObject
import Canon.TambaraYamagami.FusionRing
import Canon.TensorCat.CategorificationEquivalence

/-!
# The parameters of a categorification of a Tambara–Yamagami fusion ring

The Tambara–Yamagami fusion ring `TY_G = ℤG ⊕ ℤX` of a finite abelian group `G` is categorified by
the categories `TY(G, χ, τ)`, whose simple objects `a ∈ G` and `m` stand for the basis elements `a`
and `X`.

## Main definitions

* `Published3.TambaraYamagami.HasParameters 𝒞 d`: the categorification `𝒞` of `TY_G` is that of the
  parameters `d = (χ, τ)`.
-/

universe w x v u

namespace Published3.TambaraYamagami

open CategoryTheory MonoidalCategory TensorCat
open _root_.TambaraYamagami (Datum TY FusionRing)

/-- A categorification `𝒞` of the Tambara–Yamagami fusion ring `TY_G = ℤG ⊕ ℤX` of a finite abelian
group `G`, that is a multifusion category with an isomorphism `i` from `TY_G` to its Grothendieck
ring, *has the parameters* `d = (χ, τ)` when it is the Tambara–Yamagami category `TY(G, χ, τ)` with
the evident names of its simple objects: some tensor equivalence from `TY(G, χ, τ)` to `𝒞` takes
each of the objects `a ∈ G` to an object with the class `i(a)`, and the object `m` to an object with
the class `i(X)`.

Convention: the parameters are the bicharacter `χ`, which is a symmetric isomorphism from `G` to its dual group, and the scalar `τ` with `τ² |G| = 1`, which is the choice of a sign.

See more: egno-tensor-categories p.96
See more: naidu-rowell-finiteness-property p.16 -/
def HasParameters {k : Type w} [Field k] {G : Type x} [CommGroup G] [Fintype G] [DecidableEq G]
    (𝒞 : Categorification.{w, x, v, u} k (FusionRing G)) (d : Datum k G) : Prop :=
  ∃ (F : (TY d).1 ⥤ 𝒞.carrier) (_ : F.Monoidal), IsTensorFunctor k F ∧ F.IsEquivalence ∧
    ∀ s : Option G, GrothendieckRing.mk (F.obj (simpleObj d s)) = 𝒞.iso ((FusionRing G).basis s)

end Published3.TambaraYamagami
