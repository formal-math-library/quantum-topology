/-
Equivalences of tricategories.
-/
import Canon.StatementNotions.Trifunctor

/-!
# Equivalences of tricategories

* `StatementNotions.AreEquivalent`: equivalent objects of a tricategory.
* `StatementNotions.Trifunctor.IsTriequivalence`: trifunctors that are equivalences of tricategories.
-/

universe w v u w' v' u' u₀ uO

open CategoryTheory Opposite CobordismLurie LabelledSimplex AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions

/-- Two objects `a` and `b` of a tricategory are *equivalent* if there are 1-morphisms between them
whose two composites are equivalent to the identities of `a` and `b`.

See more: bdh-conformal-nets-v p.10 -/
def AreEquivalent {𝒯 : AlgebraicTricategory.{w', v', u', u₀}} (a b : 𝒯.Obj) : Prop :=
  ∃ (f : 𝒯.Hom a b) (g : 𝒯.Hom b a),
    Bicategory.Equivalent _ (compObj 𝒯.comp f g) (idObj 𝒯.id a) ∧
      Bicategory.Equivalent _ (compObj 𝒯.comp g f) (idObj 𝒯.id b)

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}}
  {𝒯 : AlgebraicTricategory.{w', v', u', u₀}}

/-- A trifunctor is an *equivalence of tricategories*, or triequivalence, if it is a biequivalence
on the bicategory of arrows between any two objects, and every object of the target is equivalent to
a value.

See more: bdh-conformal-nets-v p.10
Convention: the source is a tricategory in Segal form, as for every `Trifunctor`, and its Segal condition is not used and not asked; a triequivalence is a trifunctor with these two properties, so no inverse is chosen. -/
structure Trifunctor.IsTriequivalence (E : Trifunctor D 𝒯) : Prop where
  /-- It is a biequivalence on arrows. -/
  isEquivalence_hom (a b : O) :
    (E.hom (pair a b) (i := 0) (j := 1) (Fin.zero_le 1)).IsEquivalence
  /-- It reaches every object up to equivalence. -/
  exists_areEquivalent (c : 𝒯.Obj) : ∃ a, AreEquivalent (E.obj a) c

end StatementNotions
