/-
The Tambara–Yamagami category of a bicharacter and a square root of the order of the group.
-/
import Canon.TambaraYamagami.Basic

/-!
# The Tambara–Yamagami category `TY(G, q, r)`

The Tambara–Yamagami categories of a finite abelian group `G` are often indexed by pairs
`(q, r)` of a non-degenerate symmetric bicharacter `q` of `G` and a square root `r` of the
order of `G`, where `Canon.TambaraYamagami.Basic` indexes them by the pairs `(χ, τ)` with
`τ² |G| = 1`. The two are related by `χ = q` and `τ = 1 / r`.

* `CategoryTheory.TambaraYamagami.rootCategory q hsymm hnd r hr`: the category `TY(G, q, r)`.
-/

universe u v

open CategoryTheory

namespace TambaraYamagami

variable {k : Type v} [Field k] [CharZero k] {G : Type u} [CommGroup G] [Fintype G]

/-- The parameters `(χ, τ) = (q, r⁻¹)` of a symmetric non-degenerate bicharacter `q` of a finite
abelian group `G` and a square root `r` of the order of `G`, in a field of characteristic
zero. -/
def Datum.ofRoot (q : G →* G →* kˣ) (hsymm : ∀ g h, q g h = q h g)
    (hnd : ∀ g, (∀ h, q g h = 1) → g = 1) (r : k) (hr : r ^ 2 = (Fintype.card G : k)) :
    Datum k G where
  χ := q
  symm := hsymm
  nondegenerate := hnd
  τ := r⁻¹
  tau_sq := by
    rw [inv_pow, hr]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end TambaraYamagami

namespace CategoryTheory.TambaraYamagami

variable {k : Type v} [Field k] [CharZero k] {G : Type u} [CommGroup G] [Fintype G]
  [DecidableEq G]

/-- The **Tambara–Yamagami category** `TY(G, q, r)` of a finite abelian group `G`, a symmetric
non-degenerate bicharacter `q : G × G → kˣ` and a square root `r` of the order of `G`, as a
`k`-linear monoidal category: the type of its objects with its category structure, the additive
and the `k`-linear structure of its morphisms, and its monoidal structure.

It is the category `TambaraYamagami.TY` of the parameters `χ = q` and `τ = r⁻¹`. Up to
isomorphism its simple objects are the elements `g` of `G` and one more object `X`, with
`g ⊗ h ≅ gh`, `g ⊗ X ≅ X ≅ X ⊗ g` and `X ⊗ X ≅ ⨁ g`; the unit object is the identity of `G`;
and between the standard inclusions and projections of the summands of the tensor products of
simple objects the associativity isomorphisms are identities, except that `α_{g,X,h}` is
`q(g, h)`, `α_{X,g,X}` is `q(g, h)` on the summand `h`, and `α_{X,X,X}` has the entries
`r⁻¹ q(g, h)⁻¹`.

Convention: the field is any field of characteristic zero, where the source has the complex numbers; as for `TambaraYamagami.TY`, the model is not skeletal: an object is any finite family of simple objects and zero objects, and the unit constraints are the evident isomorphisms.

See more: naidu-rowell-finiteness-property p.16 -/
noncomputable def rootCategory (q : G →* G →* kˣ) (hsymm : ∀ g h, q g h = q h g)
    (hnd : ∀ g, (∀ h, q g h = 1) → g = 1) (r : k) (hr : r ^ 2 = (Fintype.card G : k)) :
    Σ (C : Type (u + 1)) (_ : Category.{max u v} C) (_ : Preadditive C) (_ : Linear k C),
      MonoidalCategory C :=
  TambaraYamagami.TY (TambaraYamagami.Datum.ofRoot q hsymm hnd r hr)

section Instances

variable (q : G →* G →* kˣ) (hsymm : ∀ g h, q g h = q h g)
  (hnd : ∀ g, (∀ h, q g h = 1) → g = 1) (r : k) (hr : r ^ 2 = (Fintype.card G : k))

noncomputable instance rootCategory.category :
    Category.{max u v} (rootCategory q hsymm hnd r hr).1 :=
  (rootCategory q hsymm hnd r hr).2.1

noncomputable instance rootCategory.preadditive :
    Preadditive (rootCategory q hsymm hnd r hr).1 :=
  (rootCategory q hsymm hnd r hr).2.2.1

noncomputable instance rootCategory.linear : Linear k (rootCategory q hsymm hnd r hr).1 :=
  (rootCategory q hsymm hnd r hr).2.2.2.1

noncomputable instance rootCategory.monoidalCategory :
    MonoidalCategory (rootCategory q hsymm hnd r hr).1 :=
  (rootCategory q hsymm hnd r hr).2.2.2.2

instance rootCategory.monoidalPreadditive :
    MonoidalPreadditive (rootCategory q hsymm hnd r hr).1 :=
  TambaraYamagami.TY.monoidalPreadditiveB _

instance rootCategory.monoidalLinear : MonoidalLinear k (rootCategory q hsymm hnd r hr).1 :=
  TambaraYamagami.TY.monoidalLinear _

end Instances

end CategoryTheory.TambaraYamagami
