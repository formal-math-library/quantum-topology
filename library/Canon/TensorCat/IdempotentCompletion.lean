/-
The idempotent completion of a linear monoidal category, with its braiding, duals and twist.
-/
import Canon.TensorCat.IdempotentCompletion.Basic
import Canon.Lemmas.CategoryTheory.KaroubiBraided
import Canon.Lemmas.CategoryTheory.KaroubiRigid

/-!
# Idempotent completion of linear monoidal categories

On the idempotent completion of a linear monoidal category, whose objects are pairs `(X, p)` of an
object and an idempotent and whose tensor product is `(X ⊗ Y, p ⊗ q)`, braidings,
right duals and natural automorphisms of the identity, such as twists, are cut down by the
idempotents.

* `TensorCat.idempotentCompletion.braidedCategory`, `TensorCat.idempotentCompletion.rightRigidCategory`:
  its braiding and right duals.
* `TensorCat.karoubiTwist θ`: the automorphism of the identity functor induced by `θ`.
-/

universe w v u

open CategoryTheory MonoidalCategory Idempotents

noncomputable section

namespace TensorCat

attribute [local instance] Karoubi.monoidalCategoryStruct Karoubi.monoidalCategory

variable {k : Type w} [Field k]

/-- The braiding of the idempotent completion of a braided `C`: at `(X, p)` and `(Y, q)` it is
the braiding of `X` and `Y` composed with `p ⊗ q`.

See more: standard textbooks -/
instance idempotentCompletion.braidedCategory (C : LinearMonoidalCat.{w, v, u} k)
    [BraidedCategory C] : BraidedCategory (idempotentCompletion C) :=
  Karoubi.braidedCategory (C := C)

/-- The right duals of the idempotent completion: the dual of `(X, p)` is the dual of `X` with
the mate of `p`, and the coevaluation and evaluation are cut down by the idempotents.

See more: standard textbooks -/
instance idempotentCompletion.rightRigidCategory (C : LinearMonoidalCat.{w, v, u} k)
    [RightRigidCategory C] : RightRigidCategory (idempotentCompletion C) :=
  Karoubi.rightRigidCategory (C := C)

/-- The automorphism of the identity functor of the idempotent completion induced by an
automorphism `θ` of the identity functor of `C`, in use a twist: its component at `(X, p)` is
`θ_X` composed with `p`.

See more: standard textbooks
Convention: every natural automorphism `θ` is admitted; the axioms of a twist are not asked. -/
def karoubiTwist {C : LinearMonoidalCat.{w, v, u} k} (θ : 𝟭 C ≅ 𝟭 C) :
    𝟭 (idempotentCompletion C) ≅ 𝟭 (idempotentCompletion C) :=
  (NatIso.ofComponents
    (fun P : Karoubi C =>
      { hom :=
          { f := P.p ≫ θ.hom.app P.X
            comm := by
              change P.p ≫ (P.p ≫ θ.hom.app P.X) ≫ P.p = P.p ≫ θ.hom.app P.X
              have h : P.p ≫ θ.hom.app P.X = θ.hom.app P.X ≫ P.p := θ.hom.naturality P.p
              rw [Category.assoc, ← h, P.idem_assoc, P.idem_assoc] }
        inv :=
          { f := P.p ≫ θ.inv.app P.X
            comm := by
              change P.p ≫ (P.p ≫ θ.inv.app P.X) ≫ P.p = P.p ≫ θ.inv.app P.X
              have h : P.p ≫ θ.inv.app P.X = θ.inv.app P.X ≫ P.p := θ.inv.naturality P.p
              rw [Category.assoc, ← h, P.idem_assoc, P.idem_assoc] }
        hom_inv_id := by
          apply Karoubi.Hom.ext
          have h : P.p ≫ θ.hom.app P.X = θ.hom.app P.X ≫ P.p := θ.hom.naturality P.p
          change (P.p ≫ θ.hom.app P.X) ≫ P.p ≫ θ.inv.app P.X = P.p
          rw [Category.assoc, ← reassoc_of% h, P.idem_assoc, θ.hom_inv_id_app]
          exact Category.comp_id _
        inv_hom_id := by
          apply Karoubi.Hom.ext
          have h : P.p ≫ θ.inv.app P.X = θ.inv.app P.X ≫ P.p := θ.inv.naturality P.p
          change (P.p ≫ θ.inv.app P.X) ≫ P.p ≫ θ.hom.app P.X = P.p
          rw [Category.assoc, ← reassoc_of% h, P.idem_assoc, θ.inv_hom_id_app]
          exact Category.comp_id _ })
    (fun {P Q} f => by
      apply Karoubi.Hom.ext
      have h : f.f ≫ θ.hom.app Q.X = θ.hom.app P.X ≫ f.f := θ.hom.naturality f.f
      change f.f ≫ Q.p ≫ θ.hom.app Q.X = (P.p ≫ θ.hom.app P.X) ≫ f.f
      rw [Category.assoc, ← h, Karoubi.comp_p_assoc, Karoubi.p_comp_assoc]) :
    (𝟭 (Karoubi C) : Karoubi C ⥤ Karoubi C) ≅ 𝟭 (Karoubi C))

end TensorCat

end
