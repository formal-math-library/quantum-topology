import Canon.Published2.TemperleyLieb.FixedMorphisms.Sanity
import Canon.Published2.TemperleyLieb.StandardModuleIso
import Canon.TemperleyLieb.Standard.Sanity

/-!
# Tests for standard modules as morphisms fixed by a Jones–Wenzl idempotent
-/

namespace Published2.TemperleyLieb.StandardModuleIsoSanity

open CategoryTheory TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k} {n p : ℕ}

section

variable {P : TL k δ (n - 2 * p)} (hP : IsJonesWenzlIdempotent P)

/-- The class of a combination of diagrams goes to the combination with `P` below it. -/
theorem hom_mk (x : TLCat.obj k δ (n - 2 * p) ⟶ TLCat.obj k δ n) :
    Subtype.val (p := (· ∈ fixedMorphisms P n))
      ((standardModuleIso hP).hom (StandardModule.mk x : StandardModule k δ n p)) =
        (P : TLCat.obj k δ (n - 2 * p) ⟶ TLCat.obj k δ (n - 2 * p)) ≫ x :=
  rfl

/-- A morphism fixed by `P` comes from its class. -/
theorem inv_apply (x : fixedMorphisms P n) :
    (standardModuleIso hP).inv x = (StandardModule.mk x.1 : StandardModule k δ n p) :=
  rfl

/-- Different elements of the standard module go to different morphisms, and every morphism fixed by
`P` is reached. -/
theorem bijective : Function.Bijective (standardModuleIso hP).hom :=
  (standardModuleIso hP).toLinearEquiv.bijective

end

/-- Value: without arcs the class of the identity diagram goes to the Jones–Wenzl idempotent
itself. -/
theorem hom_mk_id {P : TL k δ n} (hP : IsJonesWenzlIdempotent P) :
    Subtype.val (p := (· ∈ fixedMorphisms P n))
      ((standardModuleIso (p := 0) hP).hom
        (StandardModule.mk (𝟙 (TLCat.obj k δ n)) : StandardModule k δ n 0)) = P :=
  (hom_mk (p := 0) hP _).trans (Category.comp_id (P : TLCat.obj k δ n ⟶ TLCat.obj k δ n))

/-- Value: on one through strand the idempotent is `1`, and every combination of diagrams with one
bottom point is the image of its class. -/
theorem hom_mk_one_strand (x : TLCat.obj k δ 1 ⟶ TLCat.obj k δ 3) :
    Subtype.val (p := (· ∈ fixedMorphisms (1 : TL k δ 1) 3))
      ((standardModuleIso (n := 3) (p := 1)
        (JonesWenzlSanity.isJonesWenzlIdempotent_one_of_le_one le_rfl)).hom
          (StandardModule.mk x : StandardModule k δ 3 1)) = x :=
  Category.id_comp x

end Published2.TemperleyLieb.StandardModuleIsoSanity
