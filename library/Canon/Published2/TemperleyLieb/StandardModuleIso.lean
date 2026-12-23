import Canon.Lemmas.Links2.TemperleyLieb.ClaspKills
import Canon.Published2.TemperleyLieb.FixedMorphisms

/-!
# Standard modules as morphisms fixed by a Jones–Wenzl idempotent

In the standard module of the Temperley–Lieb algebra on `n` strands with `m` through strands a
diagram counts as zero if an arc joins two of its bottom points. The Jones–Wenzl idempotent on `m`
strands, placed below a diagram, kills exactly these diagrams. So the standard module is also a
submodule of the morphisms from `m` to `n` points: it consists of those that the idempotent fixes.

## Main definitions

* `Published2.TemperleyLieb.standardModuleIso`: the isomorphism.
-/

namespace Published2.TemperleyLieb

open CategoryTheory TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k} {m n p : ℕ}

/-- Placing a Jones–Wenzl idempotent `P` below the diagrams, as a map to the morphisms fixed by
`P`. -/
private noncomputable def placeBelow {P : TL k δ m} (hP : IsJonesWenzlIdempotent P) (n : ℕ) :
    (TLCat.obj k δ m ⟶ TLCat.obj k δ n) →ₗ[End (TLCat.obj k δ n)] fixedMorphisms P n where
  toFun x := ⟨(P : TLCat.obj k δ m ⟶ TLCat.obj k δ m) ≫ x,
    (Category.assoc _ _ x).symm.trans (congrArg (· ≫ x) hP.1)⟩
  map_add' x y := Subtype.ext (Preadditive.comp_add _ _ _ _ x y)
  map_smul' a x := Subtype.ext (Category.assoc _ x a).symm

/-- Placing a Jones–Wenzl idempotent below the diagrams, as an isomorphism from the quotient in
which the diagrams with an arc between two bottom points count as zero. The inverse takes
classes. -/
private noncomputable def quotientEquiv {P : TL k δ m} (hP : IsJonesWenzlIdempotent P) (n : ℕ) :
    ((TLCat.obj k δ m ⟶ TLCat.obj k δ n) ⧸ capSubmodule k δ m n) ≃ₗ[End (TLCat.obj k δ n)]
      fixedMorphisms P n where
  __ := (capSubmodule k δ m n).liftQ (placeBelow hP n) fun _ hx =>
    Subtype.ext (comp_eq_zero ((isInternalClasp_iff_isJonesWenzlIdempotent P).2 hP) hx)
  invFun x := Submodule.Quotient.mk x.1
  left_inv q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.eq _).2
      (comp_sub_mem ((isInternalClasp_iff_isJonesWenzlIdempotent P).2 hP) x)
  right_inv x := Subtype.ext x.2

/-- The isomorphism of the standard module `V_{n,p}` of the Temperley–Lieb algebra on `n` strands
with the module of the morphisms from `n - 2 * p` to `n` points that are fixed by the Jones–Wenzl
idempotent `P` on `n - 2 * p` strands. It carries the class of a combination of diagrams to this
combination with `P` placed below it.

See more: standard textbooks -/
noncomputable def standardModuleIso {P : TL k δ (n - 2 * p)} (hP : IsJonesWenzlIdempotent P) :
    StandardModule k δ n p ≅ @ModuleCat.of (TL k δ n) _ (fixedMorphisms P n) _
      (inferInstanceAs (Module (End (TLCat.obj k δ n)) (fixedMorphisms P n))) :=
  LinearEquiv.toModuleIso (R := TL k δ n) (quotientEquiv hP n)

end Published2.TemperleyLieb
