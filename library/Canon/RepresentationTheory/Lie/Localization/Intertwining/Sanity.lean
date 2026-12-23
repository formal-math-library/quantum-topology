import Canon.Lemmas.ComplementaryLemmas.Localization.GLTwo
import Canon.Lemmas.ComplementaryLemmas.Localization.TrivialSubgroup

/-!
# Tests for intertwining functors
-/

noncomputable section

namespace BeilinsonBernstein.IntertwiningData

open CategoryTheory ComplementaryLemmas ComplementaryLemmas.RegularFunctions

universe u

section

variable {k G : Type u} [Field k] [Group G] {S : RegularFunctions k G} {B : Subgroup G}

/-- The intertwining functor of the unit is the identity.
Catalogue: rt-con-derived-intertwining-functor. -/
theorem nonempty_I_obj_iso (T : IntertwiningData S B) (hw : T.w = 1)
    (V : TwistedModules S B T.source) :
    T.target = T.source ∧ Nonempty ((T.I.obj V).obj ≅ V.obj) :=
  ⟨T.target_eq_source hw, ⟨T.identityIso hw V⟩⟩

/-- For the trivial subgroup the intertwining functor of `w` is the pull-back along the right
translation by `w` of the group.
Catalogue: rt-con-derived-intertwining-functor. -/
theorem exists_equiv_translation (T : IntertwiningData S ⊥) (V : TwistedModules S ⊥ T.source) :
    ∃ e : (T.I.obj V).obj ≃+ V.obj,
      ∀ P x, e (operator _ P x) = operator V.obj (T.w⁻¹ • P) (e x) :=
  T.exists_equiv_I_bot V

end

/-- On a finite group the functor of `w ≠ 1` changes the module that belongs to an element.
Catalogue: rt-con-derived-intertwining-functor. -/
theorem isEmpty_I_obj_iso {k G : Type} [Field k] [Group G] [Finite G] {S : RegularFunctions k G}
    (T : IntertwiningData S ⊥) (hw : T.w ≠ 1) (x : G) :
    IsEmpty ((T.I.obj ⟨S.skyscraper x, isTwisted_bot _ _⟩).obj ≅ S.skyscraper x) := by
  obtain ⟨e, he⟩ := T.exists_equiv_I_bot ⟨S.skyscraper x, isTwisted_bot _ _⟩
  exact ⟨fun i ↦ hw (S.eq_one_of_iso_skyscraper e he i)⟩

/-- On the projective line, the flag variety of `GL(2)`, the intertwining functor of the nontrivial
element of the Weyl group sends the structure sheaf, which is a module for `λ = -ρ`, to zero.
Catalogue: rt-con-derived-intertwining-functor. -/
theorem isZero_I_structureSheaf {k : Type u} [Field k] [CharZero k] {w : GL (Fin 2) k}
    (h0 : w 0 0 = 0) (h1 : w 1 1 = 0) :
    Limits.IsZero ((lineIntertwining w h0 h1).I.obj (lineStructureSheaf k)) :=
  isZero_lineIntertwining h0 h1

end BeilinsonBernstein.IntertwiningData

end
