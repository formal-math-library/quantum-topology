/-
The Picard categorical group of a non-degenerate braided fusion category: the proof.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.GroupoidComparison
import Canon.TensorCat.Picard.Statements

/-!
# `Pic(C)` and `Aut^br(C)`: proof

* `TensorCat.picard_equivalent_braidedAutGroupoid_proved`: the Picard categorical group of a
  non-degenerate braided fusion category is monoidally equivalent to the categorical group of
  braided autoequivalences, and on classes this is an isomorphism of groups.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory FurtherTheory

universe w

/-- **`Pic(C)` is equivalent to `Aut^br(C)`** for a non-degenerate braided fusion category `C`.

Route: the comparison of the two alpha-inductions, as in the literature: an invertible `M` has
equivalences `α±` and so a braided autoequivalence `L` with `α₊ ≅ L ⋙ α₋`; `∂M` is the monodromy
twist followed by `L`. A module equivalence names a monoidal isomorphism of these, uniquely, and
every such isomorphism comes from exactly one class of module equivalences, since the monoidal
automorphisms of the identity are the invertible objects
(`TensorCat.isEquivalence_picardComparison`). Departures: multiplicativity is checked on the
universal balanced functor of a product (`TensorCat.exists_picardComparison_monoidal`); essential
surjectivity and injectivity on classes come from realising the induced braided autoequivalence of
the Drinfeld centre by a module category, which determines it (`TensorCat.exists_picardAut_iso`,
`TensorCat.SemisimpleModuleCat.TransportData.isEquivalent_of_hom`); the comparison is made for one
presentation of the Picard categorical group and carried to `FurtherTheory.PicardGroupoid`, which
has a presentation too (`FurtherTheory.picardGroupoidPresentation`), by the uniqueness of
presentations (`TensorCat.BimodClass.GroupPresentation.exists_monoidalEquivalence`), in
`FurtherTheory.exists_picardGroupoid_equivalence`. -/
theorem picard_equivalent_braidedAutGroupoid_proved {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] (C : FinTensorCat.{w, w, w + 1} k) [BraidedCategory C.carrier]
    [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier) :
    ∃ (e : PicardGroupoid k C ≌ BraidedAutGroupoid k C.carrier) (_ : e.functor.Monoidal)
      (φ : PicardGroup k C ≃* BraidedAutGroup k C.carrier),
      ∀ M : PicardGroupoid k C, φ (toSkeleton M) = toSkeleton (e.functor.obj M) := by
  obtain ⟨e, ⟨h⟩⟩ := exists_picardGroupoid_equivalence hC
  exact ⟨e, h, @Skeleton.mulEquiv _ _ _ _ _ _ e h,
    fun M => (e.functor.mapSkeleton_obj_toSkeleton M :)⟩

end TensorCat
