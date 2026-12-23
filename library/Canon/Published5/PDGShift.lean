/-
The grading shift of p-DG modules on the homotopy category and on the derived category.
-/
import Canon.Lemmas.PDG.Derived.ModCategory

/-!
# The grading shift of p-DG modules

The shift `M ↦ M{t}` moves the grading of a p-DG module up by `t` and keeps the module, the
differential and the maps.  It takes null-homotopic maps to null-homotopic maps and
quasi-isomorphisms to quasi-isomorphisms, so it acts on the homotopy category and on the derived
category.

## Main definitions

* `Published5.PDG.shiftFunctorZeroIso A`: the shift by zero is the identity functor.
* `Published5.PDG.homotopyShift A t`: the shift by `t` on the homotopy category.
* `Published5.PDG.derivedShift A t`: the shift by `t` on the derived category.
* `Published5.PDG.derivedShiftIso A t`: the shift of the derived category extends that of modules.
-/

noncomputable section

open CategoryTheory

namespace Published5.PDG

open _root_.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ}

/-- The grading shift by zero is the identity functor of the category of p-DG modules: the natural
isomorphism `M{0} ≅ M` that is the identity of the underlying module.

See more: qi-hopfological-algebra p.14 -/
def shiftFunctorZeroIso (A : Alg k p δ) : Mod.shiftFunctor A 0 ≅ 𝟭 (Mod A) :=
  NatIso.ofComponents Mod.shiftZeroIso

/-- The grading shift `{t}` up by `t` on the homotopy category of p-DG modules: the functor that the
shift of modules induces on morphisms up to homotopy.

See more: khovanov-qi-approach-categorification-some p.15
See more: qi-hopfological-algebra p.14 -/
def homotopyShift (A : Alg k p δ) (t : ℤ) : HomotopyCategory A ⥤ HomotopyCategory A :=
  CategoryTheory.Quotient.lift (homotopic A) (Mod.shiftFunctor A t ⋙ toHomotopy A)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (Mod.isNullHomotopic_shift _ h)

/-- The shift of the homotopy category preserves quasi-isomorphisms. -/
theorem quasiIso_homotopyShift_map (A : Alg k p δ) (t : ℤ) {X Y : HomotopyCategory A} {φ : X ⟶ Y}
    (hφ : quasiIso A φ) : quasiIso A ((homotopyShift A t).map φ) := by
  obtain ⟨f, ⟨g, hg, hgd, hl, hr⟩, rfl⟩ := hφ
  exact ⟨(Mod.shiftFunctor A t).map f, ⟨g, fun i => hg (i - t), hgd, Mod.isNullHomotopic_shift t hl,
    Mod.isNullHomotopic_shift t hr⟩, rfl⟩

/-- The grading shift `{t}` up by `t` on the derived category of a p-DG algebra: the functor that the
shift of the homotopy category induces on its localisation at the quasi-isomorphisms.

See more: khovanov-qi-approach-categorification-some p.19
See more: qi-hopfological-algebra p.14 -/
def derivedShift (A : Alg k p δ) (t : ℤ) : DerivedCategory A ⥤ DerivedCategory A :=
  Localization.Construction.lift (homotopyShift A t ⋙ derivedQ A) fun _ _ _ h =>
    Localization.inverts (derivedQ A) (quasiIso A) _ (quasiIso_homotopyShift_map A t h)

/-- The shift of the derived category extends that of modules: the canonical isomorphism between
the shift of the image of a p-DG module `M` and the image of `M{t}`, natural in `M`.

See more: khovanov-qi-approach-categorification-some p.19
See more: qi-hopfological-algebra p.14 -/
def derivedShiftIso (A : Alg k p δ) (t : ℤ) :
    (toHomotopy A ⋙ derivedQ A) ⋙ derivedShift A t ≅
      Mod.shiftFunctor A t ⋙ toHomotopy A ⋙ derivedQ A :=
  Iso.refl _

end Published5.PDG
