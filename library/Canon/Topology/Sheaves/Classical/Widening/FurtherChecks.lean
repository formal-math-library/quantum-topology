import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

universe u

namespace TopCat.SheavesClassical.FurtherChecks

open CategoryTheory TopologicalSpace TopologicalSpace.Opens Opposite

/-- For a presheaf of types, Mathlib's unique-gluing condition is Milne's condition on a
covering `U` of `⨆ i, U i`: compatible families `a` glue to a unique section `s` with
`s|U i = a i`. Module: `Topology.Sheaves.Classical`.
Original citation: Milne, Modular Functions and Modular Forms, Definition 7.1.
See more: Stacks Project, Tag 006T; Freed, Bordism: old and new, Definition 21.18.
Catalogue: nt-def-sheaf-3. -/
theorem isSheafUniqueGluing_iff {X : TopCat.{u}} (F : X.Presheaf (Type u)) :
    F.IsSheafUniqueGluing ↔ ∀ ⦃ι : Type u⦄ (U : ι → Opens X) (a : ∀ i, F.obj (op (U i))),
      (∀ i j, F.map (infLELeft (U i) (U j)).op (a i) = F.map (infLERight (U i) (U j)).op (a j)) →
      ∃! s : F.obj (op (iSup U)), ∀ i, F.map (Opens.leSupr U i).op s = a i :=
  Iff.rfl

/-- For a presheaf of types, `TopCat.Presheaf.IsSheaf` is Milne's condition: for every
open `U`, every family `V` of opens with `⨆ i, V i = U` (an open covering of `U`) and every
family `a i ∈ F(V i)` agreeing on overlaps, there is a unique `s ∈ F(U)` with `s|V i = a i`.
Module: `Topology.Sheaves.Classical`.
Original citation: Milne, Modular Functions and Modular Forms, Definition 7.1.
See more: Stacks Project, Tag 006T; Freed, Bordism: old and new, Definition 21.18.
Catalogue: nt-def-sheaf-3. -/
theorem isSheaf_iff_milne {X : TopCat.{u}} (F : X.Presheaf (Type u)) :
    F.IsSheaf ↔ ∀ (U : Opens X) ⦃ι : Type u⦄ (V : ι → Opens X) (hV : iSup V = U)
      (a : ∀ i, F.obj (op (V i))),
      (∀ i j, F.map (infLELeft (V i) (V j)).op (a i) = F.map (infLERight (V i) (V j)).op (a j)) →
      ∃! s : F.obj (op U), ∀ i, F.map (homOfLE ((le_iSup V i).trans hV.le)).op s = a i := by
  rw [Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
  constructor
  · rintro h U ι V rfl a ha
    exact h V a ha
  · intro h ι V a ha
    exact h _ V rfl a ha

/-- A presheaf of types underlies an object of `TopCat.Sheaf (Type u) X`, up to isomorphism,
exactly when it has Milne's unique-gluing property. Module: `Topology.Sheaves.Classical`.
Original citation: Milne, Modular Functions and Modular Forms, Definition 7.1.
See more: Stacks Project, Tag 006T; Freed, Bordism: old and new, Definition 21.18.
Catalogue: nt-def-sheaf-3. -/
theorem exists_sheaf_iso_iff {X : TopCat.{u}} (F : X.Presheaf (Type u)) :
    (∃ G : TopCat.Sheaf (Type u) X, Nonempty (G.presheaf ≅ F)) ↔ F.IsSheafUniqueGluing := by
  rw [← Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
  exact ⟨fun ⟨G, ⟨e⟩⟩ => Presheaf.isSheaf_of_iso e G.property, fun h => ⟨⟨F, h⟩, ⟨Iso.refl _⟩⟩⟩

end TopCat.SheavesClassical.FurtherChecks
