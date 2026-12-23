import Canon.PrTensor.Presentation.Proofs.Model.StringDiagram
import Canon.PrTensor.Presentation.Proofs.Model.UnitMorita

/-!
# The condition cutting out the model

The strings of the model are those of Morita level diagrams with canonical unit data: restricted
to one colour, each is the diagram of the collage of that colour. Restriction preserves this, and
over no point there is exactly one such diagram.

## Main definitions

* `BraidedDualizability.TensModel.moritaCondition`: Morita level diagrams with canonical units.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k]

/-- The colour of all points. -/
abbrev fullColour (m : ℕ) : Fin m → Bool := fun _ ↦ true

/-- A map of subsets of one point is the identity or has empty values. -/
theorem ColourMap.eq_id_or_eq_empty (φ : ColourMap 1 1) :
    φ = ColourMap.id 1 ∨ φ = ColourMap.empty 1 1 := by
  have h₀ : ∀ S : Fin 1 → Bool, S 0 = false → φ.toFun S 0 = false := fun S hS ↦
    φ.map_empty (fun i ↦ by rwa [Subsingleton.elim i 0]) 0
  cases e : φ.toFun (fullColour 1) 0
  · refine Or.inr (ColourMap.ext (funext fun S ↦ funext fun i ↦ ?_))
    rw [Subsingleton.elim i 0]
    cases hS : S 0
    · exact h₀ S hS
    · rw [show S = fullColour 1 from funext fun j ↦ by rw [Subsingleton.elim j 0, hS]]
      exact e
  · refine Or.inl (ColourMap.ext (funext fun S ↦ funext fun i ↦ ?_))
    rw [Subsingleton.elim i 0]
    cases hS : S 0
    · exact (h₀ S hS).trans hS.symm
    · rw [show S = fullColour 1 from funext fun j ↦ by rw [Subsingleton.elim j 0, hS]]
      exact e

namespace LevelData

variable {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

/-- The unit data of a level diagram is canonical: its restriction to one colour is the diagram of
the collage of that colour. -/
def HasCanonicalUnits (L : LevelData k m P) : Prop :=
  ∀ φ : ColourMap 1 m,
    L.pullback φ OrderHom.id = ofCollage (L.collage (φ.toFun (fullColour 1)))

/-- Restriction preserves canonical units. -/
theorem HasCanonicalUnits.pullback {m' : ℕ} {L : LevelData k m P} (hL : L.HasCanonicalUnits)
    (φ : ColourMap m' m) (f : Q →o P) : (L.pullback φ f).HasCanonicalUnits := fun ψ ↦ by
  change (L.pullback (ψ.comp φ) OrderHom.id).pullback (ColourMap.id 1) f = _
  rw [hL (ψ.comp φ), pullback_id_ofCollage]
  rfl

/-- The diagram of a collage has canonical units. -/
theorem hasCanonicalUnits_ofCollage (B : Collage k P) :
    (ofCollage B).HasCanonicalUnits := fun φ ↦ by
  rcases φ.eq_id_or_eq_empty with rfl | rfl
  · rfl
  · rw [pullback_empty_ofCollage]
    rfl

end LevelData

variable (k) in
/-- The condition of being a diagram of the Morita 3-category with canonical unit data. -/
def moritaCondition : LevelCondition k where
  holds L := L.IsMoritaLevel ∧ L.HasCanonicalUnits
  pullback φ f h := ⟨h.1.pullback φ f, h.2.pullback φ f⟩

namespace moritaCondition

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- The diagram on one point of a collage of the Morita 3-category. -/
def ofCollage (B : Collage k P) (hB : B.IsMoritaDiagram) : (moritaCondition k).Obj 1 P :=
  ⟨LevelData.ofCollage B, LevelData.isMoritaLevel_ofCollage hB,
    LevelData.hasCanonicalUnits_ofCollage B⟩

/-- Every diagram on one point is that of its collage. -/
theorem eq_ofCollage (x : (moritaCondition k).Obj 1 P) :
    x = ofCollage (x.1.collage (fullColour 1)) (x.2.1.isMoritaDiagram _) :=
  Subtype.ext (x.2.2 (ColourMap.id 1))

/-- The diagram of a collage restricts to that of the restricted collage. -/
theorem pullback_ofCollage (B : Collage k P) (hB : B.IsMoritaDiagram) (f : Q →o P)
    (hB' : (B.restrict f).IsMoritaDiagram) :
    (ofCollage B hB).pullback (ColourMap.id 1) f = ofCollage (B.restrict f) hB' :=
  Subtype.ext (LevelData.pullback_id_ofCollage B f)

/-- Over no point there is one diagram. -/
theorem eq_empty (x : (moritaCondition k).Obj 0 P) : x.1 = LevelData.empty k P := by
  have h := LevelData.pullback_zero_ofCollage (x.1.collage ((ColourMap.empty 1 0).toFun
    (fullColour 1))) OrderHom.id (ColourMap.empty 0 1)
  rw [← x.2.2 (ColourMap.empty 1 0)] at h
  exact (congrArg (fun φ ↦ x.1.pullback φ OrderHom.id)
    ((ColourMap.id 0).eq_empty.trans ((ColourMap.empty 0 1).comp
      (ColourMap.empty 1 0)).eq_empty.symm)).trans h

instance : Subsingleton ((moritaCondition k).Obj 0 P) :=
  ⟨fun x y ↦ Subtype.ext ((eq_empty x).trans (eq_empty y).symm)⟩

end moritaCondition

end BraidedDualizability.TensModel

end
