import Canon.PrTensor.Presentation.Proofs.Model.CollageMorita
import Canon.PrTensor.Presentation.Proofs.Model.UnitData
import Canon.PrTensor.Presentation.Proofs.Model.UnitFree
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.BraidedDualizability.Base.Proofs.UnitProduct

/-!
# The canonical diagram of a Morita diagram is one of the Morita 3-category

Copowers exhibit every coded category as the Deligne–Kelly product of vector spaces with it, on
either side, and the code of vector spaces is generated freely by its unit.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P]

/-- The trivial collage is a diagram of the Morita 3-category. -/
theorem UnitVect.isMoritaDiagram_trivialCollage :
    (UnitVect.trivialCollage k P).IsMoritaDiagram :=
  UnitVect.trivialCollage_eq k P ▸
    (Collage.isMoritaDiagram_point (UnitVect.code k)).restrict _ _

namespace LevelData

/-- The unit of the canonical diagram of any collage generates freely. -/
theorem isUnitCollage_ofCollage (B : Collage k P) : (ofCollage B).IsUnitCollage := by
  intro S hS i j h
  have key : ∀ (b : Bool) (hb : b = false), IsFreeOn k ((UnitVect.colourOne B hb).cell i j h) := by
    rintro b rfl
    exact UnitVect.isFreeOn_unit
  exact key (S 0) (hS 0)

/-- The canonical diagram of a Morita diagram is one of the Morita 3-category. -/
theorem isMoritaLevel_ofCollage {B : Collage k P} (hB : B.IsMoritaDiagram) :
    (ofCollage B).IsMoritaLevel where
  isMoritaDiagram S := by
    change (UnitVect.colourCollage B (S 0)).IsMoritaDiagram
    cases S 0
    · exact UnitVect.isMoritaDiagram_trivialCollage
    · exact hB
  isDeligneProduct {T U W} s i j h := by
    change IsDeligneKellyProduct k
      ((UnitVect.colourProd B (UnitVect.ColourSplit.ofSum (s 0))).functor i j h)
    generalize UnitVect.ColourSplit.ofSum (s 0) = p
    revert p
    generalize T 0 = t, U 0 = u, W 0 = v
    intro p
    cases p
    · exact UnitVect.Copower.isDeligneKellyProduct _
    · exact isDeligneKellyProduct_iff.1
        (isDeligneKellyProduct_flip (isDeligneKellyProduct_iff.2
          (UnitVect.Copower.isDeligneKellyProduct _)))
  isUnitCollage := isUnitCollage_ofCollage B

end LevelData

end BraidedDualizability.TensModel

end
