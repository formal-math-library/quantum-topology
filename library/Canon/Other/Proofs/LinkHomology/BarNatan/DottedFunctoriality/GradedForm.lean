import Canon.Other.Proofs.LinkHomology.BarNatan.DottedFunctoriality

/-!
# Graded forms of classes of chain maps among dotted cobordisms
-/

noncomputable section

open CategoryTheory

namespace Canon

namespace DrawnDiagram

open BarNatan LinkHomology

variable (k : Type*) [CommRing k] {X Y : DrawnDiagram}

/-- `ψ` is a graded form of `f`, of degree `d`: without the shifts, `ψ` is a chain map among
dotted cobordisms whose class up to homotopy and sign is `f`.

-/
def IsGradedFormOf {d : ℤ} (ψ : GradedKhHom k X Y d) (f : X.dottedBracket k ⟶ Y.dottedBracket k) : Prop :=
  ∃ χ : (toDottedComplex k 0).obj
        ((VirtualTangleDiagram.ofLinkDiagram X.diagram).bracket k
          X.drawing.isPlanar_ofLinkDiagram) ⟶
      (toDottedComplex k 0).obj
        ((VirtualTangleDiagram.ofLinkDiagram Y.diagram).bracket k
          Y.drawing.isPlanar_ofLinkDiagram),
    (∀ r B B', χ.f r B B' = ((ψ.f r) B B').1) ∧
      f = (HomotopyCategory.quotient _ _ ⋙ UpToSign.quotient _).map χ

end DrawnDiagram

end Canon

end
