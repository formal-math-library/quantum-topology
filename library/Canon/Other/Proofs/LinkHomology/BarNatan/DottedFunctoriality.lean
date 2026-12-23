import Canon.Other.Proofs.LinkHomology.BarNatan.DottedKob
import Canon.Other.Proofs.LinkHomology.BarNatan.Functoriality

/-!
# Complexes of dotted cobordisms up to homotopy and sign

The target of Bar-Natan's functor on cobordisms with dotted cobordisms in place of cobordisms, and
the maps of movies there and between graded brackets.
-/

noncomputable section

open CategoryTheory

namespace Canon

namespace BarNatan

variable (k : Type*) [CommRing k]

/-- `Kob/±h(∅)` with dotted cobordisms: complexes over the additive closure of `Cob³•/l` without
boundary, chain maps taken up to homotopy and up to sign.


-/
def DottedKobUpToSign : Type _ :=
  UpToSign (HomotopyCategory (Mat_ (DottedCob k 0)) (ComplexShape.up ℤ))

instance : Category (DottedKobUpToSign k) :=
  inferInstanceAs (Category (CategoryTheory.Quotient _))

/-- A complex over `Cob³/l` read among dotted cobordisms, and a chain map read there up to
homotopy and sign.

-/
abbrev toDottedKobUpToSign :
    CochainComplex (Mat_ (UndottedCob k 0)) ℤ ⥤ DottedKobUpToSign k :=
  toDottedComplex k 0 ⋙ HomotopyCategory.quotient (Mat_ (DottedCob k 0)) (ComplexShape.up ℤ) ⋙
    UpToSign.quotient _

end BarNatan

namespace DrawnDiagram

open BarNatan LinkHomology

/-- The formal bracket `[T]` of a drawn diagram `T`, regarded up to homotopy and sign among
complexes of dotted cobordisms, as the invariance theorem regards it in `Kob/h`.


-/
def dottedBracket (k : Type*) [CommRing k] (X : DrawnDiagram) : DottedKobUpToSign k :=
  (toDottedKobUpToSign k).obj
    ((VirtualTangleDiagram.ofLinkDiagram X.diagram).bracket k X.drawing.isPlanar_ofLinkDiagram)

/-- The maps of degree `d` between the graded brackets of two drawn diagrams, over dotted
cobordisms: chain maps of degree zero to the target shifted by `-d`.


-/
abbrev GradedKhHom (k : Type*) [CommRing k] (X Y : DrawnDiagram) (d : ℤ) : Type _ :=
  (VirtualTangleDiagram.ofLinkDiagram X.diagram).gradedBracket k X.drawing.isPlanar_ofLinkDiagram ⟶
    ((GradedDottedCob.shiftFunctor k 0 (-d)).mapMat_.mapHomologicalComplex _).obj
      ((VirtualTangleDiagram.ofLinkDiagram Y.diagram).gradedBracket k
        Y.drawing.isPlanar_ofLinkDiagram)

/-- A movie of a cobordism between drawn diagrams, from the first drawing to the second.

-/
abbrev MovieBetween (X Y : DrawnDiagram) (T : LinkCobordism X.link Y.link) : Type :=
  Movie T 0 X.drawing 1 Y.drawing

variable (k : Type*) [CommRing k] {X Y : DrawnDiagram} {T : LinkCobordism X.link Y.link}

/-- `f` is a map of the movie among dotted cobordisms up to homotopy and sign: the class there of
one of its maps of formal complexes.

-/
def IsDottedMovieMap (J : X.MovieBetween Y T) (f : X.dottedBracket k ⟶ Y.dottedBracket k) : Prop :=
  ∃ φ, J.IsFormalMovieMap k X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram φ ∧
    f = (toDottedKobUpToSign k).map φ

/-- `ψ` is a map of the movie between graded brackets, of degree `d`: this is the degree of the
movie, the Euler characteristic of its surface, and `ψ` has the entries of one of the maps of
formal complexes of the movie, read among dotted cobordisms.

-/
def IsGradedMovieMap (J : X.MovieBetween Y T) {d : ℤ} (ψ : GradedKhHom k X Y d) : Prop :=
  d = J.degree ∧ ∃ φ, J.IsFormalMovieMap k X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram φ ∧
    ∀ r B B', ((ψ.f r) B B').1 = (UndottedCob.toDotted k 0).map (φ.f r B B')

end DrawnDiagram

end Canon

end
