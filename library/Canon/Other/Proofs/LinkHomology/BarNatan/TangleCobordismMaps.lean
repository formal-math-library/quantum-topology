import Canon.Other.Proofs.Knot.Cobordism.TangleCobordism
import Canon.Other.Proofs.Knot.Tangle.DrawnTangle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ChangeRing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SlotMaps
import Canon.Other.Proofs.LinkHomology.BarNatan.DottedFunctoriality

/-!
# The chain maps of cobordisms between tangle diagrams

A chain map between the brackets of two tangle diagrams is placed into a bigger picture by
tensoring with the identities of what is outside. Among dotted cobordisms such maps have degrees
and are compared up to homotopy and sign.

## Main definitions

* `Canon.DrawnTangle.Insertion.map`: a chain map placed into the bigger picture;
* `Canon.DrawnTangle.dottedMap`, `Canon.DrawnTangle.IsOfDegree`,
  `Canon.DrawnTangle.IsDottedEqual`: such maps among dotted cobordisms, their degrees, and their
  equality up to homotopy and sign.
-/

noncomputable section

open CategoryTheory Set

namespace Canon

open BarNatan LinkHomology

namespace DrawnTangle

variable {b l : ℕ}

/-- The chain maps between the brackets of two tangle diagrams, over the integers. -/
abbrev MapTo (W W' : DrawnTangle b) : Type _ :=
  W.code.bracket ℤ W.isPlanar ⟶ W'.code.bracket ℤ W'.isPlanar

/-- The family with the map at the tangle and the identities at the crossings outside. -/
def MapTo.family {W W' : DrawnTangle b} (f : W.MapTo W') {N : ℕ} (positive : Fin N → Bool) :
    ∀ i, (W.pieces positive i).bracket ℤ (W.isPlanar_pieces positive i) ⟶
      (W'.pieces positive i).bracket ℤ (W'.isPlanar_pieces positive i) :=
  Fin.cases f fun x => 𝟙 ((crossingTangle (positive x)).bracket ℤ (isPlanar_crossingTangle _))

/-- A chain map between the brackets of two tangle diagrams placed into the bigger picture: the
planar arc diagram applied to it and to identities, read through the isomorphisms of the bracket
of a composed diagram with the composed brackets.

-/
def Insertion.map {X Y : DrawnDiagram} {c c' : ℝ × ℝ} {r r' : ℝ} {W W' : DrawnTangle b}
    {Z Z' : DrawnTangle l} (I : Insertion X Y c c' r r' W W' Z Z') (f : W.MapTo W') :
    Z.MapTo Z' :=
  I.cut.map I.cut' Z.isPlanar Z'.isPlanar (f.family fun x => (I.outsideEnds x 1).2)

/-- A chain map of brackets read among dotted cobordisms over `k`.


-/
def dottedMap (k : Type*) [CommRing k] {W W' : DrawnTangle b} (f : W.MapTo W') :
    (toDottedComplex k b).obj (W.code.bracket k W.isPlanar) ⟶
      (toDottedComplex k b).obj (W'.code.bracket k W'.isPlanar) :=
  (toDottedComplex k b).map (VirtualTangleDiagram.changeRingHom (Int.castRingHom k) f)

/-- A chain map of brackets has degree `d` among dotted cobordisms over `k`: it has the entries of
a chain map of degree zero from the graded bracket to the other shifted by `-d`.

-/
def IsOfDegree (k : Type*) [CommRing k] {W W' : DrawnTangle b} (f : W.MapTo W') (d : ℤ) : Prop :=
  ∃ ψ : W.code.gradedBracket k W.isPlanar ⟶
      ((GradedDottedCob.shiftFunctor k b (-d)).mapMat_.mapHomologicalComplex _).obj
        (W'.code.gradedBracket k W'.isPlanar),
    ∀ r B B', ((ψ.f r) B B').1 = (dottedMap k f).f r B B'

/-- Two chain maps of brackets are equal in `Kob/±h` of dotted cobordisms over `k`: their
readings there are homotopic up to sign.

-/
def IsDottedEqual (k : Type*) [CommRing k] {W W' : DrawnTangle b} (f g : W.MapTo W') : Prop :=
  Nonempty (Homotopy (dottedMap k f) (dottedMap k g)) ∨
    Nonempty (Homotopy (dottedMap k f) (-dottedMap k g))

end DrawnTangle

end Canon

end
