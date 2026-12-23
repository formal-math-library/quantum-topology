import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneBound

/-!
# The certificate of the levels of a potential on a region and a plane

Covers of boxes of grid steps give the levels that the criterion of non-vanishing asks for: on
the real torus off an inner region, on vertical lines over the region, on segments to the plane
over its shell, and on the plane off an ellipsoid around the saddle.

## Main definitions

* `VolumeConjecture.ModularityAux.PlaneCertificate`: the data, with the tests.
-/

open Finset VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

namespace GridBox

/-- The box is shrunk by `m i` steps at each end of its side `i`. -/
def shrink {n : ℕ} (b : GridBox) (m : Fin n → ℕ) : GridBox :=
  List.ofFn fun i : Fin n => ((b.getD i (0, 0)).1 + m i, (b.getD i (0, 0)).2 - m i)

/-- The box lies in the other one, side by side. -/
noncomputable def insideCoords (b outer : GridBox) : Bool :=
  List.rec (fun _ => true) (fun (I : ℕ × ℕ) _ ih r => List.rec false
    (fun (J : ℕ × ℕ) rs _ => Nat.ble J.1 I.1 && (Nat.ble I.2 J.2 && ih rs)) r) b outer

end GridBox

/-- The points with coordinates in the first box and arguments in the second. -/
def boxSet {n : ℕ} (D : DilogData n) (b args : GridBox) : Set (Fin n → ℝ) :=
  {x | b.Mem x ∧ args.Mem fun j : Fin D.numTerms => (D.term j).realArg x}

namespace PlaneProgram

/-- The ranges of the arguments lie in the given ones. -/
noncomputable def insideArgs (args : GridBox) (loP loN hiP hiN : ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun (J : ℕ × ℕ) _ ih s =>
    Nat.ble (Nat.add J.1 (digitAt s loN)) (digitAt s loP) &&
      (Nat.ble (digitAt s hiP) (Nat.add J.2 (digitAt s hiN)) &&
        natForce (Nat.add s 96) fun s => ih s)) args

/-- Every point of the box has coordinates and arguments in the given boxes. -/
noncomputable def inside (Q : PlaneProgram) (coords args : GridBox) (b : GridBox) : Bool :=
  GridBox.insideCoords b coords &&
    scanColumns Q.columns b (fun loP loN hiP hiN _ _ _ _ _ => insideArgs args loP loN hiP hiN 0)
      Q.basePos Q.baseNeg Q.basePos Q.baseNeg 0 0 0 0 0

/-- The test of the level on the torus off the points with coordinates and arguments in the
boxes. -/
noncomputable def outerCheck (n : ℕ) (Q : PlaneProgram) (coords args : GridBox) (level : ℕ) :
    Bool :=
  GridBox.covers
    (fun b => Q.inside coords args b || Q.below true false b (Nat.mul level 65536))
    64 (List.replicate n (0, 256))

end PlaneProgram

/-- The data of a certificate.  The boxes are in grid steps, the height of the lines in units of
`2⁻²⁰`, levels in units of `2⁻³⁰`; the norm is given by rows of pairs of positive and negative
parts in units of `2⁻⁶`, the radius in units of `2⁻¹⁰`. -/
structure PlaneCertificate (n : ℕ) where
  /-- The plane. -/
  plane : PlaneData n
  /-- The box of the coordinates on the region. -/
  region : GridBox
  /-- The boxes of the arguments on the region. -/
  argRegion : GridBox
  /-- The height of the lines. -/
  height : ℕ
  /-- The level on the lines, and on the sides and segments over the shell. -/
  level : ℕ
  /-- The level on the plane off the ellipsoid. -/
  planeLevel : ℕ
  /-- The lower bound of the value at the saddle. -/
  saddleLevel : ℕ
  /-- The norm of the ellipsoid. -/
  norm : List (List (ℕ × ℕ))
  /-- The radius of the ellipsoid. -/
  radius : ℕ

namespace PlaneCertificate

variable {n : ℕ} (C : PlaneCertificate n) (D : DilogData n)

/-- The region. -/
def regionSet : Set (Fin n → ℝ) := boxSet D C.region C.argRegion

/-- The box of the coordinates one step inside the region. -/
def innerRegion : GridBox := GridBox.shrink C.region fun _ : Fin n => 1

/-- The boxes of the arguments as far inside as a step of every coordinate moves them. -/
def innerArgRegion : GridBox :=
  GridBox.shrink C.argRegion fun j : Fin D.numTerms => ∑ i, ((D.term j).coeff i).natAbs

/-- The inner region: a point within a step of it is in the region. -/
def innerSet : Set (Fin n → ℝ) := boxSet D C.innerRegion (C.innerArgRegion D)

/-- The norm as a matrix. -/
noncomputable def normMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k =>
    (((C.norm.getD i []).getD k (0, 0)).1 - (((C.norm.getD i []).getD k (0, 0)).2 : ℝ)) / 2 ^ 6

/-- The ellipsoid around a point. -/
def core (x₀ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∑ i, (C.normMatrix.mulVec (x - x₀) i) ^ 2 ≤ ((C.radius : ℝ) / 2 ^ 10) ^ 2}

/-- The constants of the plane. -/
def program : PlaneProgram := PlaneProgram.compile D C.plane C.argRegion

/-- The line over a real point in direction `j`, at the height of the certificate above the real
line when `up`, else below. -/
def linePlane (j : Fin n) (up : Bool) : PlaneData n where
  slant _ _ := 0
  saddleRe := List.ofFn fun _ : Fin n => (0, 0)
  saddleIm := List.ofFn fun i : Fin n =>
    if i = j then (bif up then ((C.height : ℤ), (C.height : ℤ)) else (-(C.height : ℤ), -C.height))
    else (0, 0)

/-- The region and the data are as the proofs need. -/
def valid : Bool :=
  decide (C.region.length = n) && decide (C.argRegion.length = D.numTerms) &&
    (C.region.all fun I => decide (I.2 ≤ 256)) &&
    (C.argRegion.all fun I => decide (1 ≤ I.1) && decide (I.2 ≤ 255)) &&
    PlaneProgram.fits D C.plane &&
    (List.finRange n).all fun j =>
      PlaneProgram.fits D (C.linePlane j true) && PlaneProgram.fits D (C.linePlane j false)

/-- The test of the segments over the shell of the region. -/
noncomputable def segmentCheck (Q : PlaneProgram) : Bool :=
  GridBox.covers
    (fun b => Q.inside C.innerRegion (C.innerArgRegion D) b ||
      Q.below false true b (Nat.mul C.level 65536))
    64 C.region

/-- The test of the lines over the region, and with it of the sides over the shell. -/
noncomputable def lineCheck : Bool :=
  GridBox.covers
    (fun b => (List.finRange n).all fun j => [true, false].all fun up =>
      (PlaneProgram.compile D (C.linePlane j up) C.argRegion).below false true b
        (Nat.add (Nat.mul C.level 65536) (Nat.mul C.height 421657428)))
    64 C.region

/-- Continues with the upper bound `A - B` and the lower bound `A' - B'` of a row applied to the
differences of the points of the box and of the saddle's box, in units of `2⁻²³`. -/
noncomputable def rowScan (row : List (ℕ × ℕ)) (k : ℕ → ℕ → ℕ → ℕ → ℕ) :
    GridBox → GridBox → ℕ → ℕ → ℕ → ℕ → ℕ :=
  List.rec (fun _ _ => k)
    (fun (e : ℕ × ℕ) _ f (b s : GridBox) A B A' B' =>
      List.rec 0 (fun (I : ℕ × ℕ) bs _ => List.rec 0 (fun (S : ℕ × ℕ) ss _ =>
        f bs ss
          (Nat.add A (Nat.add (Nat.mul e.1 (Nat.mul I.2 512)) (Nat.mul e.2 S.2)))
          (Nat.add B (Nat.add (Nat.mul e.1 S.1) (Nat.mul e.2 (Nat.mul I.1 512))))
          (Nat.add A' (Nat.add (Nat.mul e.1 (Nat.mul I.1 512)) (Nat.mul e.2 S.1)))
          (Nat.add B' (Nat.add (Nat.mul e.1 S.2) (Nat.mul e.2 (Nat.mul I.2 512))))) s) b)
    row

/-- The sum of the squares of the greatest absolute values, in units of `2⁻²³`, of the rows of the
norm on a box. -/
noncomputable def rowBounds (b : GridBox) : List (List (ℕ × ℕ)) → ℕ :=
  List.rec 0 fun row _ ih =>
    rowScan row (fun A B A' B' =>
        natForce A fun A => natForce B fun B => natForce A' fun A' => natForce B' fun B' =>
        natForce (natMax (natMax (Nat.sub A B) (Nat.sub B A)) (natMax (Nat.sub A' B') (Nat.sub B' A')))
          fun M => Nat.add (Nat.mul M M) ih)
      b (List.ofFn fun i : Fin n =>
        ((C.plane.saddleRe.range i).1.toNat, (C.plane.saddleRe.range i).2.toNat)) 0 0 0 0

/-- The box lies in the ellipsoid around every point of the saddle's box. -/
noncomputable def inCore (b : GridBox) : Bool :=
  Nat.ble (C.rowBounds b C.norm) (Nat.mul (Nat.mul C.radius 8192) (Nat.mul C.radius 8192))

/-- The test of the plane off the ellipsoid. -/
noncomputable def farCheck (Q : PlaneProgram) : Bool :=
  decide (C.norm.length = n) && (C.norm.all fun row => decide (row.length = n)) &&
    ((List.finRange n).all fun i =>
      decide (0 ≤ (C.plane.saddleRe.range i).1) && decide (0 ≤ (C.plane.saddleRe.range i).2)) &&
    GridBox.covers
      (fun b => C.inCore b || Q.below false false b (Nat.mul C.planeLevel 65536))
      64 C.region

/-- The test of the value at the saddle, with the number of pieces of the segment above it. -/
def valueCheck (pieces : ℕ) : Bool :=
  ((List.finRange n).all fun i => decide (0 ≤ (C.plane.saddleRe.range i).1)) &&
    ((List.finRange D.numTerms).all fun j =>
      decide (0 < (D.term j).atN * 2 ^ 17 + lowerForm (D.term j).coeff C.plane.saddleRe) &&
        decide ((D.term j).atN * 2 ^ 17 + upperForm (D.term j).coeff C.plane.saddleRe < 2 ^ 17)) &&
    match D.startBound 9 C.plane.saddleRe
      (List.ofFn fun i : Fin n =>
        ((C.plane.saddleRe.range i).1 / 512, (C.plane.saddleRe.range i).2 / 512 + 1))
      C.plane.saddleIm pieces with
    | some B => decide (B ≤ -((C.saddleLevel : ℤ) * (256 * 2 ^ 9)))
    | none => false

end PlaneCertificate

end VolumeConjecture.ModularityAux
