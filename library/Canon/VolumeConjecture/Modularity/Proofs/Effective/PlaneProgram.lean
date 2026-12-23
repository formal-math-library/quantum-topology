import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneData
import Canon.VolumeConjecture.Modularity.Proofs.Effective.HeightLines

/-!
# A fast bound of the potential on a plane over a box

The real part of the potential at `x + i y` is a sum of heights plus a phase that is bilinear in
`x` and `y`.  On a plane `y = v + A (x - x₀)` over a box of grid steps the heights have affine
bounds from the table and the phase is quadratic, so one linear form and an error bound it.  The
constants of a sum and a plane are compiled into packed numbers, digit `j` for the symbol `j` or
`i` for the coordinate `i`, so that one multiplication serves all symbols or all coordinates.

## Main definitions

* `VolumeConjecture.ModularityAux.PlaneProgram`: the compiled constants.
* `PlaneProgram.compile`: compilation.
* `PlaneProgram.below`: the test that the bound on a box is below a level.

## Implementation notes

The bodies use raw recursors, continuations and the functions of `Nat` that the kernel computes
with binary numbers, because the tests are evaluated by `decide +kernel` on thousands of boxes.
A value is forced only where it is used more than once and is worth more than the forcing, and
there are no `let`s, as the kernel copies the rest of a body for each.
-/

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

/-- The digits `f i`, `i < n`, of size `2 ^ 96`. -/
def packWide : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => (packWide fun i => f i.succ) * 2 ^ 96 + f 0

/-- The digit at place `0`. -/
def lastDigit (G : ℕ) : ℕ := Nat.land G 79228162514264337593543950335

/-- The number without its digit at place `0`. -/
def dropDigit (G : ℕ) : ℕ := Nat.shiftRight G 96

/-- The digit shifted by `s` places of bits. -/
def digitAt (s G : ℕ) : ℕ := lastDigit (Nat.shiftRight G s)

/-- A box in grid steps. -/
abbrev GridBox := List (ℕ × ℕ)

/-- The point lies in the box, its coordinates measured in units of `1/256`. -/
def GridBox.Mem {n : ℕ} (b : GridBox) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ((b.getD i (0, 0)).1 : ℝ) ≤ x i * 256 ∧ x i * 256 ≤ ((b.getD i (0, 0)).2 : ℝ)

/-- The compiled constants of a symbol. -/
structure TermData where
  /-- The absolute value of the exponent. -/
  weight : ℕ
  /-- The height of the symbol counts positively. -/
  positive : Bool
  /-- The least value of `256` times the argument. -/
  lo : ℕ
  /-- The greatest value of `256` times the argument. -/
  hi : ℕ
  /-- The positive parts of the coefficients of the argument, packed over the coordinates. -/
  argPos : ℕ
  /-- The negative parts of the coefficients of the argument. -/
  argNeg : ℕ
  /-- The positive parts of the coefficients of the height. -/
  dirPos : ℕ
  /-- The negative parts of the coefficients of the height. -/
  dirNeg : ℕ
  deriving DecidableEq

/-- The compiled constants of a coordinate, packed over the symbols or over the coordinates. -/
structure ColumnData where
  /-- The positive parts of the coefficients of the arguments. -/
  argPos : ℕ
  /-- The negative parts of the coefficients of the arguments. -/
  argNeg : ℕ
  /-- The positive parts of the coefficients of the heights. -/
  dirPos : ℕ
  /-- The negative parts of the coefficients of the heights. -/
  dirNeg : ℕ
  /-- The positive parts of the symmetrised quadratic part of the phase. -/
  gradPos : ℕ
  /-- The negative parts of the symmetrised quadratic part of the phase. -/
  gradNeg : ℕ
  /-- The moduli of the quadratic part of the phase. -/
  hess : ℕ
  deriving DecidableEq

/-- The constants of a sum and a plane. -/
structure PlaneProgram where
  /-- The symbols. -/
  terms : List TermData
  /-- The coordinates. -/
  columns : List ColumnData
  /-- The positive parts of the constants of `256` times the arguments. -/
  basePos : ℕ
  /-- The negative parts of the constants of `256` times the arguments. -/
  baseNeg : ℕ
  /-- The positive parts of the lower ends of the offsets of the heights. -/
  offsetPos : ℕ
  /-- The negative parts of the lower ends of the offsets of the heights. -/
  offsetNeg : ℕ
  /-- The lengths of the intervals of the offsets of the heights. -/
  offsetWidth : ℕ
  /-- The positive parts of the linear part of the phase. -/
  linPos : ℕ
  /-- The negative parts of the linear part of the phase. -/
  linNeg : ℕ
  /-- The positive part of twice the constant of the phase. -/
  constPos : ℕ
  /-- The negative part of twice the constant of the phase. -/
  constNeg : ℕ
  /-- A bound of the error of the offsets in the phase. -/
  offsetError : ℕ
  deriving DecidableEq

namespace PlaneProgram

variable {n : ℕ} (D : DilogData n) (P : PlaneData n) (argRegion : GridBox)

/-- The linear form `256` times the factor of the height `l` in the phase, at the grid steps. -/
def phaseFactorMax (l : Fin n) : ℕ :=
  (128 * D.slopeRow l).natAbs + 256 * ∑ i, (D.slopeMatrix i l).natAbs

/-- The quadratic part of the phase in the grid steps. -/
def phaseQuad (i k : Fin n) : ℤ := ∑ l, D.slopeMatrix i l * P.slant l k

/-- The linear part of the phase in the grid steps. -/
def phaseLin (i : Fin n) : ℤ :=
  ∑ l, (128 * D.slopeRow l * P.slant l i + D.slopeMatrix i l * (P.offset l).1)

/-- The constant of the phase. -/
def phaseConst : ℤ := ∑ l, 128 * D.slopeRow l * (P.offset l).1

/-- Compilation. -/
def compile : PlaneProgram where
  terms := List.ofFn fun j =>
    { weight := (D.term j).sign.natAbs
      positive := decide ((D.term j).sign ≤ 0)
      lo := (argRegion.getD j (0, 0)).1
      hi := (argRegion.getD j (0, 0)).2
      argPos := packWide fun i => ((D.term j).coeff i).toNat
      argNeg := packWide fun i => (-(D.term j).coeff i).toNat
      dirPos := packWide fun i => (P.dirSlope (D.term j).coeff i).toNat
      dirNeg := packWide fun i => (-P.dirSlope (D.term j).coeff i).toNat }
  columns := List.ofFn fun k =>
    { argPos := packWide fun j => ((D.term j).coeff k).toNat
      argNeg := packWide fun j => (-(D.term j).coeff k).toNat
      dirPos := packWide fun j => (P.dirSlope (D.term j).coeff k).toNat
      dirNeg := packWide fun j => (-P.dirSlope (D.term j).coeff k).toNat
      gradPos := packWide fun i => (phaseQuad D P i k + phaseQuad D P k i).toNat
      gradNeg := packWide fun i => (-(phaseQuad D P i k + phaseQuad D P k i)).toNat
      hess := packWide fun i => (phaseQuad D P i k).natAbs }
  basePos := packWide fun j => (256 * (D.term j).atN).toNat
  baseNeg := packWide fun j => (-256 * (D.term j).atN).toNat
  offsetPos := packWide fun j => (lowerForm (D.term j).coeff P.offsetBox).toNat
  offsetNeg := packWide fun j => (-lowerForm (D.term j).coeff P.offsetBox).toNat
  offsetWidth := packWide fun j =>
    (upperForm (D.term j).coeff P.offsetBox - lowerForm (D.term j).coeff P.offsetBox).toNat
  linPos := packWide fun i => (phaseLin D P i).toNat
  linNeg := packWide fun i => (-phaseLin D P i).toNat
  constPos := (2 * phaseConst D P).toNat
  constNeg := (-(2 * phaseConst D P)).toNat
  offsetError := 823550 * ∑ l, phaseFactorMax D l * ((P.offset l).2 - (P.offset l).1).toNat

/-- The totals after the symbols: the value at the centre, and the coefficients of the grid steps
packed over the coordinates. -/
abbrev TermCont : Type := ℕ → ℕ → ℕ → ℕ → Bool

/-- A multiple of a packed vector with positive part `u` and negative part `v`, added. -/
def addSigned (acc mP mN u v : ℕ) : ℕ := Nat.add acc (Nat.add (Nat.mul mP u) (Nat.mul mN v))

/-- Adds an affine bound of a height with slopes `mPos - mNeg` and `θ`: `positive` when it counts
positively, `flip` when the real part was reflected, `up` when the centre height is not negative.
Slopes from `2 ^ 70` on are refused, so that no digit of the coefficients overflows. -/
noncomputable def addLine (T : TermData) (positive flip up : Bool) (θref : ℕ)
    (totPos totNeg coPos coNeg : ℕ) (k : TermCont) : LineCont Bool :=
  fun gPos gNeg mPos mNeg θ =>
  natForce (Bool.rec (Bool.rec (Nat.mul T.weight mNeg) (Nat.mul T.weight mPos) positive)
    (Bool.rec (Nat.mul T.weight mPos) (Nat.mul T.weight mNeg) positive) flip) fun mP =>
  natForce (Nat.sub (Nat.add (Nat.mul T.weight mPos) (Nat.mul T.weight mNeg)) mP) fun mN =>
  natForce (Bool.rec (Bool.rec (Nat.mul T.weight θ) 0 positive)
    (Bool.rec 0 (Nat.mul T.weight θ) positive) up) fun tP =>
  Bool.rec false
    (k
      (Nat.add totPos (Bool.rec (Nat.mul T.weight gNeg) (Nat.mul T.weight (Nat.add gPos θref))
        positive))
      (Nat.add totNeg (Bool.rec (Nat.mul T.weight (Nat.add gPos θref)) (Nat.mul T.weight gNeg)
        positive))
      (addSigned (addSigned coPos mP mN T.argPos T.argNeg) tP (Nat.sub (Nat.mul T.weight θ) tP)
        T.dirPos T.dirNeg)
      (addSigned (addSigned coNeg mN mP T.argPos T.argNeg) (Nat.sub (Nat.mul T.weight θ) tP) tP
        T.dirPos T.dirNeg))
    (Nat.ble (Nat.add (Nat.add (Nat.mul T.weight mPos) (Nat.mul T.weight mNeg))
      (Nat.mul T.weight θ)) 1180591620717411303424)

/-- Bounds a height on an interval left of `1/2` and adds it. -/
noncomputable def addSide (T : TermData) (positive flip up exact major : Bool)
    (p q aPos aNeg a off y₁ y₂ totPos totNeg coPos coNeg : ℕ) (k : TermCont) : Bool :=
  Bool.rec
    (lowerLine p q aPos aNeg y₁ y₂ (!major && exact) fun gP gN mP mN θ =>
      addLine T false flip up (Nat.mul θ (Nat.sub (Nat.sub a off) y₁)) totPos totNeg coPos coNeg k
        gP gN mP mN θ)
    (upperLine p q aPos aNeg y₁ y₂ (exact && Nat.blt y₁ y₂) fun gP gN mP mN θ =>
      addLine T true flip up (Nat.mul θ (Nat.sub (Nat.add a off) y₁)) totPos totNeg coPos coNeg k
        gP gN mP mN θ)
    positive

/-- Bounds a height on an interval across `1/2` and adds it. -/
noncomputable def addMiddle (T : TermData) (flip : Bool) (p q aPos aNeg y₁ y₂ : ℕ)
    (totPos totNeg coPos coNeg : ℕ) (k : TermCont) : Bool :=
  middleLine p q aPos aNeg y₁ y₂ (addLine T true flip true 0 totPos totNeg coPos coNeg k)

/-- Chooses the bound of one symbol by its interval and adds it. -/
noncomputable def addRange (T : TermData) (up exact major : Bool)
    (p q midPos midNeg a off y₁ y₂ totPos totNeg coPos coNeg : ℕ) (k : TermCont) : Bool :=
  Bool.rec
    (Bool.rec
      (Bool.rec
        (addMiddle T true (Nat.sub 256 q) (Nat.sub 256 p) (Nat.add 256 midNeg) midPos
          (Bool.rec y₁ 0 major) y₂ totPos totNeg coPos coNeg k)
        (addMiddle T false p q midPos midNeg (Bool.rec y₁ 0 major) y₂ totPos totNeg coPos coNeg k)
        T.positive)
      (addSide T (!T.positive) true up exact major (Nat.sub 256 q) (Nat.sub 256 p)
        (Nat.add 256 midNeg) midPos a off y₁ y₂ totPos totNeg coPos coNeg k)
      (Nat.ble 128 p))
    (addSide T T.positive false up exact major p q midPos midNeg a off y₁ y₂
      totPos totNeg coPos coNeg k)
    (Nat.ble q 128)

/-- Bounds the value on the real line of a symbol whose argument crosses an integer, `u` past it on
the side of positive height, and adds it. -/
noncomputable def addJump (T : TermData) (u totPos totNeg coPos coNeg : ℕ) (k : TermCont) : Bool :=
  upperLine 0 u 0 0 0 0 false fun gPos gNeg mPos mNeg _ =>
  natForce (Nat.add totPos (Nat.mul T.weight (natMax (Nat.sub gPos gNeg)
    (Nat.sub (Nat.add gPos (Nat.mul mPos u)) (Nat.add gNeg (Nat.mul mNeg u)))))) fun totPos =>
  k totPos totNeg coPos coNeg

/-- Adds the bound of one symbol on the real line to the totals, the argument taken modulo one,
as the value is periodic. -/
noncomputable def addReal (T : TermData) (loPos loNeg hiPos hiNeg midPos midNeg : ℕ)
    (totPos totNeg coPos coNeg : ℕ) (k : TermCont) : Bool :=
  natForce (Nat.sub (Nat.add loPos 4096) loNeg) fun p =>
  natForce (Nat.mul 256 (Nat.div p 256)) fun m =>
  natForce (Nat.sub p m) fun p =>
  natForce (Nat.sub (Nat.sub (Nat.add hiPos 4096) hiNeg) m) fun q =>
  Bool.rec
    (Bool.rec false
      (Bool.rec
        (Bool.rec false
          (natForce (Bool.rec (Nat.sub 256 p) (Nat.sub q 256) T.positive) fun u =>
            addJump T u totPos totNeg coPos coNeg k)
          (Nat.ble q 384 && Nat.ble 128 p))
        (addRange T true false false p q (Nat.add midPos 4096) (Nat.add midNeg m) 0 0 0 0
          totPos totNeg coPos coNeg k)
        (Nat.ble q 256))
      (Nat.ble loNeg (Nat.add loPos 4096)))
    (k totPos totNeg coPos coNeg)
    (Nat.beq T.weight 0)

/-- Adds the bound of one symbol to the totals.  An empty range of the argument passes. -/
noncomputable def addTerm (T : TermData) (major : Bool)
    (loPos loNeg hiPos hiNeg midPos midNeg yPos yNeg yHi yOff : ℕ)
    (totPos totNeg coPos coNeg : ℕ) (k : TermCont) : Bool :=
  natForce (natMax T.lo (Nat.sub loPos loNeg)) fun p =>
  natForce (natMin T.hi (Nat.sub hiPos hiNeg)) fun q =>
  natForce (Nat.add (Nat.sub yPos yNeg) (Nat.sub yNeg yPos)) fun a =>
  natForce (Nat.add a (Nat.add yHi yOff)) fun y₂ =>
  natForce (Nat.sub a (Nat.add yHi yOff)) fun y₁ =>
  Bool.rec true
    (Bool.rec
      (Bool.rec false
        (addRange T (Nat.ble yNeg yPos) (Nat.ble (Nat.add yHi yOff) a) major
          p q midPos midNeg a yOff y₁ y₂ totPos totNeg coPos coNeg k)
        (Nat.ble y₂ 655360 && Nat.ble q 256))
      (k totPos totNeg coPos coNeg)
      (Nat.beq T.weight 0))
    (Nat.ble p q && Nat.ble hiNeg hiPos)

/-- A continuation taking the packed data of the arguments and heights of all symbols. -/
abbrev ColumnCont : Type := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

/-- Sums the packed data of the arguments and heights over the coordinates. -/
noncomputable def scanColumns (cols : List ColumnData) : GridBox → ColumnCont → ColumnCont :=
  List.rec (fun _ k => k) (fun C _ ih b k =>
    List.rec k (fun I rest _ loP loN hiP hiN midP midN yP yN yW =>
      natForce (Nat.div (Nat.add I.1 I.2) 2) fun c =>
      ih rest k
        (Nat.add loP (Nat.mul I.1 C.argPos)) (Nat.add loN (Nat.mul I.2 C.argNeg))
        (Nat.add hiP (Nat.mul I.2 C.argPos)) (Nat.add hiN (Nat.mul I.1 C.argNeg))
        (Nat.add midP (Nat.mul c C.argPos)) (Nat.add midN (Nat.mul c C.argNeg))
        (Nat.add yP (Nat.mul c C.dirPos)) (Nat.add yN (Nat.mul c C.dirNeg))
        (Nat.add yW (Nat.mul (Nat.sub I.2 c) (Nat.add C.dirPos C.dirNeg)))) b) cols

/-- The bounds of all symbols, the first at the shift `0` of the packed data. -/
noncomputable def scanTerms (real major : Bool) (ts : List TermData)
    (loP loN hiP hiN midP midN yP yN yW yOff : ℕ) (k : TermCont) : ℕ → TermCont :=
  List.rec (fun _ tP tN cP cN => k tP tN cP cN)
    (fun T _ ih s tP tN cP cN =>
      Bool.rec
        (addTerm T major (digitAt s loP) (digitAt s loN) (digitAt s hiP) (digitAt s hiN)
          (digitAt s midP) (digitAt s midN) (digitAt s yP) (digitAt s yN) (digitAt s yW)
          (digitAt s yOff) tP tN cP cN (natForce (Nat.add s 96) fun s => ih s))
        (addReal T (digitAt s loP) (digitAt s loN) (digitAt s hiP) (digitAt s hiN)
          (digitAt s midP) (digitAt s midN) tP tN cP cN (natForce (Nat.add s 96) fun s => ih s))
        real) ts

/-- The quadratic data of the phase at the centre. -/
noncomputable def scanPhase (cols : List ColumnData) : GridBox → (ℕ → ℕ → ℕ → Bool) →
    ℕ → ℕ → ℕ → Bool :=
  List.rec (fun _ k => k) (fun C _ ih b k =>
    List.rec k (fun I rest _ gP gN hs =>
      natForce (Nat.div (Nat.add I.1 I.2) 2) fun c =>
      ih rest k (Nat.add gP (Nat.mul c C.gradPos)) (Nat.add gN (Nat.mul c C.gradNeg))
        (Nat.add hs (Nat.mul (Nat.sub I.2 c) C.hess))) b) cols

/-- Closes the bound: the linear form at its greatest corner, with the gradient `gP - gN` and the
second order `hs` of the phase, each times `π`. -/
noncomputable def finishBound :
    GridBox → (ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → Bool) → Bool) :=
  fun b => List.rec (fun _ _ _ _ _ pos k => k pos)
    (fun I _ ih gP gN hs cP cN pos k =>
      natForce (Nat.div (Nat.add I.1 I.2) 2) fun c =>
      natForce (Nat.add (lastDigit cP) (Nat.mul 823549 (lastDigit gP))) fun a₁ =>
      natForce (Nat.add (lastDigit cN) (Nat.mul 823549 (lastDigit gN))) fun a₂ =>
      ih (dropDigit gP) (dropDigit gN) (dropDigit hs) (dropDigit cP) (dropDigit cN)
        (Nat.add pos (Nat.add (Nat.mul (Nat.sub c I.1) (Nat.sub a₂ a₁))
          (Nat.mul (Nat.sub I.2 c) (Nat.add (Nat.sub a₁ a₂)
            (Nat.add (Nat.add (lastDigit gP) (lastDigit gN))
              (Nat.mul 823550 (lastDigit hs))))))) k) b

/-- Adds the product of the centre with a packed pair to a pair. -/
noncomputable def centrePhase : GridBox → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  fun b => List.rec (fun _ _ pos neg k => k pos neg)
    (fun I _ ih sP sN pos neg k =>
      natForce (Nat.div (Nat.add I.1 I.2) 2) fun c =>
      ih (dropDigit sP) (dropDigit sN) (Nat.add pos (Nat.mul c (lastDigit sP)))
        (Nat.add neg (Nat.mul c (lastDigit sN))) k) b

/-- Adds the phase to the bound of the symbols and compares with the level. -/
noncomputable def closePhase (Q : PlaneProgram) (b : GridBox) (level tP tN cP cN : ℕ) :
    ℕ → ℕ → ℕ → Bool :=
  fun gP gN hs =>
  natForce (Nat.add gP Q.linPos) fun gP => natForce (Nat.add gN Q.linNeg) fun gN =>
  natForce hs fun hs => natForce cP fun cP => natForce cN fun cN =>
  centrePhase b (Nat.add gP Q.linPos) (Nat.add gN Q.linNeg) Q.constPos Q.constNeg fun sP sN =>
  natForce sP fun sP => natForce sN fun sN =>
  natForce (Nat.add (Nat.add tP (Nat.mul 411774 sP)) (Nat.add (Nat.add sP sN) Q.offsetError))
    fun tP =>
  natForce (Nat.add (Nat.add tN (Nat.mul 411774 sN)) level) fun tN =>
  finishBound b gP gN hs cP cN tP fun pos => Nat.blt pos tN

/-- The test that the bound on the box is below `level · 2⁻⁴⁶`: on the real line when `real`, and
otherwise on the plane, of the majorant when `major`; off the real line it passes when the region
does not meet the box. -/
noncomputable def below (Q : PlaneProgram) (real major : Bool) (b : GridBox) (level : ℕ) : Bool :=
  scanColumns Q.columns b
    (fun loP loN hiP hiN midP midN yP yN yW =>
      scanTerms real major Q.terms loP loN hiP hiN midP midN yP yN yW Q.offsetWidth
        (fun tP tN cP cN =>
          Bool.rec
            (scanPhase Q.columns b (closePhase Q b level tP tN cP cN) 0 0 0)
            (natForce cP fun cP => natForce cN fun cN =>
              finishBound b 0 0 0 cP cN tP fun pos => Nat.blt pos (Nat.add tN level))
            real)
        0 0 0 0 0)
    Q.basePos Q.baseNeg Q.basePos Q.baseNeg Q.basePos Q.baseNeg Q.offsetPos Q.offsetNeg 0

end PlaneProgram

end VolumeConjecture.ModularityAux
