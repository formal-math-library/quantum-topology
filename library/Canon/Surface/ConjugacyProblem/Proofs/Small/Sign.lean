/-
The orientation sign of an encoded homeomorphism of a listed surface, as a program.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Double.Program

/-!
# The sign of an encoded homeomorphism

An ordered triangle of a listed surface orients it.  The same orientation is given by the rotated
triangle and, across the edge of the first two labels, by the next triangle with those labels
exchanged.  A witness for an encoding is a chain of such triangles from one that carries three
points of a simplex of the first subdivision to one that carries their partners.  The encoded map
preserves the orientation if both triples of points turn the same way in these triangles, and
the turns are read from the determinants of the numerators.

* `checksWitness`, `witnessSign`: the test and the sign of a witness.
* `computable_checksWitness`, `computable_witnessSign`: both are computable.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.Conjugacy

/-- Three labels in order. -/
abbrev OrderedTriangle : Type := ℕ × ℕ × ℕ

/-- A witness: a chain of triangles and three positions in the lists of points. -/
abbrev SignWitness : Type := List OrderedTriangle × OrderedTriangle

/-- Whether the three labels span a triangle. -/
def isOrderedTriangle (c : ℕ × List (List ℕ)) (t : OrderedTriangle) : Bool :=
  !decide (t.1 = t.2.1) && !decide (t.1 = t.2.2) && !decide (t.2.1 = t.2.2) &&
    c.2.any fun m => hasLabel (faceLabels c m) t.1 && hasLabel (faceLabels c m) t.2.1 &&
      hasLabel (faceLabels c m) t.2.2

/-- Whether the second triangle is the first one rotated, or the one across its first edge with
that edge reversed. -/
def sameTurn (t t' : OrderedTriangle) : Bool :=
  decide (t' = (t.2.1, t.2.2, t.1)) ||
    (decide (t'.1 = t.2.1) && decide (t'.2.1 = t.1) && !decide (t'.2.2 = t.2.2))

/-- Whether the chain consists of triangles that turn the same way. -/
def checksChain (c : ℕ × List (List ℕ)) (l : List OrderedTriangle) : Bool :=
  !decide (l.length = 0) && l.all (isOrderedTriangle c) &&
    (List.range (l.length - 1)).all fun i =>
      sameTurn (l.getD i (0, 0, 0)) (l.getD (i + 1) (0, 0, 0))

/-- The first triangle of a witness. -/
def firstTriangle (w : SignWitness) : OrderedTriangle := w.1.getD 0 (0, 0, 0)

/-- The last triangle of a witness. -/
def lastTriangle (w : SignWitness) : OrderedTriangle := w.1.getD (w.1.length - 1) (0, 0, 0)

/-- The numerators of the point with the number `j`, read in the labels of the triangle. -/
def coordsIn (P : List (List ℕ)) (t : OrderedTriangle) (j : ℕ) : ℕ × ℕ × ℕ :=
  ((P.getD j []).getD t.1 0, (P.getD j []).getD t.2.1 0, (P.getD j []).getD t.2.2 0)

/-- Whether the point with the number `j` lies in the triangle. -/
def liesIn (P : List (List ℕ)) (t : OrderedTriangle) (j : ℕ) : Bool :=
  decide ((P.getD j []).sum = (coordsIn P t j).1 + (coordsIn P t j).2.1 + (coordsIn P t j).2.2)

/-- The positive part of the determinant of three rows. -/
def detPos (p q r : ℕ × ℕ × ℕ) : ℕ :=
  p.1 * q.2.1 * r.2.2 + p.2.1 * q.2.2 * r.1 + p.2.2 * q.1 * r.2.1

/-- The negative part of the determinant of three rows. -/
def detNeg (p q r : ℕ × ℕ × ℕ) : ℕ :=
  p.2.2 * q.2.1 * r.1 + p.2.1 * q.1 * r.2.2 + p.1 * q.2.2 * r.2.1

/-- Both parts of the determinant of the three points in the triangle. -/
def turnParts (P : List (List ℕ)) (t j : OrderedTriangle) : ℕ × ℕ :=
  (detPos (coordsIn P t j.1) (coordsIn P t j.2.1) (coordsIn P t j.2.2),
    detNeg (coordsIn P t j.1) (coordsIn P t j.2.1) (coordsIn P t j.2.2))

/-- Whether the three points span a triangle inside `t`. -/
def spansIn (P : List (List ℕ)) (t j : OrderedTriangle) : Bool :=
  liesIn P t j.1 && liesIn P t j.2.1 && liesIn P t j.2.2 &&
    !decide ((turnParts P t j).1 = (turnParts P t j).2)

/-- Whether the three points, in their order, turn as the triangle does. -/
def turnsWith (P : List (List ℕ)) (t j : OrderedTriangle) : Bool :=
  decide ((turnParts P t j).2 < (turnParts P t j).1)

/-- The test of a witness. -/
def checksWitness (c : ℕ × List (List ℕ)) (e : List (List ℕ) × List (List ℕ) × List (List ℕ))
    (w : SignWitness) : Bool :=
  checksChain c w.1 &&
    (e.2.2.any fun l => hasLabel l w.2.1 && hasLabel l w.2.2.1 && hasLabel l w.2.2.2) &&
    spansIn e.1 (firstTriangle w) w.2 && spansIn e.2.1 (lastTriangle w) w.2

/-- The sign of a witness: `true` if orientation is preserved. -/
def witnessSign (e : List (List ℕ) × List (List ℕ) × List (List ℕ)) (w : SignWitness) : Bool :=
  decide (turnsWith e.1 (firstTriangle w) w.2 = turnsWith e.2.1 (lastTriangle w) w.2)

section computable

open Computable (fst snd const)

variable {α : Type*} [Primcodable α]

theorem computable_isOrderedTriangle {c : α → ℕ × List (List ℕ)} {t : α → OrderedTriangle}
    (hc : Computable c) (ht : Computable t) :
    Computable fun x => isOrderedTriangle (c x) (t x) := by
  have h1 := fst.comp ht
  have h2 := fst.comp (snd.comp ht)
  have h3 := snd.comp (snd.comp ht)
  have hl := computable_faceLabels (hc.comp fst) (snd : Computable (Prod.snd : α × List ℕ → _))
  exact computable_and (computable_and (computable_and
    (Primrec.not.to_comp.comp (computable_beq h1 h2))
    (Primrec.not.to_comp.comp (computable_beq h1 h3)))
    (Primrec.not.to_comp.comp (computable_beq h2 h3)))
    (computable_any (snd.comp hc) (computable_and (computable_and
      (computable_hasLabel hl (h1.comp fst)) (computable_hasLabel hl (h2.comp fst)))
      (computable_hasLabel hl (h3.comp fst))).to₂)

theorem computable_sameTurn {t t' : α → OrderedTriangle} (ht : Computable t)
    (ht' : Computable t') : Computable fun x => sameTurn (t x) (t' x) :=
  computable_or
    (computable_beq ht' ((fst.comp (snd.comp ht)).pair
      ((snd.comp (snd.comp ht)).pair (fst.comp ht))))
    (computable_and (computable_and (computable_beq (fst.comp ht') (fst.comp (snd.comp ht)))
      (computable_beq (fst.comp (snd.comp ht')) (fst.comp ht)))
      (Primrec.not.to_comp.comp
        (computable_beq (snd.comp (snd.comp ht')) (snd.comp (snd.comp ht)))))

theorem computable_checksChain {c : α → ℕ × List (List ℕ)} {l : α → List OrderedTriangle}
    (hc : Computable c) (hl : Computable l) : Computable fun x => checksChain (c x) (l x) :=
  computable_and (computable_and
    (Primrec.not.to_comp.comp (computable_beq (Computable.list_length.comp hl) (const 0)))
    (computable_all hl (computable_isOrderedTriangle (hc.comp fst) snd).to₂))
    (computable_all (computable_range (Primrec.nat_sub.to_comp.comp
      (Computable.list_length.comp hl) (const 1)))
      (computable_sameTurn (computable_getD (0, 0, 0) (hl.comp fst) snd)
        (computable_getD (0, 0, 0) (hl.comp fst) (Computable.succ.comp snd))).to₂)

theorem computable_coordsIn {P : α → List (List ℕ)} {t : α → OrderedTriangle} {j : α → ℕ}
    (hP : Computable P) (ht : Computable t) (hj : Computable j) :
    Computable fun x => coordsIn (P x) (t x) (j x) :=
  have hrow := computable_getD [] hP hj
  (computable_getD 0 hrow (fst.comp ht)).pair
    ((computable_getD 0 hrow (fst.comp (snd.comp ht))).pair
      (computable_getD 0 hrow (snd.comp (snd.comp ht))))

theorem computable_liesIn {P : α → List (List ℕ)} {t : α → OrderedTriangle} {j : α → ℕ}
    (hP : Computable P) (ht : Computable t) (hj : Computable j) :
    Computable fun x => liesIn (P x) (t x) (j x) :=
  have h := computable_coordsIn hP ht hj
  have hsum : Computable fun l : List ℕ => l.sum :=
    (Primrec.list_foldr Primrec.id (Primrec.const 0) (Primrec.nat_add.comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).to_comp.of_eq
      fun _ => List.sum_eq_foldr.symm
  computable_beq (hsum.comp (computable_getD [] hP hj))
    (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (fst.comp h)
      (fst.comp (snd.comp h))) (snd.comp (snd.comp h)))

theorem computable_turnParts {P : α → List (List ℕ)} {t j : α → OrderedTriangle}
    (hP : Computable P) (ht : Computable t) (hj : Computable j) :
    Computable fun x => turnParts (P x) (t x) (j x) :=
  have mul : ∀ {f g h : α → ℕ}, Computable f → Computable g → Computable h →
      Computable fun x => f x * g x * h x := fun hf hg hh =>
    Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp hf hg) hh
  have add : ∀ {f g h : α → ℕ}, Computable f → Computable g → Computable h →
      Computable fun x => f x + g x + h x := fun hf hg hh =>
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hf hg) hh
  have hp := computable_coordsIn hP ht (fst.comp hj)
  have hq := computable_coordsIn hP ht (fst.comp (snd.comp hj))
  have hr := computable_coordsIn hP ht (snd.comp (snd.comp hj))
  have p1 := fst.comp hp
  have p2 := fst.comp (snd.comp hp)
  have p3 := snd.comp (snd.comp hp)
  have q1 := fst.comp hq
  have q2 := fst.comp (snd.comp hq)
  have q3 := snd.comp (snd.comp hq)
  have r1 := fst.comp hr
  have r2 := fst.comp (snd.comp hr)
  have r3 := snd.comp (snd.comp hr)
  (add (mul p1 q2 r3) (mul p2 q3 r1) (mul p3 q1 r2)).pair
    (add (mul p3 q2 r1) (mul p2 q1 r3) (mul p1 q3 r2))

theorem computable_spansIn {P : α → List (List ℕ)} {t j : α → OrderedTriangle}
    (hP : Computable P) (ht : Computable t) (hj : Computable j) :
    Computable fun x => spansIn (P x) (t x) (j x) :=
  have h := computable_turnParts hP ht hj
  computable_and (computable_and (computable_and (computable_liesIn hP ht (fst.comp hj))
    (computable_liesIn hP ht (fst.comp (snd.comp hj))))
    (computable_liesIn hP ht (snd.comp (snd.comp hj))))
    (Primrec.not.to_comp.comp (computable_beq (fst.comp h) (snd.comp h)))

/-- The test of a witness is computable. -/
theorem computable_checksWitness {c : α → ℕ × List (List ℕ)}
    {e : α → List (List ℕ) × List (List ℕ) × List (List ℕ)} {w : α → SignWitness}
    (hc : Computable c) (he : Computable e) (hw : Computable w) :
    Computable fun x => checksWitness (c x) (e x) (w x) := by
  have hchain := fst.comp hw
  have hj := snd.comp hw
  exact computable_and (computable_and (computable_and (computable_checksChain hc hchain)
    (computable_any (snd.comp (snd.comp he)) (computable_and (computable_and
      (computable_hasLabel snd ((fst.comp hj).comp fst))
      (computable_hasLabel snd ((fst.comp (snd.comp hj)).comp fst)))
      (computable_hasLabel snd ((snd.comp (snd.comp hj)).comp fst))).to₂))
    (computable_spansIn (fst.comp he) (computable_getD (0, 0, 0) hchain (const 0)) hj))
    (computable_spansIn (fst.comp (snd.comp he)) (computable_getD (0, 0, 0) hchain
      (Primrec.nat_sub.to_comp.comp (Computable.list_length.comp hchain) (const 1))) hj)

/-- The sign of a witness is computable. -/
theorem computable_witnessSign {e : α → List (List ℕ) × List (List ℕ) × List (List ℕ)}
    {w : α → SignWitness} (he : Computable e) (hw : Computable w) :
    Computable fun x => witnessSign (e x) (w x) := by
  have hchain := fst.comp hw
  have turns : ∀ {P : α → List (List ℕ)} {t : α → OrderedTriangle}, Computable P → Computable t →
      Computable fun x => turnsWith (P x) (t x) (w x).2 := fun hP ht =>
    have h := computable_turnParts hP ht (snd.comp hw)
    Primrec.nat_lt.decide.to_comp.comp (snd.comp h) (fst.comp h)
  exact computable_beq (turns (fst.comp he) (computable_getD (0, 0, 0) hchain (const 0)))
    (turns (fst.comp (snd.comp he)) (computable_getD (0, 0, 0) hchain
      (Primrec.nat_sub.to_comp.comp (Computable.list_length.comp hchain) (const 1))))

end computable

end NormalSurfaces.Conjugacy
