import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Unfold
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Volume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.BlochWigner
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.CrossRatio
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEightRigidity
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.AlgebraicCertificate

/-!
# Certified gluings of ideal tetrahedra over a number field

Finite data over `ℤ[u]`: vertices, pairing matrices, the walks round the edges and the root.  The
tests are run by the kernel and give a matched gluing with closed edges, shapes in the upper
half-plane and the volume of the glued space as a sum of values of the Bloch–Wigner function.

Where the source solves the gluing equations numerically, the equations are checked exactly in
`ℤ[u]`; only signs and the one full turn at each edge use the balls.

## Main definitions

* `VolumeConjecture.Expansion.GluingData`: the data.
* `VolumeConjecture.Expansion.GluingData.IsValid`: the tests.
* `VolumeConjecture.Expansion.GluingData.shape`: the shapes.

## Main results

* `VolumeConjecture.Expansion.GluingData.IsValid.isMatched`
* `VolumeConjecture.Expansion.GluingData.IsValid.isGauge`
* `VolumeConjecture.Expansion.GluingData.IsValid.hasHyperbolicVolume`
-/

noncomputable section

open Matrix
open scoped ComplexConjugate MatrixGroups Real

namespace VolumeConjecture.Expansion

open Canon Canon.UpperHalfSpace3 Canon.IdealTetrahedron

/-- A two by two matrix of elements over an integer denominator. -/
structure MatrixData where
  /-- The denominator. -/
  den : ℤ
  /-- The first entry of the first row. -/
  a : List ℤ
  /-- The second entry of the first row. -/
  b : List ℤ
  /-- The first entry of the second row. -/
  c : List ℤ
  /-- The second entry of the second row. -/
  d : List ℤ

/-- The value of a matrix of elements. -/
def MatrixData.value (u : ℂ) (P : MatrixData) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![coeffValue u P.a, coeffValue u P.b; coeffValue u P.c, coeffValue u P.d]

/-- The adjugate. -/
def MatrixData.adj (P : MatrixData) : MatrixData :=
  ⟨P.den, P.d, smulCoeffs (-1) P.b, smulCoeffs (-1) P.c, P.a⟩

/-- The identity. -/
def MatrixData.one : MatrixData :=
  ⟨1, [1], [], [], [1]⟩

/-- Data for a gluing of `n` ideal tetrahedra. -/
structure GluingData (n : ℕ) where
  /-- The field. -/
  root : RootData
  /-- The null vectors at the vertices. -/
  vertex : Fin n → Fin 4 → List ℤ × List ℤ
  /-- The tetrahedron across a face. -/
  neighbour : Fin n → Fin 4 → Fin n
  /-- The correspondence of the vertices across a face. -/
  across : Fin n → Fin 4 → Fin 4 → Fin 4
  /-- The matrices of the pairings. -/
  pairing : Fin n → Fin 4 → MatrixData
  /-- The edges: a tetrahedron, two of its vertices, and the valence. -/
  cycles : List (Fin n × Fin 4 × Fin 4 × ℕ)
  /-- For each tetrahedron the edge at which the shape is taken. -/
  shapeEdge : Fin n → Fin 4 × Fin 4

/-- The inverse of a map of four points, found by search. -/
def searchInverse (f : Fin 4 → Fin 4) (b : Fin 4) : Fin 4 :=
  if f 0 = b then 0 else if f 1 = b then 1 else if f 2 = b then 2 else 3

/-- A map of four points as a permutation, the identity when it is none. -/
def permOf (f : Fin 4 → Fin 4) : Equiv.Perm (Fin 4) :=
  if h : ∀ b, searchInverse f (f b) = b ∧ f (searchInverse f b) = b then
    ⟨f, searchInverse f, fun b => (h b).1, fun b => (h b).2⟩
  else 1

/-- A permutation that takes `0` to `k` and `1` to `l`. -/
def edgePerm (k l : Fin 4) : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 k * Equiv.swap 1 (Equiv.swap 0 k l)

namespace GluingData

variable {n : ℕ} (D : GluingData n)

/-- The permutation across a face. -/
def perm (i : Fin n) (a : Fin 4) : Equiv.Perm (Fin 4) :=
  permOf (D.across i a)

/-- The next flag round an edge. -/
def nextFlag (F : IdealGluing.Flag (Fin n)) : IdealGluing.Flag (Fin n) :=
  (D.neighbour F.1 (F.2 3), D.perm F.1 (F.2 3) * F.2 * Equiv.swap 2 3)

/-- The flags met round an edge. -/
def edgeFlag (c : Fin n × Fin 4 × Fin 4 × ℕ) (t : ℕ) : IdealGluing.Flag (Fin n) :=
  D.nextFlag^[t] (c.1, edgePerm c.2.1 c.2.2.1)

/-- The matrix product of two matrices of elements. -/
def matMul (P Q : MatrixData) : MatrixData :=
  let m := D.root.mulElt
  ⟨P.den * Q.den, addCoeffs (m P.a Q.a) (m P.b Q.c), addCoeffs (m P.a Q.b) (m P.b Q.d),
    addCoeffs (m P.c Q.a) (m P.d Q.c), addCoeffs (m P.c Q.b) (m P.d Q.d)⟩

/-- The first matrix is, with its denominator, plus or minus the second. -/
def eqUpToSign (P Q : MatrixData) : Bool :=
  let eq := fun s : ℤ => fun p q : List ℤ =>
    RootData.eqElt (smulCoeffs Q.den p) (smulCoeffs (s * P.den) q)
  (eq 1 P.a Q.a && eq 1 P.b Q.b && eq 1 P.c Q.c && eq 1 P.d Q.d) ||
    (eq (-1) P.a Q.a && eq (-1) P.b Q.b && eq (-1) P.c Q.c && eq (-1) P.d Q.d)

/-- The determinant of two vectors of elements. -/
def eltDet (v w : List ℤ × List ℤ) : List ℤ :=
  RootData.subElt (D.root.mulElt v.1 w.2) (D.root.mulElt v.2 w.1)

/-- The numerator of a cross ratio. -/
def crossNum (a b c d : List ℤ × List ℤ) : List ℤ :=
  D.root.mulElt (D.eltDet a c) (D.eltDet b d)

/-- The denominator of a cross ratio. -/
def crossDen (a b c d : List ℤ × List ℤ) : List ℤ :=
  D.root.mulElt (D.eltDet b c) (D.eltDet a d)

/-- The numerator of the cross ratio along a flag. -/
def flagNum (F : IdealGluing.Flag (Fin n)) : List ℤ :=
  D.crossNum (D.vertex F.1 (F.2 0)) (D.vertex F.1 (F.2 1)) (D.vertex F.1 (F.2 2))
    (D.vertex F.1 (F.2 3))

/-- The denominator of the cross ratio along a flag. -/
def flagDen (F : IdealGluing.Flag (Fin n)) : List ℤ :=
  D.crossDen (D.vertex F.1 (F.2 0)) (D.vertex F.1 (F.2 1)) (D.vertex F.1 (F.2 2))
    (D.vertex F.1 (F.2 3))

/-- The ball that has the signs and the argument of the cross ratio along a flag. -/
def flagBall (F : IdealGluing.Flag (Fin n)) : Ball :=
  D.root.fracBall (D.flagNum F, D.flagDen F)

/-- The image of a vertex under a pairing, without the denominator. -/
def image (i : Fin n) (a b : Fin 4) : List ℤ × List ℤ :=
  let P := D.pairing i a
  let v := D.vertex i b
  (addCoeffs (D.root.mulElt P.a v.1) (D.root.mulElt P.b v.2),
    addCoeffs (D.root.mulElt P.c v.1) (D.root.mulElt P.d v.2))

/-- The test of the combinatorics. -/
def tableTest : Bool :=
  decide (∀ i a, D.neighbour (D.neighbour i a) (D.perm i a a) = i ∧
    D.perm (D.neighbour i a) (D.perm i a a) = (D.perm i a).symm ∧
    ¬(D.neighbour i a = i ∧ D.perm i a a = a))

/-- The test of determinant one. -/
def detTest : Bool :=
  decide (∀ i a, ((D.pairing i a).den ≠ 0) ∧
    RootData.eqElt (RootData.subElt (D.root.mulElt (D.pairing i a).a (D.pairing i a).d)
      (D.root.mulElt (D.pairing i a).b (D.pairing i a).c))
      [(D.pairing i a).den * (D.pairing i a).den] = true)

/-- The test that the pairings take vertices to vertices up to sign. -/
def vertexTest : Bool :=
  decide (∀ i a b, b = a ∨ ∃ s ∈ [(D.pairing i a).den, -(D.pairing i a).den],
    RootData.eqElt (D.image i a b).1
        (smulCoeffs s (D.vertex (D.neighbour i a) (D.perm i a b)).1) = true ∧
      RootData.eqElt (D.image i a b).2
        (smulCoeffs s (D.vertex (D.neighbour i a) (D.perm i a b)).2) = true)

/-- The test that no tetrahedron is flat: all cross ratios of the flags that are used are off
the real line. -/
def flatTest : Bool :=
  decide (∀ i, (D.flagBall (i, 1)).imPos = true ∨ (D.flagBall (i, 1)).imNeg = true)

/-- The test of the side of the image of an opposite vertex. -/
def oppositeTest : Bool :=
  decide (∀ i a,
    let j := D.neighbour i a
    let τ := Equiv.swap 2 (D.perm i a a)
    let x := D.root.fracBall
      (D.crossNum (D.vertex j (τ 0)) (D.vertex j (τ 1)) (D.image i a a) (D.vertex j (τ 3)),
        D.crossDen (D.vertex j (τ 0)) (D.vertex j (τ 1)) (D.image i a a) (D.vertex j (τ 3)))
    (D.flagBall (j, τ)).imPos = true ∧ x.imNeg = true ∨
      (D.flagBall (j, τ)).imNeg = true ∧ x.imPos = true)

/-- The product of the inverse pairings crossed in the first steps round an edge. -/
def cycleProduct (c : Fin n × Fin 4 × Fin 4 × ℕ) : ℕ → MatrixData
  | 0 => MatrixData.one
  | t + 1 => D.matMul (cycleProduct c t)
      (D.pairing (D.edgeFlag c t).1 ((D.edgeFlag c t).2 3)).adj

/-- The products of numerators and of denominators of the cross ratios round an edge. -/
def cycleCross (c : Fin n × Fin 4 × Fin 4 × ℕ) : ℕ → List ℤ × List ℤ
  | 0 => ([1], [1])
  | t + 1 => (D.root.mulElt (cycleCross c t).1 (D.flagNum (D.edgeFlag c t)),
      D.root.mulElt (cycleCross c t).2 (D.flagDen (D.edgeFlag c t)))

/-- The test of one edge, with the bounds on the angles in units of `π / 2 ^ 5`. -/
def edgeTest (c : Fin n × Fin 4 × Fin 4 × ℕ) : Bool :=
  let m := c.2.2.2
  let balls := fun t => D.flagBall (D.edgeFlag c t)
  decide (0 < m ∧ D.edgeFlag c m = D.edgeFlag c 0 ∧
    ∀ t < m, ∀ s < t, ¬IdealGluing.SameEdge (D.edgeFlag c s) (D.edgeFlag c t)) &&
  eqUpToSign (D.cycleProduct c m) MatrixData.one &&
  RootData.eqElt (D.cycleCross c m).1 (D.cycleCross c m).2 &&
  decide (((∀ t < m, (balls t).imPos = true) ∧
      ((List.range m).map fun t => (balls t).argBound 5).sum ≤ 128) ∨
    ((∀ t < m, (balls t).imNeg = true) ∧
      ((List.range m).map fun t => (balls t).star.argBound 5).sum ≤ 128))

/-- The test of all edges, and that every edge is one of them. -/
def cyclesTest : Bool :=
  D.cycles.all D.edgeTest &&
  decide (∀ i k l, k = l ∨ ∃ c ∈ D.cycles, ∃ t < c.2.2.2, (D.edgeFlag c t).1 = i ∧
    ((D.edgeFlag c t).2 0 = k ∧ (D.edgeFlag c t).2 1 = l ∨
      (D.edgeFlag c t).2 0 = l ∧ (D.edgeFlag c t).2 1 = k))

/-- The tetrahedra reached from the first in the given number of steps by trivial pairings. -/
def reached : ℕ → Fin n → Bool
  | 0, i => decide (i.val = 0)
  | s + 1, i => reached s i || decide (∃ a,
      eqUpToSign (D.pairing i a) MatrixData.one = true ∧ reached s (D.neighbour i a) = true)

/-- The test that the pairings pair back and trivial ones connect. -/
def pairingTest : Bool :=
  decide (∀ i a, eqUpToSign (D.pairing (D.neighbour i a) (D.perm i a a))
    (D.pairing i a).adj = true) &&
  decide (∀ i, D.reached n i = true)

/-- The flag at which the shape of a tetrahedron is taken. -/
def shapeFlag (i : Fin n) : IdealGluing.Flag (Fin n) :=
  if (D.flagBall (i, edgePerm (D.shapeEdge i).1 (D.shapeEdge i).2)).imPos then
    (i, edgePerm (D.shapeEdge i).1 (D.shapeEdge i).2)
  else (i, edgePerm (D.shapeEdge i).1 (D.shapeEdge i).2 * Equiv.swap 2 3)

/-- The test of the shapes: in the upper half-plane, and of a triangle that is acute or obtuse. -/
def shapeTest : Bool :=
  decide (∀ i,
    let F := D.shapeFlag i
    let diff := RootData.subElt (D.flagNum F) (D.flagDen F)
    (D.flagBall F).imPos = true ∧
      ((D.flagBall F).rePos = true ∧ (D.root.fracBall (diff, D.flagDen F)).reNeg = true ∧
          (D.root.fracBall (diff, D.flagNum F)).rePos = true ∨
        (D.root.fracBall (diff, D.flagNum F)).reNeg = true))

/-- The table is that of the data, with all corners ideal. -/
def matchesTable (T : GluedTetrahedra.Table) : Bool :=
  decide (T.length = n ∧ ∀ (i : Fin n) (a : Fin 4),
    GluedTetrahedra.target T i a = D.neighbour i a ∧ GluedTetrahedra.isIdeal T i a = true ∧
      ∀ b, GluedTetrahedra.across T i a b = D.perm i a b)

/-- The data pass all tests. -/
structure IsValid (D : GluingData n) : Prop where
  /-- The table. -/
  table : D.tableTest = true
  /-- The determinants. -/
  det : D.detTest = true
  /-- The vertices. -/
  vertex : D.vertexTest = true
  /-- No flat tetrahedron. -/
  flat : D.flatTest = true
  /-- The opposite vertices. -/
  opposite : D.oppositeTest = true
  /-- The edges. -/
  cycles : D.cyclesTest = true
  /-- The pairings back. -/
  pairing : D.pairingTest = true
  /-- The shapes. -/
  shape : D.shapeTest = true

/-- The vector of a pair of elements. -/
def vectorValue (u : ℂ) (v : List ℤ × List ℤ) : Fin 2 → ℂ :=
  ![coeffValue u v.1, coeffValue u v.2]

/-- The matrix of a pairing as a special linear matrix, the identity if it is none. -/
def specialMatrix (u : ℂ) (i : Fin n) (a : Fin 4) : SL(2, ℂ) :=
  if h : (((D.pairing i a).den : ℂ)⁻¹ • (D.pairing i a).value u).det = 1 then ⟨_, h⟩ else 1

/-- The gluing given by the data and the root. -/
def gluing (u : ℂ) : IdealGluing (Fin n) where
  vertex i k := vectorValue u (D.vertex i k)
  neighbour := D.neighbour
  perm := D.perm
  pairing := D.specialMatrix u

/-- The shape of a tetrahedron. -/
def shape (u : ℂ) (i : Fin n) : ℂ :=
  coeffValue u (D.flagNum (D.shapeFlag i)) / coeffValue u (D.flagDen (D.shapeFlag i))

variable {D} {u : ℂ}

/-- The space of a table of the data is the glued space of the gluing. -/
theorem nonempty_homeomorph_space {T : GluedTetrahedra.Table} (hT : D.matchesTable T = true)
    (u : ℂ) : Nonempty (GluedTetrahedra.Space T ≃ₜ Quot (D.gluing u).Glue) := by
  obtain ⟨hlen, h⟩ := of_decide_eq_true hT
  exact IdealGluing.nonempty_homeomorph_space (D.gluing u) hlen (fun i a => (h i a).1)
    (fun i a b => (h i a).2.2 b) fun i a => (h i a).2.1

/-- The values of the matrix product. -/
theorem value_matMul (h : D.root.IsRoot u) (P Q : MatrixData) :
    (D.matMul P Q).value u = P.value u * Q.value u := by
  simp [matMul, MatrixData.value, coeffValue_addCoeffs, h.coeffValue_mulElt]

/-- The values of the adjugate. -/
theorem value_adj (P : MatrixData) : P.adj.value u = (P.value u).adjugate := by
  simp [MatrixData.adj, MatrixData.value, Matrix.adjugate_fin_two_of, coeffValue_smulCoeffs]

/-- Matrices found equal up to sign are so. -/
theorem value_of_eqUpToSign {P Q : MatrixData} (h : eqUpToSign P Q = true) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ (Q.den : ℂ) • P.value u = (s * P.den) • Q.value u := by
  have key : ∀ s : ℤ, (RootData.eqElt (smulCoeffs Q.den P.a) (smulCoeffs (s * P.den) Q.a) &&
      RootData.eqElt (smulCoeffs Q.den P.b) (smulCoeffs (s * P.den) Q.b) &&
      RootData.eqElt (smulCoeffs Q.den P.c) (smulCoeffs (s * P.den) Q.c) &&
      RootData.eqElt (smulCoeffs Q.den P.d) (smulCoeffs (s * P.den) Q.d)) = true →
      (Q.den : ℂ) • P.value u = ((s : ℂ) * P.den) • Q.value u := by
    intro s hs
    simp only [Bool.and_eq_true] at hs
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := hs
    have f := fun {p q} h => RootData.coeffValue_eq_of_eqElt (u := u) (p := p) (q := q) h
    replace ha := f ha
    replace hb := f hb
    replace hc := f hc
    replace hd := f hd
    simp only [coeffValue_smulCoeffs, Int.cast_mul] at ha hb hc hd
    ext r c
    fin_cases r <;> fin_cases c <;> simp [MatrixData.value, ha, hb, hc, hd, mul_assoc]
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · exact ⟨1, Or.inl rfl, by simpa using key 1 h⟩
  · exact ⟨-1, Or.inr rfl, by simpa using key (-1) h⟩

/-- Data equal to the identity up to sign give plus or minus the identity matrix. -/
theorem smul_value_of_eqUpToSign_one {P : MatrixData} (hP : (P.den : ℂ) ≠ 0)
    (h : eqUpToSign P MatrixData.one = true) :
    (P.den : ℂ)⁻¹ • P.value u = 1 ∨ (P.den : ℂ)⁻¹ • P.value u = -1 := by
  obtain ⟨s, hs, e⟩ := value_of_eqUpToSign (u := u) h
  have hone : MatrixData.one.value u = 1 := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [MatrixData.one, MatrixData.value]
  rw [hone, show (MatrixData.one.den : ℂ) = 1 by simp [MatrixData.one], one_smul] at e
  rw [e, smul_smul, mul_left_comm, inv_mul_cancel₀ hP, mul_one]
  exact hs.imp (fun h => by simp [h]) fun h => by simp [h]

/-- The determinant of two vectors. -/
theorem vecDet_vectorValue (h : D.root.IsRoot u) (v w : List ℤ × List ℤ) :
    vecDet (vectorValue u v) (vectorValue u w) = coeffValue u (D.eltDet v w) := by
  simp [vecDet, vectorValue, eltDet, RootData.coeffValue_subElt, h.coeffValue_mulElt]

/-- The cross ratio of vectors of elements. -/
theorem crossRatio_vectorValue (h : D.root.IsRoot u) (a b c d : List ℤ × List ℤ) :
    crossRatio (vectorValue u a) (vectorValue u b) (vectorValue u c) (vectorValue u d) =
      coeffValue u (D.crossNum a b c d) / coeffValue u (D.crossDen a b c d) := by
  simp [crossRatio, vecDet_vectorValue h, crossNum, crossDen, h.coeffValue_mulElt]

/-- The cross ratio along a flag. -/
theorem crossRatio_flag (h : D.root.IsRoot u) (F : IdealGluing.Flag (Fin n)) :
    crossRatio ((D.gluing u).vertex F.1 (F.2 0)) ((D.gluing u).vertex F.1 (F.2 1))
        ((D.gluing u).vertex F.1 (F.2 2)) ((D.gluing u).vertex F.1 (F.2 3)) =
      coeffValue u (D.flagNum F) / coeffValue u (D.flagDen F) :=
  crossRatio_vectorValue h _ _ _ _

/-- The determinants along a flag whose cross ratio is off the real line. -/
theorem vecDet_flag_ne_zero (h : D.root.IsRoot u) {F : IdealGluing.Flag (Fin n)}
    (hb : (D.flagBall F).imPos = true ∨ (D.flagBall F).imNeg = true) :
    vecDet ((D.gluing u).vertex F.1 (F.2 1)) ((D.gluing u).vertex F.1 (F.2 2)) ≠ 0 ∧
      vecDet ((D.gluing u).vertex F.1 (F.2 0)) ((D.gluing u).vertex F.1 (F.2 3)) ≠ 0 ∧
      vecDet ((D.gluing u).vertex F.1 (F.2 1)) ((D.gluing u).vertex F.1 (F.2 3)) ≠ 0 ∧
      (crossRatio ((D.gluing u).vertex F.1 (F.2 0)) ((D.gluing u).vertex F.1 (F.2 1))
        ((D.gluing u).vertex F.1 (F.2 2)) ((D.gluing u).vertex F.1 (F.2 3))).im ≠ 0 := by
  have hd := h.den_ne_zero hb
  obtain ⟨hp, hn⟩ := h.im_fracValue (D.flagNum F, D.flagDen F)
  have him : (coeffValue u (D.flagNum F) / coeffValue u (D.flagDen F)).im ≠ 0 :=
    hb.elim (fun hb => (hp hb).ne') fun hb => (hn hb).ne
  have hnum : coeffValue u (D.flagNum F) ≠ 0 := fun h0 => him (by simp [h0])
  simp only [flagNum, flagDen, crossNum, crossDen, h.coeffValue_mulElt, mul_ne_zero_iff,
    ← vecDet_vectorValue h] at hd hnum
  exact ⟨hd.1, hd.2, hnum.2, by rwa [crossRatio_flag h]⟩

namespace IsValid

variable (hV : D.IsValid) (hu : D.root.IsRoot u)

include hV hu

/-- The matrix of a pairing. -/
theorem coe_pairing (i : Fin n) (a : Fin 4) :
    ((D.pairing i a).den : ℂ) ≠ 0 ∧
      ((D.gluing u).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) =
        ((D.pairing i a).den : ℂ)⁻¹ • (D.pairing i a).value u := by
  obtain ⟨hne, he⟩ := of_decide_eq_true hV.det i a
  have hne' : ((D.pairing i a).den : ℂ) ≠ 0 := Int.cast_ne_zero.2 hne
  have he' := RootData.coeffValue_eq_of_eqElt (u := u) he
  simp [RootData.coeffValue_subElt, hu.coeffValue_mulElt] at he'
  have hdet : (((D.pairing i a).den : ℂ)⁻¹ • (D.pairing i a).value u).det = 1 := by
    simp [MatrixData.value, det_fin_two]
    field_simp
    linear_combination he'
  exact ⟨hne', by simp [gluing, specialMatrix, hdet]⟩

/-- The image of a vertex. -/
theorem vectorValue_image (i : Fin n) (a b : Fin 4) :
    ((D.gluing u).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (D.gluing u).vertex i b =
      ((D.pairing i a).den : ℂ)⁻¹ • vectorValue u (D.image i a b) := by
  rw [(hV.coe_pairing hu i a).2, smul_mulVec]
  congr 1
  funext r
  fin_cases r <;> simp [MatrixData.value, gluing, vectorValue, image, coeffValue_addCoeffs,
    hu.coeffValue_mulElt, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The null forms of the vertices of each tetrahedron are independent. -/
theorem independent (i : Fin n) : IsIndependent ((D.gluing u).vertex i) := by
  obtain ⟨h12, h03, h13, him⟩ := vecDet_flag_ne_zero hu (of_decide_eq_true hV.flat i)
  simp only [Equiv.Perm.one_apply] at h12 h03 h13 him
  refine isIndependent_of_crossRatio (fun h01 => ?_) h12 h13 h03 him
  simp only [crossRatio, vecDet] at him h01 h12 h03
  refine him ?_
  rw [show ((D.gluing u).vertex i 0 0 * (D.gluing u).vertex i 2 1 -
      (D.gluing u).vertex i 0 1 * (D.gluing u).vertex i 2 0) *
      ((D.gluing u).vertex i 1 0 * (D.gluing u).vertex i 3 1 -
      (D.gluing u).vertex i 1 1 * (D.gluing u).vertex i 3 0) =
      ((D.gluing u).vertex i 1 0 * (D.gluing u).vertex i 2 1 -
        (D.gluing u).vertex i 1 1 * (D.gluing u).vertex i 2 0) *
      ((D.gluing u).vertex i 0 0 * (D.gluing u).vertex i 3 1 -
        (D.gluing u).vertex i 0 1 * (D.gluing u).vertex i 3 0) by
    linear_combination ((D.gluing u).vertex i 2 0 * (D.gluing u).vertex i 3 1 -
      (D.gluing u).vertex i 2 1 * (D.gluing u).vertex i 3 0) * h01,
    div_self (mul_ne_zero h12 h03), Complex.one_im]

/-- The pairings take null forms to null forms. -/
theorem nullForm_pairing (i : Fin n) (a b : Fin 4) (hb : b ≠ a) :
    nullForm (((D.gluing u).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        (D.gluing u).vertex i b) =
      nullForm ((D.gluing u).vertex (D.neighbour i a) (D.perm i a b)) := by
  obtain ⟨s, hs, h1, h2⟩ := (of_decide_eq_true hV.vertex i a b).resolve_left hb
  have hne := (hV.coe_pairing hu i a).1
  have h1' := RootData.coeffValue_eq_of_eqElt (u := u) h1
  have h2' := RootData.coeffValue_eq_of_eqElt (u := u) h2
  rw [coeffValue_smulCoeffs] at h1' h2'
  obtain ⟨t, ht, hte⟩ : ∃ t : ℂ, t * conj t = 1 ∧ ((D.pairing i a).den : ℂ)⁻¹ * (s : ℂ) = t := by
    refine ⟨_, ?_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [hne]
  rw [hV.vectorValue_image hu]
  ext c d
  have e : ∀ r, (((D.pairing i a).den : ℂ)⁻¹ • vectorValue u (D.image i a b)) r =
      t * (D.gluing u).vertex (D.neighbour i a) (D.perm i a b) r := fun r => by
    fin_cases r <;> simp [gluing, vectorValue, h1', h2', ← hte, mul_assoc]
  simp only [nullForm_apply, e, map_mul]
  linear_combination ((D.gluing u).vertex (D.neighbour i a) (D.perm i a b) c *
    conj ((D.gluing u).vertex (D.neighbour i a) (D.perm i a b) d)) * ht

/-- The opposite vertex goes to the other side. -/
theorem opposite_neg (i : Fin n) (a : Fin 4) :
    coord ((D.gluing u).vertex (D.neighbour i a))
      (nullForm (((D.gluing u).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        (D.gluing u).vertex i a)) (D.perm i a a) < 0 := by
  have ht := of_decide_eq_true hV.opposite i a
  simp only at ht
  set j := D.neighbour i a
  set τ := Equiv.swap (2 : Fin 4) (D.perm i a a) with hτ
  have hτ2 : τ 2 = D.perm i a a := Equiv.swap_apply_left _ _
  have hd := hu.den_ne_zero (x := (D.flagNum (j, τ), D.flagDen (j, τ))) (ht.imp And.left And.left)
  obtain ⟨hp, hn⟩ := hu.im_fracValue (D.flagNum (j, τ), D.flagDen (j, τ))
  set x : List ℤ × List ℤ :=
    (D.crossNum (D.vertex j (τ 0)) (D.vertex j (τ 1)) (D.image i a a) (D.vertex j (τ 3)),
      D.crossDen (D.vertex j (τ 0)) (D.vertex j (τ 1)) (D.image i a a) (D.vertex j (τ 3))) with hx
  have hd' := hu.den_ne_zero (x := x) (ht.elim (fun h => Or.inr h.2) fun h => Or.inl h.2)
  obtain ⟨hp', hn'⟩ := hu.im_fracValue x
  have hne := inv_ne_zero (hV.coe_pairing hu i a).1
  have hsmul : ∀ (t : ℂ) (v w : Fin 2 → ℂ), vecDet v (t • w) = t * vecDet v w := fun t v w => by
    simp [vecDet]
    ring
  have hdet : vecDet (vectorValue u (D.vertex j (τ 1))) (vectorValue u (D.image i a a)) ≠ 0 := by
    simp only [hx, crossDen, hu.coeffValue_mulElt, mul_ne_zero_iff] at hd'
    rw [vecDet_vectorValue hu]
    exact hd'.1
  rw [← hτ2, hV.vectorValue_image hu]
  refine coord_neg_of_crossRatio (hV.independent hu j) τ ?_ ?_
  · rw [hsmul]
    exact mul_ne_zero hne hdet
  · have e : crossRatio ((D.gluing u).vertex j (τ 0)) ((D.gluing u).vertex j (τ 1))
        (((D.pairing i a).den : ℂ)⁻¹ • vectorValue u (D.image i a a))
        ((D.gluing u).vertex j (τ 3)) =
        coeffValue u (D.crossNum (D.vertex j (τ 0)) (D.vertex j (τ 1)) (D.image i a a)
            (D.vertex j (τ 3))) /
          coeffValue u (D.crossDen (D.vertex j (τ 0)) (D.vertex j (τ 1)) (D.image i a a)
            (D.vertex j (τ 3))) := by
      rw [← crossRatio_vectorValue hu]
      simp only [crossRatio, hsmul]
      rw [mul_assoc, mul_assoc, mul_div_mul_left _ _ hne]
      rfl
    rw [e, crossRatio_flag hu (j, τ)]
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_neg_of_pos_of_neg (hp h1) (hn' h2)
    · exact mul_neg_of_neg_of_pos (hn h1) (hp' h2)

/-- The faces match. -/
theorem isMatched : (D.gluing u).IsMatched where
  independent := hV.independent hu
  nullForm_pairing := hV.nullForm_pairing hu
  opposite := hV.opposite_neg hu
  neighbour_neighbour i a := (of_decide_eq_true hV.table i a).1
  perm_neighbour i a := (of_decide_eq_true hV.table i a).2.1
  ne_self i a := (of_decide_eq_true hV.table i a).2.2

/-- Data equal up to sign give one isometry. -/
theorem pairingIsometry_eq_one {i : Fin n} {a : Fin 4}
    (h : eqUpToSign (D.pairing i a) MatrixData.one = true) :
    (D.gluing u).pairingIsometry i a = 1 := by
  obtain ⟨hne, he⟩ := hV.coe_pairing hu i a
  rcases smul_value_of_eqUpToSign_one (u := u) hne h with e | e
  · rw [IdealGluing.pairingIsometry, show (D.gluing u).pairing i a = 1 from
      Subtype.ext (he.trans e), map_one]
  · rw [IdealGluing.pairingIsometry, show (D.gluing u).pairing i a = -1 from
      Subtype.ext (by simp [Matrix.SpecialLinearGroup.coe_neg, he, e]),
      toIsometryEquiv_neg, map_one]

/-- The pairings pair back. -/
theorem pairing_back (i : Fin n) (a : Fin 4) :
    (D.gluing u).pairingIsometry (D.neighbour i a) (D.perm i a a) =
      ((D.gluing u).pairingIsometry i a)⁻¹ := by
  have hb := (Bool.and_eq_true _ _ ▸ hV.pairing).1
  obtain ⟨s, hs, e⟩ := value_of_eqUpToSign (u := u) (of_decide_eq_true hb i a)
  obtain ⟨hne, he⟩ := hV.coe_pairing hu i a
  obtain ⟨hne', he'⟩ := hV.coe_pairing hu (D.neighbour i a) (D.perm i a a)
  rw [show (D.pairing i a).adj.den = (D.pairing i a).den from rfl, value_adj] at e
  have hinv : (((D.gluing u).pairing i a)⁻¹ : SL(2, ℂ)).1 =
      ((D.pairing i a).den : ℂ)⁻¹ • ((D.pairing i a).value u).adjugate := by
    rw [Matrix.SpecialLinearGroup.coe_inv, he, Matrix.adjugate_smul]
    simp
  have key : ((D.gluing u).pairing (D.neighbour i a) (D.perm i a a)).1 =
      s • (((D.gluing u).pairing i a)⁻¹ : SL(2, ℂ)).1 := by
    rw [hinv, he', smul_smul]
    calc ((D.pairing (D.neighbour i a) (D.perm i a a)).den : ℂ)⁻¹ •
          (D.pairing (D.neighbour i a) (D.perm i a a)).value u =
        (((D.pairing (D.neighbour i a) (D.perm i a a)).den : ℂ)⁻¹ *
          ((D.pairing i a).den : ℂ)⁻¹) • (((D.pairing i a).den : ℂ) •
            (D.pairing (D.neighbour i a) (D.perm i a a)).value u) := by
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
      _ = _ := by
          rw [e, smul_smul]
          congr 1
          field_simp
  rw [IdealGluing.pairingIsometry, IdealGluing.pairingIsometry, ← map_inv]
  rcases hs with rfl | rfl
  · exact congrArg _ (Subtype.ext (by simpa using key))
  · rw [← toIsometryEquiv_neg]
    exact congrArg _ (Subtype.ext (by simp [Matrix.SpecialLinearGroup.coe_neg, key]))

/-- The product of the crossed elements round an edge is the value of the product of the data. -/
theorem value_cycleProduct (c : Fin n × Fin 4 × Fin 4 × ℕ) (m : ℕ) :
    ((D.cycleProduct c m).den : ℂ) ≠ 0 ∧
      ((D.gluing u).cycleElt (D.gluing u).pairing (D.edgeFlag c 0) m).1 =
        ((D.cycleProduct c m).den : ℂ)⁻¹ • (D.cycleProduct c m).value u := by
  induction m with
  | zero =>
    refine ⟨by simp [cycleProduct, MatrixData.one], ?_⟩
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [cycleProduct, MatrixData.one, MatrixData.value, IdealGluing.cycleElt]
  | succ m ih =>
    set F := D.edgeFlag c m
    obtain ⟨hne, he⟩ := hV.coe_pairing hu F.1 (F.2 3)
    refine ⟨?_, ?_⟩
    · simp [cycleProduct, matMul, MatrixData.adj, ih.1, hne, F]
    · have hF : (D.gluing u).next^[m] (D.edgeFlag c 0) = F := rfl
      rw [IdealGluing.cycleElt, hF, Matrix.SpecialLinearGroup.coe_mul, ih.2,
        Matrix.SpecialLinearGroup.coe_inv, he, Matrix.adjugate_smul, cycleProduct,
        value_matMul hu, value_adj]
      simp [matMul, MatrixData.adj, F, mul_comm, smul_smul]

omit hV in
/-- The cross ratios round an edge multiply to the quotient of the products of the data. -/
theorem value_cycleCross (c : Fin n × Fin 4 × Fin 4 × ℕ) (m : ℕ) :
    coeffValue u (D.cycleCross c m).1 / coeffValue u (D.cycleCross c m).2 =
      ∏ t ∈ Finset.range m,
        coeffValue u (D.flagNum (D.edgeFlag c t)) / coeffValue u (D.flagDen (D.edgeFlag c t)) := by
  induction m with
  | zero => simp [cycleCross]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]
    simp [cycleCross, hu.coeffValue_mulElt, mul_div_mul_comm]

omit hV hu in
/-- Upper-half-plane numbers with product one whose arguments have sum below `4π` have arguments
of sum `2π`. -/
theorem sum_arg_eq_two_pi {ι : Type*} {s : Finset ι} {z : ι → ℂ} (hs : s.Nonempty)
    (hz : ∀ t ∈ s, 0 < (z t).im) (hprod : ∏ t ∈ s, z t = 1)
    (hlt : ∑ t ∈ s, (z t).arg < 4 * π) : ∑ t ∈ s, (z t).arg = 2 * π := by
  have h0 : ∀ t ∈ s, 0 < (z t).arg := fun t ht => lt_of_le_of_ne
    (Complex.arg_nonneg_iff.2 (hz t ht).le)
    fun h => (hz t ht).ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  have hpolar : Complex.exp (((∑ t ∈ s, (z t).arg : ℝ) : ℂ) * Complex.I) *
      ((∏ t ∈ s, ‖z t‖ : ℝ) : ℂ) = 1 := by
    rw [← hprod, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, Complex.ofReal_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  have hnorm : ∏ t ∈ s, ‖z t‖ = 1 := by
    rw [← norm_prod, hprod, norm_one]
  rw [hnorm, Complex.ofReal_one, mul_one, Complex.exp_eq_one_iff] at hpolar
  obtain ⟨k, hk⟩ := hpolar
  have hk' : ∑ t ∈ s, (z t).arg = k * (2 * π) := by
    have := congrArg Complex.im hk
    simpa using this
  have hpos : 0 < ∑ t ∈ s, (z t).arg := Finset.sum_pos h0 hs
  have hπ := Real.pi_pos
  have h1 : (0 : ℝ) < k := by nlinarith
  have h2 : (k : ℝ) < 2 := by nlinarith
  have : k = 1 := by
    have : 0 < k := by exact_mod_cast h1
    have : k < 2 := by exact_mod_cast h2
    omega
  simp [hk', this]

/-- Each tested edge closes up after one full turn. -/
theorem isEdgeCycle {c : Fin n × Fin 4 × Fin 4 × ℕ} (hc : c ∈ D.cycles) :
    (D.gluing u).IsEdgeCycle (D.gluing u).pairingIsometry (D.edgeFlag c 0) c.2.2.2 := by
  have ht := List.all_eq_true.1 (Bool.and_eq_true _ _ ▸ hV.cycles).1 c hc
  simp only [edgeTest, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hflags, hprod⟩, hcross⟩, hangle⟩ := ht
  obtain ⟨hm, hclose, hdist⟩ := of_decide_eq_true hflags
  set m := c.2.2.2
  refine ⟨hclose, ?_, fun s t hst htm => hdist t htm s hst, ?_⟩
  · have e : (D.gluing u).cycleElt (D.gluing u).pairing (D.edgeFlag c 0) m = 1 ∨
        (D.gluing u).cycleElt (D.gluing u).pairing (D.edgeFlag c 0) m = -1 := by
      obtain ⟨hne, he⟩ := hV.value_cycleProduct hu c m
      refine (smul_value_of_eqUpToSign_one (u := u) hne hprod).imp
        (fun h => Subtype.ext (he.trans h)) fun h => Subtype.ext ?_
      simp [Matrix.SpecialLinearGroup.coe_neg, he, h]
    show (D.gluing u).cycleElt (fun i a => toIsometryEquiv ((D.gluing u).pairing i a)) _ _ = 1
    rw [← IdealGluing.map_cycleElt]
    rcases e with e | e <;> simp [e, toIsometryEquiv_neg]
  · set z : ℕ → ℂ := fun t =>
      coeffValue u (D.flagNum (D.edgeFlag c t)) / coeffValue u (D.flagDen (D.edgeFlag c t)) with hz
    have hoff : ∀ t < m, (D.flagBall (D.edgeFlag c t)).imPos = true ∨
        (D.flagBall (D.edgeFlag c t)).imNeg = true := fun t htm =>
      (of_decide_eq_true hangle).elim (fun h => Or.inl (h.1 t htm)) fun h => Or.inr (h.1 t htm)
    have hang : ∀ t < m, (D.gluing u).angle ((D.gluing u).next^[t] (D.edgeFlag c 0)) =
        |(z t).arg| := fun t htm => by
      obtain ⟨h12, -, h13, -⟩ := vecDet_flag_ne_zero hu (hoff t htm)
      show (D.gluing u).angle (D.edgeFlag c t) = _
      rw [(D.gluing u).angle_eq_abs_arg_crossRatio _ h12 h13, crossRatio_flag hu]
    have hne : ∀ t < m, coeffValue u (D.flagDen (D.edgeFlag c t)) ≠ 0 := fun t htm =>
      hu.den_ne_zero (hoff t htm)
    have hone : ∏ t ∈ Finset.range m, z t = 1 := by
      rw [← value_cycleCross hu, RootData.coeffValue_eq_of_eqElt hcross, div_self]
      have hprodne : ∀ k ≤ m, coeffValue u (D.cycleCross c k).2 ≠ 0 := by
        intro k
        induction k with
        | zero => simp [cycleCross]
        | succ k ih =>
          intro hk
          simp [cycleCross, hu.coeffValue_mulElt, ih (by omega), hne k (by omega)]
      exact hprodne m le_rfl
    rw [Finset.sum_congr rfl fun t htm => hang t (Finset.mem_range.1 htm)]
    have main : ∀ (y : ℕ → ℂ) (B : ℕ → Ball), (∀ t < m, 0 < (y t).im) →
        (∀ t < m, ∃ r : ℝ, 0 < r ∧ ∃ w, (B t).Contains D.root.scale w ∧ 0 < w.im ∧
          y t = (r : ℂ) * w) →
        ∏ t ∈ Finset.range m, y t = 1 →
        ((List.range m).map fun t => (B t).argBound 5).sum ≤ 128 →
        ∑ t ∈ Finset.range m, (y t).arg = 2 * π := by
      intro y B him hy hp hsum
      refine sum_arg_eq_two_pi ⟨0, Finset.mem_range.2 hm⟩
        (fun t h => him t (Finset.mem_range.1 h)) hp ?_
      have hlt : ∑ t ∈ Finset.range m, (y t).arg <
          ∑ t ∈ Finset.range m, ((B t).argBound 5 : ℝ) * π / 2 ^ 5 := by
        refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hm⟩ fun t h => ?_
        obtain ⟨r, hr, w, hw, hwi, he⟩ := hy t (Finset.mem_range.1 h)
        rw [he, Complex.arg_real_mul _ hr]
        exact Ball.arg_lt_argBound 5 _ _ w D.root.scale_pos hw hwi
      refine hlt.trans_le ?_
      rw [← Finset.sum_div, ← Finset.sum_mul, div_le_iff₀ (by norm_num), ← Nat.cast_sum]
      have hle : (∑ t ∈ Finset.range m, (B t).argBound 5 : ℕ) ≤ 128 := hsum
      have hle' : ((∑ t ∈ Finset.range m, (B t).argBound 5 : ℕ) : ℝ) ≤ 128 := by
        exact_mod_cast hle
      nlinarith [Real.pi_pos]
    rcases of_decide_eq_true hangle with ⟨hp, hs⟩ | ⟨hn, hs⟩
    · have him : ∀ t < m, 0 < (z t).im := fun t htm =>
        (hu.im_fracValue _).1 (hp t htm)
      rw [Finset.sum_congr rfl fun t htm => abs_of_nonneg
        (Complex.arg_nonneg_iff.2 (him t (Finset.mem_range.1 htm)).le)]
      refine main z _ him (fun t htm => ?_) hone hs
      obtain ⟨r, hr, he⟩ := exists_div_eq (z := coeffValue u (D.flagNum (D.edgeFlag c t)))
        (hne t htm)
      exact ⟨r, hr, _, hu.contains_fracBall _,
        (hu.contains_fracBall _).im_pos (hp t htm), he⟩
    · have him : ∀ t < m, (z t).im < 0 := fun t htm =>
        (hu.im_fracValue _).2 (hn t htm)
      have habs : ∀ t ∈ Finset.range m, |(z t).arg| = (conj (z t)).arg := fun t htm => by
        have h := him t (Finset.mem_range.1 htm)
        rw [abs_of_neg (Complex.arg_neg_iff.2 h), Complex.arg_conj, if_neg]
        exact fun e => h.ne (Complex.arg_eq_pi_iff.1 e).2
      rw [Finset.sum_congr rfl habs]
      refine main (fun t => conj (z t)) _ (fun t htm => by simpa using him t htm)
        (fun t htm => ?_) (by rw [← map_prod, hone, map_one]) hs
      obtain ⟨r, hr, he⟩ := exists_div_eq (z := coeffValue u (D.flagNum (D.edgeFlag c t)))
        (hne t htm)
      have hw := (hu.contains_fracBall
        (D.flagNum (D.edgeFlag c t), D.flagDen (D.edgeFlag c t))).star
      refine ⟨r, hr, _, hw, ?_, ?_⟩
      · rw [Complex.conj_im, neg_pos]
        exact (hu.contains_fracBall _).im_neg (hn t htm)
      · simp only [hz, he, map_mul, Complex.conj_ofReal]

/-- The conditions on the edges. -/
theorem isGauge : (D.gluing u).IsGauge (D.gluing u).pairingIsometry where
  smul_eq _ _ _ := rfl
  pairing_back := hV.pairing_back hu
  exists_cycle i k l hkl := by
    obtain ⟨c, hc, t, ht, h⟩ :=
      (of_decide_eq_true (Bool.and_eq_true _ _ ▸ hV.cycles).2 i k l).resolve_left hkl
    exact ⟨D.edgeFlag c 0, c.2.2.2, t, hV.isEdgeCycle hu hc, ht, h⟩
  connected i j := by
    set rel : Fin n → Fin n → Prop := fun i j =>
      ∃ a, D.neighbour i a = j ∧ (D.gluing u).pairingIsometry i a = 1
    have key : ∀ s i, D.reached s i = true → ∃ o : Fin n, o.val = 0 ∧ Relation.EqvGen rel i o := by
      intro s
      induction s with
      | zero => exact fun i h => ⟨i, of_decide_eq_true h, .refl _⟩
      | succ s ih =>
        intro i h
        rcases Bool.or_eq_true _ _ ▸ h with h | h
        · exact ih i h
        · obtain ⟨a, ha, hr⟩ := of_decide_eq_true h
          obtain ⟨o, ho, hrel⟩ := ih _ hr
          exact ⟨o, ho, .trans _ _ _ (.rel _ _ ⟨a, rfl, hV.pairingIsometry_eq_one hu ha⟩) hrel⟩
    have hr := of_decide_eq_true (Bool.and_eq_true _ _ ▸ hV.pairing).2
    obtain ⟨o, ho, h1⟩ := key n i (hr i)
    obtain ⟨o', ho', h2⟩ := key n j (hr j)
    obtain rfl : o = o' := Fin.ext (ho.trans ho'.symm)
    exact .trans _ _ _ h1 (.symm _ _ h2)

/-- The shapes lie in the upper half-plane. -/
theorem im_shape_pos (i : Fin n) : 0 < (D.shape u i).im :=
  have h := (of_decide_eq_true hV.shape i).1
  (hu.im_fracValue _).1 h

omit hV in
/-- The shape is the cross ratio of the tetrahedron at the chosen flag. -/
theorem crossRatio_shape (i : Fin n) :
    crossRatio ((D.gluing u).vertex i ((D.shapeFlag i).2 0))
        ((D.gluing u).vertex i ((D.shapeFlag i).2 1)) ((D.gluing u).vertex i ((D.shapeFlag i).2 2))
        ((D.gluing u).vertex i ((D.shapeFlag i).2 3)) = D.shape u i := by
  have hfst : (D.shapeFlag i).1 = i := by
    rw [shapeFlag]
    split_ifs <;> rfl
  have := crossRatio_flag hu (D.shapeFlag i)
  rwa [hfst] at this

/-- The measure of each tetrahedron is the Bloch–Wigner value of its shape. -/
theorem hyperbolicMeasure_cell (i : Fin n) :
    0 ≤ blochWigner (D.shape u i) ∧
      hyperbolicMeasure (cell ((D.gluing u).vertex i)) =
        ENNReal.ofReal (blochWigner (D.shape u i)) := by
  obtain ⟨hup, hcases⟩ := of_decide_eq_true hV.shape i
  have him := hV.im_shape_pos hu i
  have hden := hu.den_ne_zero (Or.inl hup)
  set F := D.shapeFlag i with hF
  set N := coeffValue u (D.flagNum F) with hN
  set M := coeffValue u (D.flagDen F) with hM
  have hz : D.shape u i = N / M := rfl
  have hNne : N ≠ 0 := fun h0 => by simp [hz, h0] at him
  rw [← cell_comp_perm ((D.gluing u).vertex i) F.2]
  have hfst : F.1 = i := by
    rw [hF, shapeFlag]
    split_ifs <;> rfl
  obtain ⟨h12, h03, h13, -⟩ := vecDet_flag_ne_zero hu (F := F) (Or.inl hup)
  rw [hfst] at h12 h03 h13
  have hind := hV.independent hu i
  have hv : IsIndependent ((D.gluing u).vertex i ∘ F.2) :=
    hind.comp F.2 F.2.injective
  refine hyperbolicMeasure_cell_eq_blochWigner hv (crossRatio_shape hu i) him ?_
  have hsub : ∀ q, coeffValue u (RootData.subElt (D.flagNum F) q) = N - coeffValue u q := fun q =>
    RootData.coeffValue_subElt _ q
  have hc1 := hu.contains_fracBall (RootData.subElt (D.flagNum F) (D.flagDen F), D.flagNum F)
  rw [hsub, ← hM, ← hN] at hc1
  have e1 : (D.shape u i).re < Complex.normSq (D.shape u i) ↔ 0 < ((N - M) * conj N).re := by
    obtain ⟨r, hr, he⟩ := exists_div_eq (z := N - M) hNne
    have : ((N - M) / N).re = 1 - (D.shape u i).re / Complex.normSq (D.shape u i) := by
      rw [sub_div, div_self hNne, Complex.sub_re, Complex.one_re, ← inv_div, ← hz,
        Complex.inv_re]
    rw [he, Complex.re_ofReal_mul] at this
    rw [← mul_pos_iff_of_pos_left hr, this, sub_pos,
      div_lt_one (Complex.normSq_pos.2 fun h0 => by simp [h0] at him)]
  have e2 : Complex.normSq (D.shape u i) < (D.shape u i).re ↔ ((N - M) * conj N).re < 0 := by
    obtain ⟨r, hr, he⟩ := exists_div_eq (z := N - M) hNne
    have : ((N - M) / N).re = 1 - (D.shape u i).re / Complex.normSq (D.shape u i) := by
      rw [sub_div, div_self hNne, Complex.sub_re, Complex.one_re, ← inv_div, ← hz,
        Complex.inv_re]
    rw [he, Complex.re_ofReal_mul] at this
    rw [show ((N - M) * conj N).re < 0 ↔ r * ((N - M) * conj N).re < 0 from
        ⟨mul_neg_of_pos_of_neg hr, fun h => neg_of_mul_neg_right h hr.le⟩, this, sub_neg,
      one_lt_div (Complex.normSq_pos.2 fun h0 => by simp [h0] at him)]
  rcases hcases with ⟨h0, h1, h2⟩ | h2
  · refine Or.inl ⟨?_, ?_, e1.2 (hc1.re_pos h2)⟩
    · obtain ⟨r, hr, he⟩ := exists_div_eq (z := N) hden
      rw [hz, he, Complex.re_ofReal_mul]
      exact mul_pos hr ((hu.contains_fracBall _).re_pos h0)
    · obtain ⟨r, hr, he⟩ := exists_div_eq (z := N - M) hden
      rw [sub_div, div_self hden, ← hz] at he
      have hneg := (hu.contains_fracBall _).re_neg h1
      rw [hsub, ← hM] at hneg
      have := congrArg Complex.re he
      simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul] at this
      nlinarith [mul_neg_of_pos_of_neg hr hneg]
  · exact Or.inr (e2.2 (hc1.re_neg h2))

/-- The glued space has the sum of the Bloch–Wigner values of the shapes as hyperbolic
volume. -/
theorem hasHyperbolicVolume [Nonempty (Fin n)] :
    HasHyperbolicVolume (Quot (D.gluing u).Glue) (∑ i, blochWigner (D.shape u i)) :=
  IdealGluing.hasHyperbolicVolume (hV.isMatched hu) (hV.isGauge hu)
    (fun i => (hV.hyperbolicMeasure_cell hu i).1) fun i => (hV.hyperbolicMeasure_cell hu i).2

end IsValid

end GluingData

end VolumeConjecture.Expansion
