import Canon.Computability.Counting.SharpP
import Canon.Computability.Counting.ExactEvaluation
import Canon.Topology.Knot.Polynomial.Jones
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.CategoryTheory.Quotient
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Canon.Topology.Knot.Khovanov.Adequate.Diagram
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Planar-diagram codes and the Jones evaluation problems

A planar-diagram code lists the crossings of an oriented link diagram by the labels of the four
edges at each crossing, with the sign of the crossing, and counts the closed components without
crossings.  This file defines the codes, their validity, the plane diagrams that realise a code,
the encoding of codes by binary words, the Jones polynomial of a code as a state sum, and the
function problems `JONES_r` and `JONES_r^alt` of evaluating it at a root of unity.

## Main definitions

* `Khovanov.PDCode`, `Khovanov.PDCode.IsValid`, `Khovanov.PDCode.Realizes`,
  `Khovanov.PDCode.encoding`: codes, valid codes, realisation by a plane diagram, words.
* `Khovanov.PDCode.IsAlternating`: the alternation test on codes.
* `Khovanov.PDCode.numCircles`, `Khovanov.PDCode.jonesPolynomial`: the circles of a state and
  the state sum for the Jones polynomial.
* `Khovanov.PDCode.jonesEvaluation`: the problem of evaluating the Jones polynomial at
  `t = e ^ (2 π i / r)`, on a set of codes and with a given output length.
-/

open Polynomial LaurentPolynomial

noncomputable section

namespace Khovanov

/-- A planar-diagram code `c = (X, f)`: the list `X` of crossing records and the number `f` of
free circles, the closed components of the diagram that pass through no crossing.  A record
`((a, b, c, d), ε)` is made of the labels `a, b, c, d` of the four edges at a crossing, read
counterclockwise from the edge along which the under-strand comes in, and of the sign `ε` of the
crossing.  The number `n` of crossings is the length of the list.

See more: standard textbooks
Convention: labels are natural numbers and signs are of type `SignType`; that the labels are `1, …, 2n` and the signs are `±1` belongs to validity, `Khovanov.PDCode.IsValid`. -/
structure PDCode where
  /-- The crossing records: the four labels and the sign of each crossing. -/
  crossings : List ((ℕ × ℕ × ℕ × ℕ) × SignType)
  /-- The number of free circles. -/
  freeCircles : ℕ

namespace PDCode

variable (c : PDCode)

/-- The number of connected components of the graph whose vertices are the entries of `vs` and
the ends of the edges in `es`.  The entries of `vs` start as blocks of their own; each edge in
turn puts its two ends and the blocks that contain them into one block.

Convention: the connected components of condition (iv) of validity, and the faces there, are counted as the classes of the equivalence relation that the pairs in `es` generate on the entries of `vs` and the ends of the pairs; an entry listed several times counts once. -/
def numComponents {α : Type*} [DecidableEq α] (vs : List α) (es : List (α × α)) : ℕ :=
  (es.foldl (fun B e => (e.1 :: e.2 :: (B.filter fun b => e.1 ∈ b ∨ e.2 ∈ b).flatten) ::
    B.filter fun b => ¬(e.1 ∈ b ∨ e.2 ∈ b)) (vs.dedup.map ([·]))).length

/-- The label at the slot `(r, m)`: the entry number `m` (`0, 1, 2, 3` for `a, b, c, d`) of the
record number `r`, counted from `0`.

Convention: at a slot `(r, m)` of a code that has no record number `r` the label is `0`, a value outside the source's domain: the source has labels at the slots of the records only. -/
def label (s : ℕ × Fin 4) : ℕ := let x := (c.crossings.getD s.1 ((0, 0, 0, 0), 0)).1
  ![x.1, x.2.1, x.2.2.1, x.2.2.2] s.2

/-- The slots of a code: the `4 n` places `(r, m)` for labels, four for each record `r`. -/
def slots : List (ℕ × Fin 4) :=
  (List.range c.crossings.length).flatMap fun r => [(r, 0), (r, 1), (r, 2), (r, 3)]

/-- The other end of the edge at the slot `s`: the first slot other than `s` that carries the
label of `s`, and `s` itself if there is none. -/
def other (s : ℕ × Fin 4) : ℕ × Fin 4 :=
  ((c.slots.filter fun s' => s' ≠ s ∧ c.label s' = c.label s).head?).getD s

/-- Whether a strand comes in along the edge at the slot `s`: the under-strand comes in along
`a` and goes out along `c`; the over-strand comes in along `d` and goes out along `b` at a
crossing of sign `+1`, and comes in along `b` and goes out along `d` otherwise. -/
def incoming (s : ℕ × Fin 4) : Bool :=
  s.2 = 0 ∨ s.2 = if (c.crossings.getD s.1 ((0, 0, 0, 0), 0)).2 = 1 then 3 else 1

/-- A code with `n` crossings is valid when its signs are `±1` and:
(i) each of the labels `1, …, 2n` stands at exactly two slots, so that these are all the labels at
the `4n` slots;
(ii), (iii) the directions agree with the signs, every edge coming in at one of its two ends and
going out at the other (`Khovanov.PDCode.incoming`);
(iv) the surface obtained by gluing the crossings along equal labels, with the cyclic orders of
the records, consists of spheres: its faces number `n + 2 k`, where `k` is the number of its
connected components.  A face is a class of corners, the corner before the slot `(r, m)` at its
crossing being joined to the corner after the other end of the edge at `(r, m)`; as there are `n`
crossings and `2n` edges, this is Euler's formula `V - E + F = 2` for every component.

See more: standard textbooks -/
def IsValid : Prop :=
  (∀ x ∈ c.crossings, x.2 ≠ 0) ∧
  (∀ a ∈ Finset.Icc 1 (2 * c.crossings.length),
    (c.slots.filter fun s => c.label s = a).length = 2) ∧
  (∀ s ∈ c.slots, c.incoming (c.other s) ≠ c.incoming s) ∧
  numComponents c.slots (c.slots.map fun s => ((s.1, s.2 - 1), c.other s)) =
    c.crossings.length + 2 * numComponents (List.range c.crossings.length)
      (c.slots.map fun s => (s.1, (c.other s).1))

/-- Validity of a code can be decided. -/
instance decidableIsValid : Decidable c.IsValid := by unfold IsValid; infer_instance

/-- The alternation test on codes: every edge joins an end of an over-strand (`b`, `d`) to an end
of an under-strand (`a`, `c`).  A code without crossings passes the test.

See more: ohtsuki-problems-invariants p.11
Convention: the test is read on every code, valid or not: a slot whose label stands at no other slot, which a valid code does not have, is compared with itself, so that a code with such a slot fails the test. -/
def IsAlternating : Prop := ∀ s ∈ c.slots, (s.2 : ℕ) % 2 ≠ ((c.other s).2 : ℕ) % 2

/-- The alternation test on codes can be decided. -/
instance decidableIsAlternating : Decidable c.IsAlternating := by
  unfold IsAlternating; infer_instance

/-- The plane diagram `D` realises the code `c`: `D` has exactly `f` components through no
crossing, and there are a bijection `f` from the records to the crossings of `D` and an injective
labelling `ℓ` of the edges of `D` such that the record number `r` carries the sign of the crossing
`f r` and the labels of the four edges at `f r`, in this order: the edge along which the
under-strand comes in; the edge along which the over-strand goes out if the sign is `+1`, and
comes in otherwise; the edge along which the under-strand goes out; the other edge of the
over-strand.  This is the counterclockwise order from the edge along which the under-strand comes
in.

See more: standard textbooks
Convention: as for the code itself, that the labels are `1, …, 2n` belongs to validity (`Khovanov.PDCode.IsValid`): the labelling is an injective map from the edges to the natural numbers whose values at the crossings are the labels of the records, for a valid code exactly the numbers `1, …, 2n`. -/
def Realizes (D : PlaneDiagram) : Prop :=
  {i : Fin D.n | ∀ t, (D.toFun i t).1 ∉ D.crossings}.ncard = c.freeCircles ∧
    ∃ (ℓ : D.Edge → ℕ) (f : Fin c.crossings.length ≃ D.crossings), Function.Injective ℓ ∧
      ∀ r, ∃ i p j q, D.IsCrossing (f r) i p j q ∧ (c.crossings.get r).2 = D.crossingSign i p j q ∧
        ∃ a b a' b', D.LegOn j q (-1) a ∧ D.LegOn j q 1 b ∧ D.LegOn i p (-1) a' ∧
          D.LegOn i p 1 b' ∧ (c.crossings.get r).1 =
            if D.crossingSign i p j q = 1 then (ℓ a, ℓ b', ℓ b, ℓ a') else (ℓ a, ℓ a', ℓ b, ℓ b')

/-- The number that stands for a sign in the word of a code: `1` for `+1`, `2` for `-1`, and `0`
for the sign `0`. -/
def signCode : SignType → ℕ
  | .zero => 0
  | .pos => 1
  | .neg => 2

/-- The numbers of the records of a code: the four labels and the sign of each record in turn. -/
def recordNumbers : List ℕ :=
  c.crossings.flatMap fun x => [x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, signCode x.2]

/-- Reading records from a list of numbers, five numbers for each record. -/
def readCrossings : List ℕ → Option (List ((ℕ × ℕ × ℕ × ℕ) × SignType))
  | [] => some []
  | a :: b :: d :: e :: s :: l => if s ≤ 2 then (readCrossings l).map
      (((a, b, d, e), if s = 1 then 1 else if s = 2 then -1 else 0) :: ·) else none
  | _ => none

/-- Reading the numbers of the records of a code gives its records back. -/
theorem readCrossings_recordNumbers : readCrossings c.recordNumbers = some c.crossings := by
  obtain ⟨l, f⟩ := c
  show readCrossings (l.flatMap fun x => [x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, signCode x.2]) =
    some l
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨⟨a, b, d, e⟩, s⟩ := x
    rw [List.flatMap_cons]
    cases s
    · show readCrossings (a :: b :: d :: e :: 0 :: _) = _
      simp [readCrossings, ih]
    · show readCrossings (a :: b :: d :: e :: 2 :: _) = _
      simp [readCrossings, ih]
    · show readCrossings (a :: b :: d :: e :: 1 :: _) = _
      simp [readCrossings, ih]

/-- The word of a code over the letters `0`, `1`: the number `n` of crossings as `n` letters `1`;
the letter `0`; the records, each as its four labels and then its sign, these numbers written in
binary by `Computability.natListEncoding` (each binary digit after a letter `0`, each number
closed by `1 0`); the letter `0`; the number `f` of free circles as `f` letters `1`. -/
def word : List (Fin 2) :=
  List.replicate c.crossings.length 1 ++
    0 :: (Computability.natListEncoding.encode c.recordNumbers ++
      0 :: List.replicate c.freeCircles 1)

/-- Reading a word: the letters `1` at its end give `f`, the letters `1` at its beginning give
`n`, and the letters between the two letters `0` that close these are read as records. -/
def readWord (w : List (Fin 2)) : Option PDCode :=
  let f := (w.reverse.takeWhile (· = 1)).length
  match w.reverse.drop f with
  | 0 :: u =>
    match u.reverse.drop (u.reverse.takeWhile (· = 1)).length with
    | 0 :: v => ((Computability.natListEncoding.decode v).bind readCrossings).map (⟨·, f⟩)
    | _ => none
  | _ => none

/-- The letters `1` at the beginning of the word `1 … 1 0 …` with `k` letters `1` before its
first letter `0` are these `k` letters. -/
theorem takeWhile_replicate_append (k : ℕ) (l : List (Fin 2)) :
    (List.replicate k 1 ++ 0 :: l).takeWhile (· = 1) = List.replicate k 1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-- Reading the word of a code gives the code back. -/
theorem readWord_word : readWord c.word = some c := by
  obtain ⟨l, f⟩ := c
  have hrev : (word ⟨l, f⟩).reverse = List.replicate f 1 ++ 0 ::
      ((Computability.natListEncoding.encode (recordNumbers ⟨l, f⟩)).reverse ++
        0 :: List.replicate l.length 1) := by
    simp [word]
  have hu : ((Computability.natListEncoding.encode (recordNumbers ⟨l, f⟩)).reverse ++
      0 :: List.replicate l.length 1).reverse = List.replicate l.length 1 ++
        0 :: Computability.natListEncoding.encode (recordNumbers ⟨l, f⟩) := by
    simp
  have hlen : (List.replicate f (1 : Fin 2)).length = f := List.length_replicate
  have hlen' : (List.replicate l.length (1 : Fin 2)).length = l.length := List.length_replicate
  simp only [readWord, hrev, takeWhile_replicate_append, hlen]
  rw [show List.drop f (List.replicate f (1 : Fin 2) ++ 0 ::
      ((Computability.natListEncoding.encode (recordNumbers ⟨l, f⟩)).reverse ++
        0 :: List.replicate l.length 1)) = 0 ::
      ((Computability.natListEncoding.encode (recordNumbers ⟨l, f⟩)).reverse ++
        0 :: List.replicate l.length 1) from List.drop_left' hlen]
  simp only [hu, takeWhile_replicate_append, hlen']
  rw [show List.drop l.length (List.replicate l.length (1 : Fin 2) ++
      0 :: Computability.natListEncoding.encode (recordNumbers ⟨l, f⟩)) =
      0 :: Computability.natListEncoding.encode (recordNumbers ⟨l, f⟩) from
      List.drop_left' hlen']
  simp only [Computability.Encoding.decode_encode, Option.bind_some, readCrossings_recordNumbers,
    Option.map_some]

/-- The string encoding of codes by words over the letters `0` and `1`: a code is written as the
number `n` of its crossings, then its records in turn, each by its four labels in binary followed
by its sign (`1` for `+1`, `2` for `-1`), then the number `f` of its free circles, with the
separators of `Khovanov.PDCode.word`.  A word is decoded by reading it (`Khovanov.PDCode.readWord`)
and is the word of the code that it gives, so exactly the words of codes are decoded.

See more: standard textbooks
Convention: the labels are written in binary and the numbers `n` and `f` in unary, so the word of a code has at least `n + f` letters, the size of a diagram (crossings plus components): values of the Jones polynomial have words of length polynomial in this size, not in the number of binary digits of `f`. -/
def encoding : Computability.Encoding PDCode (Fin 2) where
  encode := word
  decode w := (readWord w).filter fun c => c.word = w
  decode_encode c := by simp [readWord_word]

/-- The number of circles of the state `L` of a code, the set of the numbers of the records whose
crossing is `1`-resolved: the components of the graph on the labels in which each record joins
`a` to `b` and `c` to `d` if it is `0`-resolved, and `a` to `d` and `b` to `c` if it is
`1`-resolved, together with the free circles.

Convention: the Jones polynomial of a code is Kauffman's state sum, and this is its number of circles of a state: the crossings in `L` get the B-smoothing, which joins `a` to `d` and `b` to `c`, the others the A-smoothing, which joins `a` to `b` and `c` to `d`; the free circles are counted. -/
def numCircles (L : Finset ℕ) : ℕ :=
  numComponents (c.slots.map c.label) ((List.range c.crossings.length).flatMap fun r =>
    if r ∈ L then [(c.label (r, 0), c.label (r, 3)), (c.label (r, 1), c.label (r, 2))]
    else [(c.label (r, 0), c.label (r, 1)), (c.label (r, 2), c.label (r, 3))]) + c.freeCircles

/-- The Jones polynomial of a code, as a Laurent polynomial in `t ^ (1 / 2)` (the variable `T 1`):
the state sum `(-1) ^ n * ∑ L, t ^ ((n₊ - 2 n₋ + |L|) / 2) * (-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (c(L) - 1)`
over the states `L` of the code, where `n₊` and `n₋` count the crossings of sign `+1` and `-1`
and `c(L)` is the number of circles of the state (`Khovanov.PDCode.numCircles`). -/
def jonesPolynomial : ℤ[T;T⁻¹] :=
  (-1) ^ c.crossings.length * ∑ L ∈ (Finset.range c.crossings.length).powerset,
    T (((c.crossings.filter (·.2 = 1)).length : ℤ) - 2 * (c.crossings.filter (·.2 = -1)).length +
      L.card) * (-T 1 - T (-1)) ^ (c.numCircles L - 1)

/-- The square root `ζ` of `t = e ^ (2 π i / r)` at which the Jones polynomial is evaluated, in the
ring `ℤ[X] / Φ_{2r}` of integers of the `2r`-th cyclotomic field: the class `ζ_{2r}` of `X` when
`r` is even and its negative when `r` is odd.  Under `ζ_{2r} ↦ e ^ (π i / r)` this is
`e ^ (π i / r)` for even `r` and `-e ^ (π i / r)` for odd `r`, and its square is `t`. -/
def jonesRoot (r : ℕ+) : (AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ))ˣ :=
  let ζ : (AdjoinRoot (cyclotomic (2 * (r : ℕ)) ℤ))ˣ :=
  Units.mkOfMulEqOne (AdjoinRoot.root _) (AdjoinRoot.root _ ^ (2 * (r : ℕ) - 1)) <| by
    rw [← pow_succ', Nat.sub_add_cancel (by have := r.pos; omega), ← AdjoinRoot.mk_X, ← map_pow,
      ← sub_eq_zero, ← map_one (AdjoinRoot.mk _), ← map_sub, AdjoinRoot.mk_eq_zero]
    exact cyclotomic.dvd_X_pow_sub_one _ _
  if Odd (r : ℕ) then -ζ else ζ

/-- The coordinates `a₀, …, a_{d-1}` of the value `V_c(ζ)` of the Jones polynomial of a code at
`t ^ (1 / 2) = ζ` (`Khovanov.PDCode.jonesRoot`) in the basis `1, ζ_{2r}, …, ζ_{2r} ^ (d - 1)` of
`ℤ[ζ_{2r}]`, where `d = φ(2r)`. -/
def jonesCoords (r : ℕ+) : Fin (cyclotomic (2 * (r : ℕ)) ℤ).natDegree →₀ ℤ :=
  (AdjoinRoot.powerBasis' (cyclotomic.monic _ ℤ)).basis.repr
    (eval₂ (Int.castRingHom _) (jonesRoot r) c.jonesPolynomial)

/-- The list `a₀, …, a_{d-1}` of the coordinates of `V_c(ζ)` (`Khovanov.PDCode.jonesCoords`). -/
def jonesCoordList (r : ℕ+) : List ℤ := List.ofFn fun i => c.jonesCoords r i

/-- The instances of the Jones evaluation problems on a set `S` of codes: the valid codes in `S`
that describe a diagram with a nonempty set of components, that is, with a crossing or a free
circle. -/
def jonesInstances (S : Set PDCode) : Set PDCode :=
  {c | c.IsValid ∧ (c.crossings ≠ [] ∨ 0 < c.freeCircles) ∧ c ∈ S}

/-- Whether a code is an instance can be decided, if membership in `S` can. -/
instance decidableMemJonesInstances (S : Set PDCode) [DecidablePred (· ∈ S)] (c : PDCode) :
    Decidable (c ∈ jonesInstances S) := by unfold jonesInstances; infer_instance

/-- The problem of evaluating the Jones polynomial at `t = e ^ (2 π i / r)` on the codes in `S`,
with the output length `q`; `JONES_r` is the case `S = Set.univ` and `JONES_r^alt` the case of the
alternating codes, `S = {c | c.IsAlternating}`.

For a code `c`, the word `enc(c)` lists the coordinates `a₀, …, a_{d-1}` of `V_c(ζ)` in the basis
`1, ζ_{2r}, …, ζ_{2r} ^ (d - 1)` of `ℤ[ζ_{2r}]`, `d = φ(2r)` (`Khovanov.PDCode.jonesCoords`), each
as its sign (`0`, or `1` for a negative number) and then its absolute value, in binary, every
number closed by a separator (`Computability.intListCode`).  The output length is a polynomial
`q` that bounds the length of `enc(c)`: if a word of length `n` is the word of an instance `c`,
then `enc(c)` has at most `q(n)` letters (`Computability.Fits`).

The inputs are the words over the letters `0` and `1`, and the output for an input of length `n`
has `q(n)` letters.  If the input is the word (`Khovanov.PDCode.encoding`) of an instance `c`, a
valid code in `S` with a nonempty set of components (`Khovanov.PDCode.jonesInstances`), the
output is `enc(c)` followed by letters `1`.  For every other input the output consists of
letters `1`.

See more: ohtsuki-problems-invariants p.11
See more: ohtsuki-problems-invariants p.11
Convention: `S` is the class of codes admitted as inputs, so that the one definition gives both problems of the page: `JONES_r` is the case `S = Set.univ`, `JONES_r^alt` the case `S = {c | c.IsAlternating}`; the padding symbol and the junk output are the letter `1`. -/
def jonesEvaluation (r : ℕ+) (S : Set PDCode) (q : Polynomial ℕ)
    (_hq : Computability.Fits encoding (jonesInstances S) (fun c => c.jonesCoordList r) q) :
    Computability.ComputingProblem :=
  Computability.exactEvaluation encoding (jonesInstances S) (fun c => c.jonesCoordList r) q

end PDCode

end Khovanov
