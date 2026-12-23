import Canon.WFoam.ChordSKTG
import Canon.WFoam.Expansion
import Canon.KashiwaraVergne.TanExp
import Canon.KashiwaraVergne.Tder
import Canon.ChordDiagram.Horizontal
import Canon.Kontsevich.Framed
import Canon.ChordDiagram.Completion
import Canon.ChordDiagram.ExpTheta
import Canon.Lemmas.ChordDiagram.Completion

/-!
# Compatible expansions of knotted trivalent graphs and of w-tangled foams

The relationship between the signed knotted trivalent graphs and the orientable w-tangled
foams of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, Section 4.8:
the map `a : sKTG → wTFᵒ` that reads a diagram of a knotted graph as a diagram of a w-foam,
the map `α : 𝒜ᵘ → 𝒜ˢʷ` that sends a chord to the sum of its two orientations, and the
compatibility `Zʷ ∘ a = α ∘ Zᵘ` of a homomorphic expansion of the foams with one of the
graphs, together with the two conditions on `Zᵘ` of Theorem 4.27: its value on the right
associator consists of horizontal chords, and its value on the noose is `e^{-c/4} ν^{1/2}`.

## Main definitions

* `WFoamB.IsFoamOf.toFoam`, `WFoamB.IsFoamOf`: the map `a` on diagrams, and its graph.
* `WFoamB.IsCompatible.alphaLin K`: the map `α` on formal combinations of chord diagrams.
* `WFoamB.IsCompatible K Zu Zw`: the square `Zʷ ∘ a = α ∘ Zᵘ` commutes.
* `WFoamB.IsHorizontalSeries K a Φ`: the element `a` of `𝒜ᵘ` on the skeleton of the right
  associator consists of horizontal chords, with the series `Φ`.
* `WFoamB.IsNooseValue K Zu`: the value of `Zᵘ` on the noose is `e^{-c/4} ν^{1/2}`.
* `WFoamB.IsTwistSolution u`, `WFoamB.IsAssociatorSolution Φ u`: the twist equation and the
  associator equation for the tangential automorphism `F = exp u`.
-/

namespace WFoamB

open Diagram

/-! ### Knotted graphs as w-foams -/

namespace IsFoamOf

/-- The type of the w-foam vertex that the vertex `v` of a diagram of a knotted graph becomes:
`true`, the vertex at which two edges merge, for a positive vertex whose two legs that are
not distinguished both point towards it or both point away from it, and for a negative vertex
with one of them pointing each way; `false`, the vertex at which an edge splits, otherwise. -/
def foamType {σ : Type} (d : Diagram σ) (v : ℕ) : Bool :=
  d.vertices.getD v true ==
    ((d.strandFrom (End.leg v 1)).isSome == (d.strandFrom (End.leg v 2)).isSome)

/-- The map `a` on diagrams: a diagram of a signed knotted trivalent graph read as a diagram
of an orientable w-tangled foam, and a chord diagram on a skeleton of knotted graphs read on
the skeleton of foams. The crossings, with their signs, and the edges, with their directions
and their marks, stay; every vertex becomes the foam vertex of the type `foamType`, whose stem
is the distinguished edge. A positive vertex whose other two edges point towards it becomes
the vertex at which these two edges merge, a negative vertex whose other two edges point
away from it the vertex at which the distinguished edge splits; in both cases, with all edges
pointing up, the left one of the two edges is the outer edge, so the legs `1` and `2`
exchange their numbers at the vertices of type `true`. -/
def toFoam {σ : Type} (d : Diagram σ) : Diagram σ :=
  (d.mapEnds fun ε =>
    match ε with
    | End.leg v l => End.leg v (if foamType d v then -l else l)
    | ε => ε).setVertices ((List.range d.vertices.length).map (foamType d))

end IsFoamOf

/-! ### Chords on the right associator and on the noose -/

namespace IsHorizontalSeries

/-- The marks on the strand `k` of three strands for the word `w` in the letters `t¹²`, `t¹³`,
`t²³` (numbered `0`, `1`, `2`) of horizontal chords: the chord number `p`, for the letter at
the place `p`, joins the two strands of its letter, with the mark `Mark.over p` on the first
and `Mark.under p` on the second of them; the marks of a strand follow the order of the
letters. -/
def strandWord (k : Fin 3) (w : List (Fin 3)) : List Mark :=
  w.zipIdx.filterMap fun a =>
    if (![0, 0, 1] : Fin 3 → Fin 3) a.1 = k then some (Mark.over a.2)
    else if (![1, 2, 2] : Fin 3 → Fin 3) a.1 = k then some (Mark.under a.2) else none

/-- The chord diagram on the skeleton of the right associator with the horizontal chords of
the word `w` in the letters `t¹²`, `t¹³`, `t²³` on its three middle strands: the chord of the
first letter is the lowest. -/
def wordDiagram (w : List (Fin 3)) : Diagram Unit :=
  Diagram.mk 2 [false, false, true, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
      (End.leg 0 1, strandWord 2 w, End.leg 2 2), (End.leg 1 2, strandWord 0 w, End.leg 3 1),
      (End.leg 1 1, strandWord 1 w, End.leg 2 1), (End.leg 2 0, [], End.leg 3 2),
      (End.leg 3 0, [], End.tangle 1)] [] (List.replicate w.length ())

end IsHorizontalSeries

namespace IsNooseValue

/-- The marks of a Gauss code of a chord diagram on a circle, a word in which every chord is
named twice: the chords are numbered in the order of their second feet, and a chord has the
mark `Mark.over` at its first foot and `Mark.under` at its second. -/
def codeMarks (w : List ℕ) : List Mark :=
  w.zipIdx.map fun a =>
    if w.idxOf a.1 = a.2 then Mark.over (w.dedup.idxOf a.1) else Mark.under (w.dedup.idxOf a.1)

/-- The chord diagram on the skeleton of the noose that carries the chord diagram with Gauss
code `w` on its loop, read along the loop from the point where it leaves the vertex. -/
def codeDiagram (w : List ℕ) : Diagram Unit :=
  Diagram.mk 1 [false] 0
    [(End.leg 0 0, [], End.tangle 0), (End.leg 0 1, codeMarks w, End.leg 0 2)] []
    (List.replicate w.dedup.length ())

/-- The series `exp (z Θ)` of the diagram `Θ` with one chord, `ChordDiagram.expTheta K z`, as
a formal sum of chord diagrams on a circle: its term of degree `d` is `z ^ d / d! • Θ ^ d`. -/
noncomputable def expChord (K : Type*) [Field K] [CharZero K] (z : K) :
    ChordDiagram.Space.Completed K 1 :=
  (ChordDiagram.Space.Completed.equivGradedCompletion (R := K)).symm (ChordDiagram.expTheta K z)

/-- The series `n` of chord diagrams on a circle is `e^{-c/4} ν^{1/2}`, for a series `ν` of
chord diagrams on a circle and the diagram `c` with one chord: `n` begins with the diagram
without chords, and `n² e^{c/2} = ν`. -/
def IsRoot (K : Type*) [Field K] [CharZero K] (ν n : ChordDiagram.Space.Completed K 1) : Prop :=
  (n 0 : ChordDiagram.Space K 1) = 1 ∧ n * n * expChord K (1 / 2) = ν

/-- The series `ν` of chord diagrams over `K` is the **Kontsevich invariant of the unknot**: the
final framed Kontsevich integral of the hump, a Morse unknot, with framing zero, whose coefficients
are rational, read with coefficients in `K`. In every degree one rational combination of chord
diagrams gives both the term of this integral over `ℂ` and the term of `ν` over `K`. -/
def IsUnknotInvariant (K : Type*) [Field K] [CharZero K]
    (ν : ChordDiagram.Space.Completed K 1) : Prop :=
  ∀ m, ∃ c : ChordDiagram.OnCircles 1 →₀ ℚ, (∀ D ∈ c.support, D.order = m) ∧
    (Kontsevich.finalFramedIntegral Kontsevich.hump 0 m : ChordDiagram.Space ℂ 1) =
        c.sum (fun D q => (q : ℂ) • ChordDiagram.Space.of ℂ D) ∧
    (ν m : ChordDiagram.Space K 1) = c.sum (fun D q => (q : K) • ChordDiagram.Space.of K D)

end IsNooseValue

open SKTG IsFoamOf

/-- The map `α` on formal combinations of chord diagrams: a chord diagram on a skeleton of
knotted graphs is sent to the sum, over all ways to direct each of its chords, of the arrow
diagram with these arrows on the skeleton read as a skeleton of w-foams. -/
noncomputable def IsCompatible.alphaLin (K : Type*) [Field K] :
    (ChordRel.Diag →₀ K) →ₗ[K] (Diagram Unit →₀ K) :=
  Finsupp.linearCombination K fun d =>
    ∑ T ∈ (Finset.range d.1.chords.length).powerset,
      Finsupp.single ((toFoam d.1).mapMarks (flipMark T)) 1

/-- The orientable w-tangled foam `y` is the **image of the signed knotted trivalent graph `x`
under the map `a : sKTG → wTFᵒ`**, which reads a diagram of a knotted graph as a diagram of a
w-foam: some diagram of `x`, read as a foam diagram, is a diagram of `y`. The crossings and
the edges stay; a positive vertex whose two edges that are not distinguished point towards
it (its edges all pointing up, the distinguished edge on top) becomes the foam vertex at
which two edges merge, and a negative vertex whose two other edges point away from it (its
edges all pointing up, the distinguished edge at the bottom) becomes the foam vertex at
which an edge splits; for the other directions of the edges the vertex is the one that the
orientation switches make of these.

See more: bar-natan-dancso-w-knotted-ii p.52
Convention: a is given by its graph: y = a(x) when x, y have diagrams d, a(d); this is the graph of a map, each class having exactly one image (proved), whose kind is the skeleton of x read as foams; with edges up, the left of two merging/splitting edges is the foam's outer edge, as for the right twist V⁻¹RV²¹. -/
def IsFoamOf (x : Σ β : sKTGSig.Kind, sKTG.Obj β) (y : Σ β : oSkeletonSig.Kind, wTFo.Obj β) :
    Prop :=
  ∃ d : Diagram Bool, x.2.1 = Quot.mk _ d ∧ y.2.1 = Quot.mk _ (toFoam d)

/-- The homomorphic expansion `Zʷ` of the orientable w-tangled foams is **compatible** with
the homomorphic expansion `Zᵘ` of the signed knotted trivalent graphs: `Zʷ ∘ a = α ∘ Zᵘ`.
Here `a : sKTG → wTFᵒ` reads a knotted graph as a w-foam, and `α : 𝒜ᵘ → 𝒜ˢʷ` sends each
chord to the sum of its two possible orientations as an arrow, on the skeleton read as a
skeleton of w-foams. The condition: for every knotted graph `x` with image `y = a(x)`, the
value of `Zʷ` on `y` is, in every degree, the image under `α` of the value of `Zᵘ` on `x`.

See more: bar-natan-dancso-w-knotted-ii p.52
Convention: Zᵘ and Zʷ are any families of maps, in the source homomorphic expansions; α is given on combinations of chord diagrams; as it sends relations of chord diagrams to those of arrow diagrams, it is enough to ask that some combination representing the term of Zᵘ goes to one representing the term of Zʷ. -/
def IsCompatible (K : Type*) [Field K]
    (Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m)
    (Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m) : Prop :=
  ∀ (x : Σ β : sKTGSig.Kind, sKTG.Obj β) (y : Σ β : oSkeletonSig.Kind, wTFo.Obj β),
    IsFoamOf x y → ∀ m, ∃ c : ChordRel.Diag →₀ K,
      ChordSpace.mk K c = (Zu x.1 x.2 m).1 ∧
        ArrowSpace.mk K true (IsCompatible.alphaLin K c) = (Zw y.1 y.2 m).1

/-- The element `a` of the completed space `𝒜ᵘ` on the skeleton of the right associator, whose
three middle strands make it an element of `𝒜ᵘ(↑₃)`, has **all its chords horizontal on three
strands**, with the series `Φ`: `Φ` is a formal series in three noncommuting letters `t¹²`,
`t¹³`, `t²³`, the chords between two of the three strands, and in every degree `m` the term of
`a` is the combination of the chord diagrams of the words of length `m`, drawn on these strands
with the first letter lowest, with the coefficients that the words have in `Φ`. In the source
`a` is the value of `Zᵘ` on the right associator, the associator of `Zᵘ`; a value with other
chords on this skeleton need not be horizontal.

See more: bar-natan-dancso-w-knotted-ii p.50
See more: bar-natan-dancso-w-knotted-ii p.52
Convention: a is any element of the completed space, one term in each degree; the series is in the letters t¹², t¹³, t²³ (numbered 0, 1, 2) and is not unique, as the chords satisfy relations; in a product the left factor lies below, as in the source's Figure 21. -/
def IsHorizontalSeries (K : Type*) [Field K]
    (a : ∀ m, ChordSpace K sKTG.rightAssociator.1 m) (Φ : KV.Ass K (Fin 3)) : Prop :=
  ∀ m, (a m).1 =
    ∑ w : Fin m → Fin 3, KV.Ass.coeff (List.ofFn w) Φ •
      ChordSpace.of K (IsHorizontalSeries.wordDiagram (List.ofFn w))

/-- The value of `Zᵘ` on the noose is `n = e^{-c/4} ν^{1/2}`, an element of the completed
algebra of chord diagrams on one strand placed on the loop of the noose, where `c` is the
single chord and `ν` is the Kontsevich invariant of the unknot. The algebra of chord diagrams
on one strand is the commutative algebra of chord diagrams on a circle modulo the four-term
relations, and `ν` is the final framed Kontsevich integral of a Morse unknot with framing zero,
a series with rational coefficients, read over `K`. The condition says: there is a series `n`
that begins with the diagram without chords and has `n² e^{c/2} = ν`, that is
`n = e^{-c/4} ν^{1/2}`, and the term of every degree `m` of `n`, written as a combination of
chord diagrams with `m` chords, cut open and drawn on the loop of the noose, is the term of
the value of `Zᵘ` on the noose.

See more: bar-natan-dancso-w-knotted-ii p.52
See more: bar-natan-dancso-w-knotted-ii p.48
See more: bar-natan-dancso-w-knotted-ii p.51
Convention: Z is any family of maps, in the source a homomorphic expansion; ν is the final framed Kontsevich integral of the hump with framing zero, carried from ℂ to K by its rational coefficients; its square root is named by its square and constant term 1; a chord diagram on a circle is cut open at any point. -/
def IsNooseValue (K : Type*) [Field K] [CharZero K]
    (Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m) : Prop :=
  ∃ ν n : ChordDiagram.Space.Completed K 1,
    IsNooseValue.IsUnknotInvariant K ν ∧
      IsNooseValue.IsRoot K ν n ∧
      ∀ m, ∃ c : {w : Fin 1 → List ℕ // ChordDiagram.IsCode w} →₀ K,
        (∀ w ∈ c.support, (ChordDiagram.OnCircles.mk w.1 w.2).order = m) ∧
        (n m : ChordDiagram.Space K 1) = c.sum (fun w a =>
          a • ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w.1 w.2)) ∧
        (Z sKTG.noose.1 sKTG.noose.2 m).1 = c.sum (fun w a =>
          a • ChordSpace.of K (IsNooseValue.codeDiagram (w.1 0)))

/-! ### The twist equation and the associator equation -/

section Equations

variable {K : Type*} [Field K]

/-- The tangential automorphism `F = exp u` in `TAut_2` satisfies the **twist equation**
`e^{(a₁₂ + a₂₁)/2} = (F²¹)⁻¹ e^{a₁₂} F`. Here `a₁₂` is the tangential derivation of the tuple
`(0, x₁)` and `a₂₁` that of the tuple `(x₂, 0)`, the images of the single arrows from the
strand `1` to the strand `2` and back, so that `a₁₂ + a₂₁ = t^{1,2}`; `F²¹ = exp (u²¹)` is `F`
with the two strands exchanged, and its inverse is `exp (-u²¹)`. Products are composites of
operators on series, the right factor acting first.

See more: bar-natan-dancso-w-knotted-ii p.54
See more: bar-natan-dancso-w-knotted-ii p.53
Convention: F in TAut_2 is exp u for the tangential derivation u, over a field of characteristic zero, where 1/2 and exp have their meaning; equations in TAut_n are equations of operators on noncommutative series, as for the Kashiwara–Vergne equations; strands 1, 2 are the indices 0, 1. -/
def IsTwistSolution [CharZero K] (u : KV.tder K 2) : Prop :=
  KV.tanExp ((1 / 2 : K) • KV.infBraid K 2 0 1) =
    KV.tanExp (-KV.ins ![some 1, some 0] (u : Fin 2 → KV.Ass K (Fin 2))) *
      KV.tanExp ![0, KV.Ass.gen 0] * KV.tanExp (u : Fin 2 → KV.Ass K (Fin 2))

namespace IsAssociatorSolution

/-- The images under `π ∘ α` of the chords `t¹²`, `t¹³`, `t²³` on three strands: a chord goes to
the sum of the two arrows between its strands, the tangential derivation of the infinitesimal
braid. -/
noncomputable def piAlpha (K : Type*) [Field K] : Fin 3 → Module.End K (KV.Ass K (Fin 3)) :=
  ![KV.tupleDer (KV.infBraid K 3 0 1), KV.tupleDer (KV.infBraid K 3 0 2),
    KV.tupleDer (KV.infBraid K 3 1 2)]

/-- The class of the term of degree `d` of a series in `t¹²`, `t¹³`, `t²³` in the algebra of
horizontal chord diagrams on three strands. -/
noncomputable def chordClass (d : ℕ) (Φ : KV.Ass K (Fin 3)) :
    ChordDiagram.HorizontalAlgebra K 3 :=
  FreeAlgebra.lift K
    ![ChordDiagram.HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide),
      ChordDiagram.HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide),
      ChordDiagram.HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)]
    (GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 3)) d Φ)

end IsAssociatorSolution

attribute [local instance] LieRing.ofAssociativeRing in
/-- The tangential automorphism `F = exp u` in `TAut_2` satisfies the **associator equation**
`e^{πα(φ)} = (F^{3(12)})⁻¹ (F²¹)⁻¹ F³² F^{(23)1}` in `SAut_3 = exp (sder_3) ⊆ TAut_3`, for the
group-like series `Φ = e^φ` of horizontal chords on three strands. So `φ` is a Lie series in the
chords `t¹²`, `t¹³`, `t²³` whose exponential is `Φ` modulo the relations of horizontal chords,
and `D = πα(φ)` is a special derivation: a tangential derivation that kills `x₁ + x₂ + x₃`,
the value of `φ` at the derivations of the infinitesimal braids, a chord going to the sum of
the two arrows between its strands. On the right `F²¹ = exp (u²¹)` acts on the strands `1` and
`2`, `F³²` on the strands `2` and `3`, in `F^{3(12)}` the second strand of `F` is doubled to the
strands `1`, `2` and its first strand is the strand `3`, in `F^{(23)1}` the first strand of `F`
is doubled to the strands `2`, `3` and its second strand is the strand `1`; the inverse of
`exp v` is `exp (-v)`. Products are composites of operators on series, the right factor acting
first. This is the order in which the bracket `D D' - D' D` of tangential derivations
exponentiates, and in it the right side fixes `x₁ + x₂ + x₃` whenever
`F (x + y) = log (e^x e^y)`. Definition 3.25 of the source multiplies automorphisms in the other
order, the left factor acting first. In that order the right side moves `x₁ + x₂ + x₃` for every
such `F`, so the equation would have no solution among those of the Kashiwara–Vergne equations.

See more: bar-natan-dancso-w-knotted-ii p.54
See more: bar-natan-dancso-w-knotted-ii p.52
Convention: products are composites, the right factor acting first; in the order of Definition 3.25 no KV solution satisfies the equation (proved). Φ, a series in t¹², t¹³, t²³ (letters 0, 1, 2), stands for its class modulo horizontal chord relations; F = exp u for u in tder_2; TAut_3 acts on series. The characteristic is zero, where exp has its meaning. -/
def IsAssociatorSolution [CharZero K] (Φ : KV.Ass K (Fin 3)) (u : KV.tder K 2) : Prop :=
  ∃ φ ∈ KV.lie K (Fin 3), ∃ D ∈ KV.tder K 3,
    (∀ d, IsAssociatorSolution.chordClass d (GradedCompletion.exp φ) =
      IsAssociatorSolution.chordClass d Φ) ∧
    KV.tupleDer D (KV.Ass.gen 0 + KV.Ass.gen 1 + KV.Ass.gen 2) = 0 ∧
    KV.tupleDer D = KV.Ass.opEval φ (IsAssociatorSolution.piAlpha K) ∧
    KV.tanExp D =
      KV.tanExp (-KV.ins ![some 1, some 1, some 0] (u : Fin 2 → KV.Ass K (Fin 2))) *
        KV.tanExp (-KV.ins ![some 1, some 0, none] (u : Fin 2 → KV.Ass K (Fin 2))) *
        KV.tanExp (KV.ins ![none, some 1, some 0] (u : Fin 2 → KV.Ass K (Fin 2))) *
        KV.tanExp (KV.ins ![some 1, some 0, some 0] (u : Fin 2 → KV.Ass K (Fin 2)))

end Equations

end WFoamB
