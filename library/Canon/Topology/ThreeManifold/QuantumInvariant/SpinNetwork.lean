import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Category
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.UnitInterval

noncomputable section

open Real

namespace CrossinglessMatching

/-- The identity diagram of `TL_n`: point `i` is paired with `2n - 1 - i`, so each strand goes
straight across.
See more: ohtsuki-problems-invariants, §12.6, Remark (J. Roberts), p. 540.
Catalogue: qt-con-evaluation-of-a-q-spin-net. -/
def identity (n : ℕ) : CrossinglessMatching n where
  pair i := ⟨2 * n - 1 - i, by have := i.isLt; omega⟩
  involutive := by
    intro i; exact Fin.ext (show 2 * n - 1 - (2 * n - 1 - (i : ℕ)) = i by have := i.isLt; omega)
  pair_ne i h := by
    have h' : 2 * n - 1 - (i : ℕ) = i := congrArg Fin.val h; have := i.isLt; omega
  noncrossing i j h₁ h₂ h₃ := by
    have a : (i : ℕ) < j := h₁; have b : (j : ℕ) < 2 * n - 1 - i := h₂
    have c : 2 * n - 1 - (i : ℕ) < 2 * n - 1 - j := h₃; omega

end CrossinglessMatching

namespace QuantumGroup

/-- A labelled trivalent ribbon graph: finitely many darts `H`, edges the orbits of a
fixed-point-free involution `edgeInv`, vertices the orbits of `rotation` (all of size three: the
cyclic order at a vertex), and a label `n ∈ ℕ` on each edge, standing for the irreducible
`SU(2)`-representation `V_n` of dimension `n + 1`.
See more: ohtsuki-problems-invariants, §12.6, Remark (J. Roberts), p. 540.
Catalogue: qt-def-spin-network-2. -/
structure SpinRibbonGraph (H : Type*) where
  [finite : Finite H]
  /-- The other half of the edge of a dart. -/
  edgeInv : Equiv.Perm H
  edgeInv_edgeInv : ∀ h, edgeInv (edgeInv h) = h
  edgeInv_ne : ∀ h, edgeInv h ≠ h
  /-- The next dart at the same vertex, in the cyclic order. -/
  rotation : Equiv.Perm H
  rotation_three : ∀ h, rotation (rotation (rotation h)) = h
  rotation_ne : ∀ h, rotation h ≠ h
  /-- The label of the edge of a dart. -/
  label : H → ℕ
  label_edgeInv : ∀ h, label (edgeInv h) = label h

/-- A q-spin net: a labelled trivalent ribbon graph with its ribbon surface embedded in the plane,
one half-band `I × I → ℝ²` per dart (vertex end at `t = 0`). Two points have the same image exactly
when the ribbon surface identifies them: the half-bands of an edge meet along `t = 1` by
`s ↦ 1 - s`, and at a vertex the lower half of the end of `h` meets the upper half of the end of
`rotation h` by `s ↦ 1 - s` (`RibbonGlued`). So the graph is planar and the rotation is its cyclic
order.
See more: ohtsuki-problems-invariants, §12.6, Remark (J. Roberts), p. 540.
Catalogue: qt-def-spin-network-2. -/
structure PlanarSpinNetwork (H : Type*) extends SpinRibbonGraph H where
  /-- The half-band of each dart. -/
  band : H → C(unitInterval × unitInterval, ℝ × ℝ)
  band_eq_iff : ∀ x y : H × unitInterval × unitInterval,
    band x.1 x.2 = band y.1 y.2 ↔ RibbonGlued edgeInv rotation x y

/-- A Jones–Wenzl system with loop value `δ`: coefficients `coeff n D` of `f_n` on the diagrams
`D` of `TL_n`, with coefficient `1` on the identity and `tr(f_n E) = 0` for every other diagram
`E` (gluing `D` to `E` along the circle closes `numCircles D E` loops), where the trace form
`(D, E) ↦ δ^{numCircles D E}` of every `TL_n` is nondegenerate.
What the body gives: one family of coefficients and three laws. It has a term over the zero
ring at `δ = 0` (`jonesWenzlSystemPUnit` in the test file) and one over `ℚ(t)` at
`δ = t⁻¹` (`jonesWenzl_prepWitness` there). Asserted and not proved in this library: that a
system is the family of Jones–Wenzl projectors (no declaration compares its coefficients with
the idempotents of the Temperley–Lieb algebras), and that two systems over the same `R`, `δ`
are equal. Not proved here: over a nontrivial ring there is no system at `δ = 0` (the trace form of
`TL_1` is then zero); over the zero ring that sentence fails, as `jonesWenzlSystemPUnit` shows.
See more: ohtsuki-problems-invariants, §12.6, Remark (J. Roberts), p. 540.
Catalogue: qt-con-evaluation-of-a-q-spin-net. -/
structure JonesWenzlSystem (R : Type*) [CommRing R] (δ : R) where
  /-- The coefficient of a diagram in `f_n`. -/
  coeff : (n : ℕ) → CrossinglessMatching n → R
  coeff_identity : ∀ n, coeff n (CrossinglessMatching.identity n) = 1
  trace_eq_zero : ∀ (n : ℕ) (E : CrossinglessMatching n), E ≠ CrossinglessMatching.identity n →
    ∑ᶠ D : CrossinglessMatching n, coeff n D * δ ^ D.numCircles E = 0
  trace_nondegenerate : ∀ (n : ℕ) (c : CrossinglessMatching n → R),
    (∀ E, ∑ᶠ D : CrossinglessMatching n, c D * δ ^ D.numCircles E = 0) → c = 0

namespace SpinRibbonGraph

variable {H : Type*} (G : SpinRibbonGraph H)

/-- Admissibility at every vertex `(h, rotation h, rotation² h)`: the triangle inequalities and an
even label sum, so that the strands join up planarly.
See more: ohtsuki-problems-invariants, §12.6, Remark (J. Roberts), p. 540.
Catalogue: qt-con-evaluation-of-a-q-spin-net. -/
def IsAdmissible : Prop :=
  ∀ h, G.label h ≤ G.label (G.rotation h) + G.label (G.rotation (G.rotation h)) ∧
    (G.label h + G.label (G.rotation h) + G.label (G.rotation (G.rotation h))) % 2 = 0

/-- Box point `i < 2n` of the idempotent on dart `h` (label `n`): `(h, false, i)` for `i < n`, else
`(h, true, 2n - 1 - i)`. `(h, b, k)` is strand `k` (from the left, seen from the vertex) on the
vertex side (`b = false`) or the midpoint side (`b = true`) of the box.
See more: ohtsuki-problems-invariants, §12.6, Remark (J. Roberts), p. 540.
Catalogue: qt-con-evaluation-of-a-q-spin-net. -/
def boxPoint (h : H) (i : ℕ) : H × Bool × ℕ :=
  if i < G.label h then (h, false, i) else (h, true, 2 * G.label h - 1 - i)

/-- The steps between strand points: at a vertex, the `(a + b - c)/2` leftmost strands of `h` turn
left to the rightmost ones of `rotation h`; at a midpoint, strand `k` meets strand `n - 1 - k` of
the other half; in a box, the pairing of the diagram `D h`.
See more: ohtsuki-problems-invariants, §12.6, Remark (J. Roberts), p. 540.
Catalogue: qt-con-evaluation-of-a-q-spin-net. -/
def strandStep (D : ∀ h, CrossinglessMatching (G.label h)) (p q : H × Bool × ℕ) : Prop :=
  (p.2.1 = false ∧ p.2.2 < (G.label p.1 + G.label (G.rotation p.1) -
      G.label (G.rotation (G.rotation p.1))) / 2 ∧
      q = (G.rotation p.1, false, G.label (G.rotation p.1) - 1 - p.2.2)) ∨
    (p.2.1 = true ∧ q = (G.edgeInv p.1, true, G.label p.1 - 1 - p.2.2)) ∨
    ∃ i : Fin (2 * G.label p.1), p = G.boxPoint p.1 i ∧ q = G.boxPoint p.1 ((D p.1).pair i)

/-- The number of closed loops of the state `D`: the classes of strand points under the steps.
See more: ohtsuki-problems-invariants, §12.6, Remark (J. Roberts), p. 540.
Catalogue: qt-con-evaluation-of-a-q-spin-net. -/
def numLoops (D : ∀ h, CrossinglessMatching (G.label h)) : ℕ :=
  Nat.card (Quotient (Relation.EqvGen.setoid
    fun p q : {p : H × Bool × ℕ // p.2.2 < G.label p.1} => G.strandStep D p.1 q.1))

open Classical in
/-- The evaluation of a q-spin net: `∑_D (∏_h coeff (D h)) δ^{loops(D)}` over the choices of a
diagram in each half-edge's Jones–Wenzl idempotent; `0` if some vertex is not admissible.
It is typed on every rotation system `G` (a `SpinRibbonGraph`): no planarity is asked here,
where the q-spin net of the header is planar (`PlanarSpinNetwork`).
See more: ohtsuki-problems-invariants, §12.6, Remark (J. Roberts), p. 540.
Catalogue: qt-con-evaluation-of-a-q-spin-net. -/
def evaluation {R : Type*} [CommRing R] {δ : R} (J : JonesWenzlSystem R δ) : R :=
  if G.IsAdmissible then
    ∑ᶠ D : (∀ h, CrossinglessMatching (G.label h)),
      (∏ᶠ h, J.coeff (G.label h) (D h)) * δ ^ G.numLoops D
  else 0

end SpinRibbonGraph

/-- The four faces of the tetrahedron, edges `i` and `i + 3` opposite: `(0,1,2)`, `(0,4,5)`,
`(3,1,5)`, `(3,4,2)`.
See more: costantino-6j-hyperbolic-volume, Definition 3.2(1).
Catalogue: qt-def-r-admissible-6-tuple. -/
def tetrahedronFace : Fin 4 → Fin 3 → Fin 6 := ![![0, 1, 2], ![0, 4, 5], ![3, 1, 5], ![3, 4, 2]]

/-- The sum `θᵢ + θⱼ + θₖ` of a 6-tuple over the face `f = (i, j, k)`.
See more: costantino-6j-hyperbolic-volume, Definition 3.2(1).
Catalogue: qt-def-r-admissible-6-tuple. -/
def sixTupleFaceSum (θ : Fin 6 → ℝ) (f : Fin 4) : ℝ := ∑ k, θ (tetrahedronFace f k)

/-- `θ ∈ [0,1]^6` is R-admissible: each face triple satisfies the strict triangle inequalities
`θₖ < θᵢ + θⱼ`, i.e. `2θₖ < θᵢ + θⱼ + θₖ`. Tuples outside `[0,1]^6` are not R-admissible.
See more: costantino-6j-hyperbolic-volume, Definition 3.2(1).
Catalogue: qt-def-r-admissible-6-tuple. -/
def IsRAdmissibleSixTuple (θ : Fin 6 → ℝ) : Prop :=
  (∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ f k, 2 * θ (tetrahedronFace f k) < sixTupleFaceSum θ f

/-- An R-admissible `θ` is of hyperbolic type: on each face `1 < θᵢ + θⱼ + θₖ < 2` and
`θᵢ + θⱼ - θₖ < 1` for each `k` (`0 < θᵢ + θⱼ - θₖ` is R-admissibility).
See more: costantino-6j-hyperbolic-volume, Definition 3.2(3).
Catalogue: qt-def-6-tuple-of-hyperbolic-type. -/
def IsHyperbolicSixTuple (θ : Fin 6 → ℝ) : Prop :=
  IsRAdmissibleSixTuple θ ∧ ∀ f, (1 < sixTupleFaceSum θ f ∧ sixTupleFaceSum θ f < 2) ∧
    ∀ k, sixTupleFaceSum θ f - 2 * θ (tetrahedronFace f k) < 1

/-- An R-admissible `θ` is of Reshetikhin–Turaev type: on each face every entry is `< 1/2` and
`θᵢ + θⱼ + θₖ < 1`.
See more: costantino-6j-hyperbolic-volume, Definition 3.2(2).
Catalogue: qt-def-6-tuple-of-reshetikhin-turaev-type. -/
def IsReshetikhinTuraevSixTuple (θ : Fin 6 → ℝ) : Prop :=
  IsRAdmissibleSixTuple θ ∧
    ∀ f, (∀ k, θ (tetrahedronFace f k) < 1 / 2) ∧ sixTupleFaceSum θ f < 1

/-- The squares of `θ`: `Q₁ = π(θ₀+θ₁+θ₃+θ₄)`, `Q₂ = π(θ₀+θ₃+θ₂+θ₅)`, `Q₃ = π(θ₁+θ₄+θ₂+θ₅)`,
at indices `0, 1, 2`. Total in `θ`; hyperbolic type is a hypothesis of the statements.
See more: costantino-6j-hyperbolic-volume, p. 10, prose (§3.2).
Catalogue: qt-not-squares-and-triangles-of-a-hyperbolic-type-6-tuple. -/
def sixTupleSquare (θ : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![π * (θ 0 + θ 1 + θ 3 + θ 4), π * (θ 0 + θ 3 + θ 2 + θ 5), π * (θ 1 + θ 4 + θ 2 + θ 5)]

/-- The triangles of `θ`: `T_f = π(θᵢ + θⱼ + θₖ)` over the face `f`, so `T₀ = π(θ₀+θ₁+θ₂)`,
`T₁ = π(θ₀+θ₄+θ₅)`, `T₂ = π(θ₃+θ₁+θ₅)`, `T₃ = π(θ₃+θ₄+θ₂)`.
See more: costantino-6j-hyperbolic-volume, p. 10, prose (§3.2).
Catalogue: qt-not-squares-and-triangles-of-a-hyperbolic-type-6-tuple. -/
def sixTupleTriangle (θ : Fin 6 → ℝ) (f : Fin 4) : ℝ := π * sixTupleFaceSum θ f

/-- `T = max(T₀, T₁, T₂, T₃)`.
See more: costantino-6j-hyperbolic-volume, p. 10, prose (§3.2).
Catalogue: qt-not-squares-and-triangles-of-a-hyperbolic-type-6-tuple. -/
def sixTupleTriangleMax (θ : Fin 6 → ℝ) : ℝ :=
  max (max (sixTupleTriangle θ 0) (sixTupleTriangle θ 1))
    (max (sixTupleTriangle θ 2) (sixTupleTriangle θ 3))

end QuantumGroup
