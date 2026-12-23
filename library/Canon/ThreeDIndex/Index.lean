/-
The 3D index of ideal triangulations with any number of cusps.
-/
import Canon.KnotResurgence.ThreeDIndex
import Canon.ThreeDIndex.NormalMulticurve
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The 3D index of an ideal triangulation

Garoufalidis, Hodgson, Rubinstein and Segerman define the index of an ideal triangulation with
`N` tetrahedra and `r` torus cusps from a choice of one quadrilateral type in each tetrahedron and
of `N - r` basic edges, whose rows form an integer basis of the row space of the Neumann–Zagier
matrix.  It is also the sum of the symmetric summands over the edge weights modulo the lattice of
the cusp relations.

## Main definitions

* `TuraevViro.GluedTetrahedra.IsBasicEdges`, `TuraevViro.GluedTetrahedra.quadSummand`,
  `TuraevViro.GluedTetrahedra.IsWellDefinedAt`: the index with a quad choice and basic edges.
* `TuraevViro.GluedTetrahedra.cuspIncidence`, `TuraevViro.GluedTetrahedra.cuspRelationSpan`,
  `TuraevViro.GluedTetrahedra.cuspLattice`, `TuraevViro.GluedTetrahedra.IsIndexSum`: the index as
  a sum over edge weights modulo the cusp relations.
* `TuraevViro.GluedTetrahedra.IsPeripheralBasis`, `TuraevViro.GluedTetrahedra.chargeTurning`:
  meridians and longitudes and the turning numbers of a peripheral charge.
* `TuraevViro.GluedTetrahedra.IsPeripheralIndex`: the index at a peripheral homology class.
-/

noncomputable section

open Finset HahnSeries

namespace TuraevViro.GluedTetrahedra

open ThreeDIndex

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The row `(A | B)` of the edge `e` for the quad choice `Q`: with the incidence numbers
`(ā, b̄, c̄)` in the cyclic order of the three types that puts `Q t` in the middle, the pair
`(ā - b̄, c̄ - b̄)`.

See more: ghrs-1-efficient-triangulations p.17 -/
def edgeEquationRow (Q : T.Tet → Fin 3) (e : T.Edge) (t : T.Tet) : ℤ × ℤ :=
  ((T.edgeCount e t (Q t + 2) : ℤ) - T.edgeCount e t (Q t),
    (T.edgeCount e t (Q t + 1) : ℤ) - T.edgeCount e t (Q t))

open Classical in
/-- `B` is a set of **basic edges** for the quad choice `Q`: as many edges as there are tetrahedra
less cusps, whose rows form an integer basis of the row space of the Neumann–Zagier matrix.

See more: ghrs-1-efficient-triangulations p.19 -/
def IsBasicEdges (Q : T.Tet → Fin 3) (B : Finset T.Edge) : Prop :=
  B.card + Fintype.card T.Cusp = Fintype.card T.Tet ∧
    LinearIndependent ℤ (fun e : {e // e ∈ B} => T.edgeEquationRow Q e.1) ∧
      ∀ e, T.edgeEquationRow Q e ∈
        Submodule.span ℤ (Set.range fun e : {e // e ∈ B} => T.edgeEquationRow Q e.1)

/-- The **summand of the 3D index** at the edge weights `k`, for a quad choice `Q` and a row `ω` of
turning numbers: `(-q^(1/2)) ^ (k ⬝ ν + ν_ω) ∏ I_Δ(-b_t, a_t)`, where `a_t` and `b_t` are the
differences of `ω + k ⬝ (ā, b̄, c̄)` from its entry at `Q t`, `ν = 2 - ∑ b̄` and `ν_ω = -∑ ω (Q)`.

See more: ghrs-1-efficient-triangulations p.19
See more: ghrs-1-efficient-triangulations p.24 -/
def quadSummand (Q : T.Tet → Fin 3) (ω : T.Tet → Fin 3 → ℤ) (k : T.Edge → ℤ) : LaurentSeries ℤ :=
  negVarPow (∑ e, k e * (2 - ∑ t, (T.edgeCount e t (Q t) : ℤ)) - ∑ t, ω t (Q t)) *
    ∏ t, tetrahedronIndex (-(T.weightedRow k ω t (Q t + 1) - T.weightedRow k ω t (Q t)))
      (T.weightedRow k ω t (Q t + 2) - T.weightedRow k ω t (Q t))

open Classical in
/-- Edge weights given on a set of edges, extended by zero. -/
def extendWeights (B : Finset T.Edge) (k : {e // e ∈ B} → ℤ) (e : T.Edge) : ℤ :=
  if h : e ∈ B then k ⟨e, h⟩ else 0

/-- The index is **well defined** at the turning numbers `ω`: for every integer `n`, only finitely
many weights on the edges of `B` give a summand with a non-zero coefficient of some `q^(j/2)`
with `j ≤ n`.

See more: ghrs-1-efficient-triangulations p.19
Convention: `B` is meant to be a set of basic edges (`IsBasicEdges`), over which the source sums; for any other set the same condition stands as a default. The series are in `t = q^(1/2)`, so this is the coefficient of `t ^ j`; the sum then converges coefficientwise. -/
def IsWellDefinedAt (Q : T.Tet → Fin 3) (B : Finset T.Edge) (ω : T.Tet → Fin 3 → ℤ) : Prop :=
  ∀ n : ℤ, {k : {e // e ∈ B} → ℤ |
    ∃ j ≤ n, (T.quadSummand Q ω (T.extendWeights B k)).coeff j ≠ 0}.Finite

open Classical in
/-- The **incidence matrix** `C = (c_he)` of cusps and edges: the number of ends of the edge `e`
on the cusp `h`, so that each column has the sum `2`.

See more: ghrs-1-efficient-triangulations p.20 -/
def cuspIncidence (h : T.Cusp) : T.Edge → ℕ :=
  Quot.lift (fun x : T.Tet × TetEdge => (x.2.1.filter fun a => T.cuspAt x.1 a = h).card)
    (by
      rintro x y ⟨f, hx, hs, hy, hy'⟩
      have key : ∀ a ∈ x.2.1, T.cuspAt y.1 (T.perm f a) = T.cuspAt x.1 a := fun a ha =>
        (Quot.sound ⟨f, hx, fun e => hs ((show a = _ from e) ▸ ha), by rw [hy]⟩).symm
      rw [hy', Finset.filter_image, Finset.card_image_of_injective _ (T.perm f).injective]
      exact congrArg Finset.card (Finset.filter_congr fun a ha => by rw [key a ha]))

/-- The span `⟨C⟩` of the **cusp relation vectors**: the real subspace of `ℝ^E` generated by the
rows of the incidence matrix of cusps and edges.

See more: ghrs-1-efficient-triangulations p.25 -/
def cuspRelationSpan : Submodule ℝ (T.Edge → ℝ) :=
  Submodule.span ℝ (Set.range fun h e => (T.cuspIncidence h e : ℝ))

/-- The **integer points `ℤ^E ∩ ⟨C⟩`** of the span of the cusp relation vectors: the index is a sum
over `ℤ^E` modulo them.

See more: ghrs-1-efficient-triangulations p.26
Convention: `(ℤ^N + ⟨C⟩)/⟨C⟩` is `ℤ^N` modulo these points; for a gluing that is not ideal the rows are those of all classes of vertices. -/
def cuspLattice : AddSubgroup (T.Edge → ℤ) :=
  T.cuspRelationSpan.toAddSubgroup.comap ((Int.castAddHom ℝ).compLeft T.Edge)

/-- `I` is the **index as a sum over classes of edge weights**: for every choice of
representatives of `ℤ^E` modulo the cusp lattice, the symmetric summands
`q ^ (∑ k) ∏ J(ω + k ⬝ (ā, b̄, c̄))` are summable with sum `I`.

See more: ghrs-1-efficient-triangulations p.26
Convention: every set of representatives is required to give the sum; for torus cusps the summand depends only on the class. -/
def IsIndexSum (ω : T.Tet → Fin 3 → ℤ) (I : LaurentSeries ℤ) : Prop :=
  ∀ r : (T.Edge → ℤ) ⧸ T.cuspLattice → T.Edge → ℤ, (∀ x, QuotientAddGroup.mk (r x) = x) →
    ∃ s : SummableFamily ℤ ℤ ((T.Edge → ℤ) ⧸ T.cuspLattice),
      (∀ x, s x = T.indexSummand ω (r x)) ∧ s.hsum = I

/-- `μ` and `lam` give a **meridian and longitude on every cusp**: essential multicurves on that
cusp whose classes form a basis of the peripheral homology.

See more: ghrs-1-efficient-triangulations p.20
Convention: any basis, of either orientation; each curve may be replaced by an essential multicurve of its class on its cusp. -/
def IsPeripheralBasis (μ lam : T.Cusp → T.NormalMulticurve) : Prop :=
  (∀ h, (μ h).IsEssential ∧ (lam h).IsEssential ∧ (μ h).LiesOn h ∧ (lam h).LiesOn h) ∧
    Function.Bijective fun c : T.Cusp → ℤ × ℤ =>
      ∑ h, ((c h).1 • (μ h).homologyClass + (c h).2 • (lam h).homologyClass)

/-- The turning numbers of the **peripheral charge** `(m, e)`, the class `∑ (-m λ + e μ)`.

See more: ghrs-1-efficient-triangulations p.20
Convention: turning numbers add linearly, so the combination is taken without resolving crossings. -/
def chargeTurning (μ lam : T.Cusp → T.NormalMulticurve) (m e : T.Cusp → ℤ) (t : T.Tet)
    (j : Fin 3) : ℤ :=
  ∑ h, (e h * (μ h).turningNumber t j - m h * (lam h).turningNumber t j)

/-- `I` is the **3D index at the peripheral class** `x`: it is the index at the turning numbers of
every essential multicurve in the class, and such a multicurve exists.

See more: ghrs-1-efficient-triangulations p.20 -/
def IsPeripheralIndex (x : T.PeripheralHomology) (I : LaurentSeries ℤ) : Prop :=
  (∃ γ : T.NormalMulticurve, γ.IsEssential ∧ γ.homologyClass = x) ∧
    ∀ γ : T.NormalMulticurve, γ.IsEssential → γ.homologyClass = x →
      T.IsIndexSum γ.turningNumber I

end TuraevViro.GluedTetrahedra

end
