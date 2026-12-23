import Canon.Topology.Surface.MarkedSurface.Triangulation
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.GroupTheory.Coxeter.Length

noncomputable section

open Finset AlgebraicGeometry
universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A trivalent ribbon graph `Γ`: the half-edges at `v` are `(v, 0), (v, 1), (v, 2)` in cyclic
order, glued by the involution `pair`; a fixed point is a leg ending on a boundary segment of `S`.
See more: fock-goncharov-moduli-local-systems, §9.1, unnumbered.
Catalogue: qt-def-the-ideal-triangulation-t-dual-to-a-marked-trivalent-ribbon. -/
structure TrivalentRibbonGraph where
  /-- The vertices. -/ Vertex : Type
  [fintypeVertex : Fintype Vertex]
  [decidableEqVertex : DecidableEq Vertex]
  /-- The edge pairing of the half-edges. -/ pair : Vertex × Fin 3 → Vertex × Fin 3
  pair_involutive : Function.Involutive pair

attribute [instance] TrivalentRibbonGraph.fintypeVertex TrivalentRibbonGraph.decidableEqVertex

namespace TrivalentRibbonGraph
variable (Γ : TrivalentRibbonGraph)

/-- The edges of `Γ`: the orbits `{h, pair h}` of the pairing (an inner edge or a leg).
See more: fock-goncharov-moduli-local-systems, §9.1, unnumbered.
Catalogue: qt-def-the-ideal-triangulation-t-dual-to-a-marked-trivalent-ribbon. -/
abbrev Edge : Type := {s : Finset (Γ.Vertex × Fin 3) // ∃ p, s = {p, Γ.pair p}}
/-- The edge of `Γ` carrying the half-edge `p`.
See more: fock-goncharov-moduli-local-systems, §9.1, unnumbered.
Catalogue: qt-def-the-ideal-triangulation-t-dual-to-a-marked-trivalent-ribbon. -/
def edgeOf (p : Γ.Vertex × Fin 3) : Γ.Edge := ⟨{p, Γ.pair p}, p, rfl⟩
/-- `T_Γ`: a face for each vertex `v`, its side `i` dual to the half-edge `(v, i)`, an edge for
each edge of `Γ`; ideal triangulations of `Ŝ` dual to `Γ` are its ideal realizations.
This is the combinatorial type of `T_Γ`: the gluing pattern determined by the ribbon structure.
Orientation dictionary: the cyclic order `(v, 0), (v, 1), (v, 2)` at `v` is the order of the
sides `0, 1, 2` of the face `v`, so `i ↦ i + 1` at a vertex is `i ↦ i + 1` on the dual sides.
Not claimed: the marked surface `Ŝ_Γ` obtained by gluing, nor that for `Γ` of type `Ŝ` there is
an ideal realization on `Ŝ`, unique up to the mapping class group.
See more: fock-goncharov-moduli-local-systems, §9.1, unnumbered.
Catalogue: qt-def-the-ideal-triangulation-t-dual-to-a-marked-trivalent-ribbon. -/
def dualTriangulation : CombinatorialTriangulation where
  Edge := Γ.Edge
  Face := Γ.Vertex
  side v i := Γ.edgeOf (v, i)
  card_side := by
    rintro ⟨_, p, rfl⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight (q := (· ∈ ({p, Γ.pair p} : Finset _)))
      fun q => ?_), Nat.card_eq_finsetCard]
    · by_cases h : Γ.pair p = p
      · simp only [h, mem_singleton, insert_eq_of_mem, card_singleton, List.mem_cons,
          OfNat.one_ne_ofNat, List.not_mem_nil, or_self, or_false]
      · simp only [Finset.card_pair (Ne.symm h), List.mem_cons, OfNat.ofNat_ne_one,
          List.not_mem_nil, or_false, or_true]
    · simp only [edgeOf, Subtype.mk.injEq, Finset.mem_insert, Finset.mem_singleton, Prod.mk.eta]
      refine ⟨fun h => ?_, ?_⟩
      · have hq := Finset.mem_insert_self q {Γ.pair q}
        rw [h] at hq
        simpa only [mem_insert, mem_singleton] using hq
      · rintro (rfl | rfl)
        · rfl
        · rw [Γ.pair_involutive p, Finset.pair_comm]

end TrivalentRibbonGraph

/-- FG's data `𝐓` on `Ŝ`: an ideal triangulation, a vertex of each face, a reduced word of the
longest element `w₀` of the Weyl group `W` (a reduced word no shorter than any element of `W`).
See more: fock-goncharov-moduli-local-systems, Definition 8.3.
Catalogue: qt-def-the-combinatorial-data-t-triangulation-vertex-choices-reduce. -/
structure PuncturedSurface.TriangulationDatum {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (S : PuncturedSurface 𝓝 F) where
  /-- The ideal triangulation `T`. -/ triangulation : S.IdealTriangulation
  /-- The chosen vertex `v_i` of each face. -/ vertex : triangulation.1.Face → Fin 3
  /-- The reduced word `i` of `w₀`. -/ word : List B
  isReduced : cs.IsReduced word
  length_le : ∀ w, cs.length w ≤ word.length
/-- The inner points of the m-triangulation of a triangle (9.2): `a + b + c = m`, two nonzero.
See more: fock-goncharov-moduli-local-systems, §9.1, unnumbered, formula (9.2).
Catalogue: qt-con-parametrization-of-the-inner-vertices-of-the-m-triangulation. -/
def innerTriples (m : ℕ) : Finset (Fin 3 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i j, i ≠ j → a i ≠ 0 ∨ a j ≠ 0

namespace CombinatorialTriangulation
variable (Δ : CombinatorialTriangulation) (m : ℕ)

/-- The gluing: `a` on side `i` of `f` is `b` on side `j` of `g` if both carry one edge, reversed.
See more: fock-goncharov-moduli-local-systems, §9.1, formula (9.1).
Catalogue: qt-not-the-index-sets-i-m-and-j-m-reindexing-the-canonical-coordina. -/
def mGluing (p q : Δ.Face × innerTriples m) : Prop :=
  ∃ i j, (p.1, i) ≠ (q.1, j) ∧ Δ.side p.1 i = Δ.side q.1 j ∧ p.2.1 (i + 2) = 0 ∧
    q.2.1 (j + 2) = 0 ∧ q.2.1 j = p.2.1 (i + 1) ∧ q.2.1 (j + 1) = p.2.1 i
/-- `I^m_T`: the vertices of the m-triangulation of `T` off the punctures (inner points, glued).
See more: fock-goncharov-moduli-local-systems, §9.1, formula (9.1).
Catalogue: qt-not-the-index-sets-i-m-and-j-m-reindexing-the-canonical-coordina. -/
def IndexSetI : Type := Quot (Δ.mGluing m)
/-- `J^m_T ⊆ I^m_T`: the points not on a boundary edge (every side through them is interior).
See more: fock-goncharov-moduli-local-systems, §9.1, formula (9.1).
Catalogue: qt-not-the-index-sets-i-m-and-j-m-reindexing-the-canonical-coordina. -/
def indexSetJ : Set (Δ.IndexSetI m) :=
  {x | ∃ p, Quot.mk _ p = x ∧ ∀ i, p.2.1 (i + 2) = 0 → Δ.IsInteriorEdge (Δ.side p.1 i)}

variable {Δ m}

/-- `x ∈ I^m` is of vertex type: its triple has `a, b, c > 0` (inside a face).
See more: fock-goncharov-moduli-local-systems, §9, unnumbered (Figures 9.1-9.3).
Catalogue: qt-def-vertex-type-and-edge-type-elements-of-i-m. -/
def IndexSetI.IsVertexType (x : Δ.IndexSetI m) : Prop :=
  ∃ p : Δ.Face × innerTriples m, Quot.mk _ p = x ∧ ∀ k, p.2.1 k ≠ 0
/-- `x ∈ I^m` is of edge type: one entry of its triple vanishes (a point inside an edge).
See more: fock-goncharov-moduli-local-systems, §9, unnumbered (Figures 9.1-9.3).
Catalogue: qt-def-vertex-type-and-edge-type-elements-of-i-m. -/
def IndexSetI.IsEdgeType (x : Δ.IndexSetI m) : Prop :=
  ∃ p : Δ.Face × innerTriples m, Quot.mk _ p = x ∧ ∃ k, p.2.1 k = 0

end CombinatorialTriangulation

/-- `I^m_Γ := I^m_{T_Γ}`. The source's regime: `Γ` of type `Ŝ` (nonempty, connected — a gloss, not
printed), not special; the definition takes any `Γ`, and statements about it carry that regime.
See more: fock-goncharov-moduli-local-systems, §9.1, formula (9.1).
Catalogue: qt-not-the-index-sets-i-m-and-j-m-reindexing-the-canonical-coordina. -/
abbrev TrivalentRibbonGraph.IndexSetI (Γ : TrivalentRibbonGraph) (m : ℕ) : Type :=
  Γ.dualTriangulation.IndexSetI m
/-- `J^m_Γ := J^m_{T_Γ}`. The source's regime: `Γ` of type `Ŝ` (nonempty, connected — a gloss, not
printed), not special; the definition takes any `Γ`, and statements about it carry that regime.
See more: fock-goncharov-moduli-local-systems, §9.1, formula (9.1).
Catalogue: qt-not-the-index-sets-i-m-and-j-m-reindexing-the-canonical-coordina. -/
abbrev TrivalentRibbonGraph.indexSetJ (Γ : TrivalentRibbonGraph) (m : ℕ) : Set (Γ.IndexSetI m) :=
  Γ.dualTriangulation.indexSetJ m
/-- `Δ_n(m) = {(x_0, …, x_n) : ∑ x_i = m, x_i ≥ 0}` (10.4). The printed ⸤∈ Rn⸥ is read as
`ℝ^{n+1}`: the tuple `(x_0, …, x_n)` has `n + 1` entries, (10.5) writes `Δ_3(m)` in four
coordinates, and the hypersimplices are cut from the `n + 1`-dimensional cube. The source takes
`m` a positive integer; here `m = 0` is admitted, with `Δ_n(0) = {0}`.
See more: fock-goncharov-moduli-local-systems, §10.4, unnumbered, formula (10.4).
Catalogue: qt-def-the-simplex-n-m. -/
def scaledStdSimplex (n m : ℕ) : Set (Fin (n + 1) → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = m}
/-- The cells of the hypersimplicial decomposition of `Δ_n(m)`: floors `k` with `1 ≤ m - ∑ k ≤ n`.
See more: fock-goncharov-moduli-local-systems, §10.4, unnumbered (following Lemma 10.2).
Catalogue: qt-con-the-hypersimplicial-decomposition-of-the-simplex-n-m. -/
def hypersimplexIndex (n m : ℕ) : Finset (Fin (n + 1) → Fin m) :=
  univ.filter fun k => ∑ i, (k i : ℕ) + 1 ≤ m ∧ m ≤ ∑ i, (k i : ℕ) + n
/-- The hypersimplicial decomposition: cell `k` is `Δ_n(m) ∩ {k_i ≤ x_i ≤ k_i + 1}` (hypersimplex).
At `m = 0` there is no cell (`Fin 0` is empty) while `Δ_n(0) = {0}`: Lemma 10.2 (the cells cover
`Δ_n(m)`) is a statement for `0 < m` and `1 ≤ n` (at `n = 0` there is no cell either,
while `Δ_0(m) = {m}`).
See more: fock-goncharov-moduli-local-systems, §10.4, unnumbered (following Lemma 10.2).
Catalogue: qt-con-the-hypersimplicial-decomposition-of-the-simplex-n-m. -/
def hypersimplicialDecomposition (n m : ℕ) (k : hypersimplexIndex n m) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ scaledStdSimplex n m ∧ ∀ i, ((k.1 i : ℕ) : ℝ) ≤ x i ∧ x i ≤ (k.1 i : ℕ) + 1}
/-- The labels `A, B, C, D` (sides) and `E, F` (old and new diagonal) of a flip, Figure 10.1.
See more: fock-goncharov-moduli-local-systems, §10.4, unnumbered, formula (10.5), Figure 10.4.
Catalogue: qt-con-the-labelled-tetrahedron-3-m-e-with-e-faces-and-f-faces. -/
inductive FlipEdge | A | B | C | D | E | F
/-- The vertices of `Δ_3(m)(E)` joined by the edge with label `ℓ` (vertex `v` is FG's `v + 1`).
See more: fock-goncharov-moduli-local-systems, §10.4, unnumbered, formula (10.5), Figure 10.4.
Catalogue: qt-con-the-labelled-tetrahedron-3-m-e-with-e-faces-and-f-faces. -/
def FlipEdge.ends : FlipEdge → Finset (Fin 4)
  | .A => {1, 2} | .B => {2, 3} | .C => {3, 0} | .D => {0, 1} | .E => {0, 2} | .F => {1, 3}
/-- The edge of `Δ_3(m)(E)` labelled `ℓ`: the points of `Δ_3(m)` supported on `ℓ.ends`.
See more: fock-goncharov-moduli-local-systems, §10.4, unnumbered, formula (10.5), Figure 10.4.
Catalogue: qt-con-the-labelled-tetrahedron-3-m-e-with-e-faces-and-f-faces. -/
def FlipEdge.tetrahedronEdge (m : ℕ) (ℓ : FlipEdge) : Set (Fin 4 → ℝ) :=
  {x | x ∈ scaledStdSimplex 3 m ∧ ∀ v ∉ ℓ.ends, x v = 0}
/-- The face of `Δ_3(m)(E)` opposite the vertex `v`.
See more: fock-goncharov-moduli-local-systems, §10.4, unnumbered, formula (10.5), Figure 10.4.
Catalogue: qt-con-the-labelled-tetrahedron-3-m-e-with-e-faces-and-f-faces. -/
def FlipEdge.tetrahedronFace (m : ℕ) (v : Fin 4) : Set (Fin 4 → ℝ) :=
  {x | x ∈ scaledStdSimplex 3 m ∧ x v = 0}
/-- The face opposite `v` is an e-face: it contains the edge `E` (`v` is not an end of `E`).
See more: fock-goncharov-moduli-local-systems, §10.4, unnumbered, formula (10.5), Figure 10.4.
Catalogue: qt-con-the-labelled-tetrahedron-3-m-e-with-e-faces-and-f-faces. -/
def FlipEdge.IsEFace (v : Fin 4) : Prop := v ∉ FlipEdge.E.ends
/-- The face opposite `v` is an f-face: it contains the edge `F`.
See more: fock-goncharov-moduli-local-systems, §10.4, unnumbered, formula (10.5), Figure 10.4.
Catalogue: qt-con-the-labelled-tetrahedron-3-m-e-with-e-faces-and-f-faces. -/
def FlipEdge.IsFFace (v : Fin 4) : Prop := v ∉ FlipEdge.F.ends
/-- Stand-in restriction data (no `G`): `A_{G,Ŝ}`, `X_{G,Ŝ}`, each `A_{G,Q_E}`, `X_{G,Q_E}`,
the restrictions.
A hypothesis bundle, not the printed notion: arbitrary schemes and morphisms standing in for
`A_{G,Ŝ}`, `X_{G,Ŝ}`, `A_{G,Q_E}`, `X_{G,Q_E}` and the maps provided by the restriction to `Q_E`;
no `G`, no surface. Not claimed: that any field is computed from `G`, `Ŝ` and the triangulation.
`AdditionalLemmas.IsGenericEdge` works with the local systems themselves and needs no such data.
See more: fock-goncharov-moduli-local-systems, §10.7, unnumbered (in the proof of Proposition 10.2).
Catalogue: qt-def-generic-edge-of-a-triangulation. -/
structure CombinatorialTriangulation.QuadRestriction (Δ : CombinatorialTriangulation) where
  /-- `A_{G,Ŝ}`. -/ aSurface : Scheme.{u}
  /-- `X_{G,Ŝ}`. -/ xSurface : Scheme.{u}
  /-- `A_{G,Q_E}`. -/ aQuad : Δ.Edge → Scheme.{u}
  /-- `X_{G,Q_E}`. -/ xQuad : Δ.Edge → Scheme.{u}
  /-- The restriction maps. -/ resA : ∀ e, aSurface ⟶ aQuad e
  resX : ∀ e, xSurface ⟶ xQuad e
