/-
Proof of the Matveev–Piergallini theorem for special spines.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.FrameConnected
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GluingThickening
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.RecognisedSpine
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Recognition
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineOfGluing
import Canon.Topology.PiecewiseLinear.Spine.Statements

/-!
# The Matveev–Piergallini theorem for special spines: proof

Two special spines with several vertices are the dual spines of two gluings thickening them, so
the gluings are homeomorphic off their vertices; these are joined by moves of gluings, and the
dual spines of the gluings in between are special spines of the manifold.

* `Matveev.exists_spineMoves_proved`: the theorem.
-/

noncomputable section

open Set Topology Geometry Canon Canon.GluingSpines Canon.Ends SpineModel SpinePointKinds
open Geometry.SimplicialComplex

namespace Matveev

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A complex PL homeomorphic to one with two vertices has two vertices. -/
theorem spineVertices_nontrivial_of_plEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Geometry.SimplicialComplex ℝ F} {Q : Geometry.SimplicialComplex ℝ E} (e : PLEquiv P Q)
    (h : (spineVertices P.space).Nontrivial) : (spineVertices Q.space).Nontrivial := by
  let θ : P.space ≃ₜ Q.space :=
    { e.toEquiv with
      continuous_toFun := e.isPLMap_toFun.continuous.subtype_mk _
      continuous_invFun := e.isPLMap_invFun.continuous.subtype_mk _ }
  refine (h.image θ.injective).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (kind_openEmbedding_iff θ.isOpenEmbedding TetrahedralCone.isConeModel_vertexCone _).2 hx

variable [FiniteDimensional ℝ E] [DecidableEq E]

/-- The Matveev–Piergallini theorem for special spines.

Route: as in the source, through the dual triangulations.  Pachner's theorem in the form of Banagl
and Friedman, with moves that keep the vertices: `TetrahedralGluing.markedEquivalent_of_homeomorph`,
from the Hauptvermutung off the vertices, `Canon.Ends.exists_bijOn_of_homeomorph`.  It rests on
Alexander's theorem that stellar moves join triangulations of one polyhedron,
`Canon.exists_stellarEquivalent_pendant`.  Stellar moves and barycentric subdivisions are made of
the four moves by `TetrahedralGluing.exists_junctionEquivalent_of_stellar` and
`TetrahedralGluing.markedEquivalent_secondSubdivision`.  Arches in place of the vertices added on
the way: `TetrahedralGluing.moveEquivalent_of_markedEquivalent`.

Departures: no move removes a vertex of the given triangulations, so that the source's lemma on the
number of vertices is not needed.  An arch may stand anywhere,
`TetrahedralGluing.archEquivalent_of_isMaterial`, by tables of moves inside few tetrahedra and along
paths of tetrahedra; the source makes the V-move and the lune move of Matveev from 2–3 and 3–2 moves
and sweeps a membrane across a ball.  Each spine is recognised as the dual spine of a gluing of
tetrahedra with neighbourhood, by `Canon.GluingSpines.exists_gluing_neighbourhood`, so the gluings
are homeomorphic off their vertices, and by `TetrahedralGluing.exists_isSpecialSpine_of_homeomorph`
the dual spines along the way are special spines of the manifold.  This takes the place of the
theorem that a special spine determines its manifold. -/
theorem exists_spineMoves_proved {M : Geometry.SimplicialComplex ℝ E}
    (hM : M.IsCombinatorialManifoldWithBoundary 3) (hc : IsConnected M.space) {p q : ℕ}
    {P : Geometry.SimplicialComplex ℝ (Fin p → ℝ)} {Q : Geometry.SimplicialComplex ℝ (Fin q → ℝ)}
    (hP : IsSpecialSpine M P) (hQ : IsSpecialSpine M Q)
    (hP2 : (spineVertices P.space).Nontrivial) (hQ2 : (spineVertices Q.space).Nontrivial) :
    ∃ R : Σ m : ℕ, Geometry.SimplicialComplex ℝ (Fin m → ℝ),
      Relation.ReflTransGen
        (fun X Y : Σ m : ℕ, Geometry.SimplicialComplex ℝ (Fin m → ℝ) =>
          IsSpecialSpine M Y.2 ∧ (IsSpineMoveTwoThree X.2 Y.2 ∨ IsSpineMoveThreeTwo X.2 Y.2))
        ⟨p, P⟩ R ∧
      Nonempty (PLEquiv R.2 Q) := by
  classical
  -- each spine is recognised as the dual spine of a gluing
  have key : ∀ {r : ℕ} {X : Geometry.SimplicialComplex ℝ (Fin r → ℝ)}, IsSpecialSpine M X →
      (spineVertices X.space).Nontrivial →
      ∃ (Y : Geometry.SimplicialComplex ℝ E) (n : ℕ) (_ : 1 < n)
        (g : TetrahedralGluing (Fin n)), X.faces.Finite ∧ g.HasNoReversedEdge ∧ IsSpine M Y.space ∧
        (∃ R, g.IsSpineRealisation R X) ∧
        ∀ [Fintype g.secondSubdivision.Vertices] [DecidableEq g.secondSubdivision.Vertices],
        ∃ (f : (g.secondSubdivision.Vertices → ℝ) → E)
          (N : Set (g.secondSubdivision.Vertices → ℝ)),
          IsCompact N ∧ N ⊆ (SpineModels.realise
            g.secondSubdivision.simplicialComplex.toPreAbstractSimplicialComplex).space ∧
          (∀ z ∈ g.dualSpineComplex.space, N ∈ 𝓝[(SpineModels.realise
            g.secondSubdivision.simplicialComplex.toPreAbstractSimplicialComplex).space] z) ∧
          IsPiecewiseAffineOn f N ∧ InjOn f N ∧ MapsTo f N M.space ∧
          f '' g.dualSpineComplex.space = Y.space ∧ (∀ y ∈ Y.space, f '' N ∈ 𝓝[M.space] y) := by
    intro r X hX hX2
    obtain ⟨hspec, Y, hY, ⟨e⟩⟩ := hX
    obtain ⟨_, -, hF, -, hYT, -⟩ := exists_spineFrame hY
    let θ : X.space ≃ₜ Y.space :=
      { e.toEquiv with
        continuous_toFun := e.isPLMap_toFun.continuous.subtype_mk _
        continuous_invFun := e.isPLMap_invFun.continuous.subtype_mk _ }
    obtain ⟨n, hn, g, hg, hN⟩ := exists_gluing_neighbourhood hM e.isPLMap_invFun.1
      (fun x hx => ⟨hF.subset (hYT.2.1 hx).1, hF.notMem_boundary x (hYT.2.1 hx)⟩)
      (SpinePointKinds.isSpecialPolyhedron_of_homeomorph θ.symm hspec)
      (spineVertices_nontrivial_of_plEquiv e hX2)
    let := Fintype.ofFinite g.secondSubdivision.Vertices
    obtain ⟨f, N, -, -, hND, hf, hfi, -, hfY, -⟩ := hN
    have hDN : g.dualSpineComplex.space ⊆ N := fun z hz => mem_of_mem_nhdsWithin
      ((g.mem_space_dualSpineComplex_iff).1 hz).1 (hND z hz)
    exact ⟨Y, n, hn, g, e.isPLMap_toFun.1, hg, hY,
      TetrahedralGluing.exists_realisation_of_recognised (hf.mono hDN) (hfi.mono hDN) hfY e,
      fun {_ _} => hN⟩
  obtain ⟨P₀, m, hm, K, hPf, hK, hP₀, ⟨R, hR⟩, hKN⟩ := key hP hP2
  obtain ⟨Q₀, n, hn, K', hQf, hK', hQ₀, ⟨R', hR'⟩, hK'N⟩ := key hQ hQ2
  have := Fin.nontrivial_iff_two_le.2 hm
  have := Fin.nontrivial_iff_two_le.2 hn
  let := Fintype.ofFinite K.secondSubdivision.Vertices
  let := Fintype.ofFinite K'.secondSubdivision.Vertices
  obtain ⟨f, N, hN, hNX, hND, hf, hfi, hfM, hfQ, hfN⟩ := hKN
  obtain ⟨f', N', hN', hNX', hND', hf', hfi', hfM', hfQ', hfN'⟩ := hK'N
  have hNr : N ∩ range K.secondWeights = N := by
    rw [K.range_secondWeights, inter_eq_left.2 hNX]
  have hNr' : N' ∩ range K'.secondWeights = N' := by
    rw [K'.range_secondWeights, inter_eq_left.2 hNX']
  have h := isThickening_secondWeights (K := K) hN (K.range_secondWeights ▸ hND) hf.1 hfi
    (hNr.symm ▸ hfM) hfQ (hNr.symm ▸ hfN)
  have h' := isThickening_secondWeights (K := K') hN' (K'.range_secondWeights ▸ hND') hf'.1 hfi'
    (hNr'.symm ▸ hfM') hfQ' (hNr'.symm ▸ hfN')
  obtain ⟨_, -, hF, -, hPT, -, hcase⟩ := exists_spineFrame hP₀
  obtain ⟨G, -⟩ := h.exists_homeomorph hF hPT
  obtain ⟨_⟩ := h.nonempty_chartedSpace hM hP₀
  have := hF.preconnectedSpace hc hPT hcase
  have : PreconnectedSpace K.offVertices := ⟨G.symm.surjective.range_eq ▸
    isPreconnected_range G.symm.continuous⟩
  obtain ⟨e⟩ := h.nonempty_homeomorph h' hM hc hP₀ hQ₀
  have hDN : K.dualSpineComplex.space ⊆ N := fun z hz => mem_of_mem_nhdsWithin
    ((K.mem_space_dualSpineComplex_iff).1 hz).1 (hND z hz)
  exact TetrahedralGluing.exists_spineMoves_of_homeomorph hK hK' e
    (fun {_ _ _} _ a => K.exists_isSpecialSpine_of_homeomorph hP₀
      ⟨hf.mono hDN, hfQ ▸ (hfi.mono hDN).bijOn_image⟩ a)
    hPf hQf hR hR'

end Matveev
