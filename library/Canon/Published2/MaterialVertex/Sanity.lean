import Canon.Lemmas.NormalSurface.Gluing.Isotopy
import Canon.Lemmas.NormalSurfaces.Crushing.Fallback
import Canon.Lemmas.NormalSurfaces.LinkSurface
import Canon.Models.DoubledTetrahedronLink
import Canon.Published2.MaterialVertex
import Canon.Published2.OrientedEdge.Sanity

/-!
# Tests for the material vertices of a gluing of tetrahedra

The vertices of two tetrahedra glued along their whole boundaries, a 3-sphere, are material, and so
is the vertex of a lens space glued from one tetrahedron. The vertex of the figure-eight knot
complement is not, since its link is a torus. It does not matter which of the parallel surfaces
around the vertex is taken.
-/

namespace Published2.MaterialVertex.Sanity

open Metric

variable {τ : Type} {g : TetrahedralGluing τ}

/-- Property. The vertex is material exactly when every surface that cuts it off is a sphere. -/
theorem isMaterial_iff_forall (t : τ) (a : Fin 4) : IsMaterial g (g.vertex t a) ↔
    ∀ S, g.IsVertexLink (g.vertex t a) S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  constructor
  · rintro ⟨S, hS, ⟨e⟩⟩ S' hS'
    obtain ⟨H, -, -, h, -⟩ := hS'.hasPieceCoordinates.isNormallyIsotopic hS.hasPieceCoordinates
    subst h
    exact ⟨((H 1).image S').trans e⟩
  · exact fun h => ⟨_, NormalSurfaces.isVertexLink_linkSet g t a,
      h _ (NormalSurfaces.isVertexLink_linkSet g t a)⟩

/-- Property. Only vertices are material. -/
theorem IsMaterial.exists_vertex {v : g.space} (h : IsMaterial g v) : ∃ t a, g.vertex t a = v :=
  h.choose_spec.1.1

/-- Example. Two tetrahedra glued along their whole boundaries have a material vertex. -/
theorem isMaterial_double : IsMaterial Canon.Models.DoubledTetrahedron.doubleGluing
    (Canon.Models.DoubledTetrahedron.doubleGluing.vertex 0 0) :=
  ⟨_, TetrahedralGluing.isVertexLink_doubleLink 0 one_lt_two,
    TetrahedralGluing.nonempty_doubleLink_homeomorph_sphere⟩

/-- Example. The vertex of a lens space that is glued from one tetrahedron is material. -/
theorem isMaterial_lensSpace :
    IsMaterial NormalSurfaces.fallbackGluing (NormalSurfaces.fallbackGluing.vertex 0 0) :=
  ⟨_, NormalSurfaces.isVertexLink_linkSet _ 0 0, NormalSurfaces.nonempty_homeomorph_linkSet _
    NormalSurfaces.hasNoReversedEdge_fallbackGluing
    (NormalSurfaces.isSphericalVertex_fallbackGluing rfl)⟩

private theorem hasNoReversedEdge (h : OrientedEdge.NoneReversed g) : g.HasNoReversedEdge := by
  intro t i j hij he
  refine OrientedEdge.noneReversed_iff_eqvGen.1 h t i j hij ((Quot.eqvGen_exact he).mono ?_)
  rintro x y ⟨a, hi, hj, rfl⟩
  exact ⟨a, hi, hj, rfl, rfl, rfl⟩

private theorem vertex_figureEight (t : Fin 2) (a : Fin 4) :
    FigureEightKnot.gluing.vertex t a = FigureEightKnot.gluing.vertex 0 0 := by
  have h (s : Fin 2) (i b : Fin 4) (hib : i ≠ b) :=
    NormalSurfaces.vertex_vertexMap FigureEightKnot.gluing (t := s) hib
  have h11 : FigureEightKnot.gluing.vertex 1 1 = FigureEightKnot.gluing.vertex 0 0 :=
    h 0 2 0 (by decide)
  have h12 : FigureEightKnot.gluing.vertex 1 2 = FigureEightKnot.gluing.vertex 0 0 :=
    h 0 1 0 (by decide)
  have h01 : FigureEightKnot.gluing.vertex 0 1 = FigureEightKnot.gluing.vertex 0 0 :=
    (h 0 0 1 (by decide)).symm.trans h12
  have h02 : FigureEightKnot.gluing.vertex 0 2 = FigureEightKnot.gluing.vertex 0 0 :=
    (h 0 0 2 (by decide)).symm.trans h11
  have h13 : FigureEightKnot.gluing.vertex 1 3 = FigureEightKnot.gluing.vertex 0 0 :=
    (h 0 3 1 (by decide)).trans h01
  fin_cases t <;> fin_cases a
  exacts [rfl, h01, h02, (h 0 0 3 (by decide)).symm.trans h13, (h 0 1 2 (by decide)).trans h02, h11,
    h12, h13]

private theorem card_edgeClass_le [Finite (OrientedEdge g)] :
    Nat.card g.EdgeClass ≤ Nat.card (OrientedEdge g) := by
  refine Nat.card_le_card_of_surjective (Quot.lift (fun x => g.edgeClass x) ?_) fun C => ?_
  · rintro x y ⟨a, hb, hc, ht, hb', hc'⟩
    exact Subtype.ext (Quot.sound ⟨a, hb, hc, Prod.ext ht (Prod.ext hb' hc')⟩)
  · obtain ⟨o, ho⟩ := g.exists_edgeClass C
    exact ⟨Quot.mk _ o, ho⟩

/-- Non-example. The vertex of the figure-eight knot complement is not material. -/
theorem not_isMaterial_figureEight (t : Fin 2) (a : Fin 4) :
    ¬ IsMaterial FigureEightKnot.gluing (FigureEightKnot.gluing.vertex t a) := by
  classical
  rintro ⟨S, hS, e⟩
  have h := ((hS.hasPieceCoordinates.nonempty_homeomorph_sphere_iff
    (hasNoReversedEdge OrientedEdge.Sanity.noneReversed_figureEight)
    fun s => by simp [TetrahedralGluing.linkCoordinates, show ∀ o : Fin 3, ¬ (7 + o.val < 4) from
      fun o => by omega]).1 e).2
  have hv : ∀ s b, FigureEightKnot.gluing.vertex s b = FigureEightKnot.gluing.vertex t a :=
    fun s b => (vertex_figureEight s b).trans (vertex_figureEight t a).symm
  rw [TetrahedralGluing.HasEulerCharacteristic, TetrahedralGluing.eulerTwice, ← Nat.cast_sum,
    NormalSurfaces.sum_linkCoordinates] at h
  simp only [TetrahedralGluing.arcSum_linkCoordinates_eq, hv] at h
  have hw : FigureEightKnot.gluing.coordinateWeight (FigureEightKnot.gluing.linkCoordinates
      (FigureEightKnot.gluing.vertex t a)) ≤ 4 := by
    have hfin : Finite (OrientedEdge FigureEightKnot.gluing) := Nat.finite_of_card_ne_zero (by
      rw [OrientedEdge.Sanity.card_figureEight]
      exact four_ne_zero)
    let := Fintype.ofFinite FigureEightKnot.gluing.EdgeClass
    have hcard := card_edgeClass_le (g := FigureEightKnot.gluing)
    rw [OrientedEdge.Sanity.card_figureEight, Nat.card_eq_fintype_card] at hcard
    refine Nat.div_le_of_le_mul ((Finset.sum_le_card_nsmul _ _ 2 fun C _ => ?_).trans ?_)
    · rw [TetrahedralGluing.edgeCount, TetrahedralGluing.arcSum_linkCoordinates_eq,
        TetrahedralGluing.arcSum_linkCoordinates_eq]
      split_ifs <;> decide
    · rw [smul_eq_mul, Finset.card_univ]
      omega
  have h1 : ∑ _s : Fin 2, ∑ i : Fin 4, ∑ b : Fin 4,
      (((if i ≠ b ∧ True then 1 else 0 : ℕ) : ℕ) : ℤ) = 24 := by decide
  have h2 : (Finset.univ.filter fun _ : Fin 2 × Fin 4 => True).card = 8 := by decide
  omega

end Published2.MaterialVertex.Sanity
