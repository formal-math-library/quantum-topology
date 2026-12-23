import Canon.Lemmas.SurfaceDiagram.MarkedSquare
import Canon.Skein.DiagramEdgeCoordinates
import Canon.Skein.DiagramSkein.Witnesses.StretchedArc

/-!
# Tests for `Skein.SurfaceDiagram.edgeCoordinates`

* Properties: a coordinate is at most the number of the points at which the diagram itself meets
  the edge; the coordinates are the same for isotopic diagrams; the minimum is attained, so a
  coordinate is the number `n` exactly when some diagram in the class meets the edge `n` times
  and none meets it fewer times; it is `0` exactly when the diagram can be moved off the edge,
  and finite exactly when some diagram in the class meets the edge finitely often; each
  coordinate depends on its own edge only and grows with the edge; moving the edges by an
  isotopy that fixes the marked points does not change the coordinates.
* The square: the half-plane with the marked points `(0, -3)`, `(0, 0)`, `(0, 3)` on its
  boundary line, a square whose fourth vertex is the point at infinity of that line, with its
  four sides and a diagonal.  The arc around the vertex `(0, 0)` has the coordinates
  `(0, 1, 1, 0, 1)`, the arc around the vertex `(0, 3)` has `(0, 0, 1, 1, 0)`, and the two arcs
  together have the sum `(0, 1, 2, 1, 1)`.  In both triangles of the square these coordinates
  obey the triangle inequalities and have an even sum.
* A diagram that is not in minimal position: on the half-plane marked at `(0, 5)` the arc
  `x₀ = 1 - x₁²` meets the ray `x₁ = 0`, `0 < x₀` once, and its coordinate there is `0`.  On
  the square the same arc and the same ray have the coordinate `1`, as the ray then leaves a
  marked point.
* The value `⊤`: the coordinate of an arc at the whole surface.
-/

namespace Skein.SurfaceDiagram.EdgeCoordinatesSanity

open scoped Manifold ContDiff Topology

open Set

section Properties

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {ι : Type*}

/-- **Upper bound.** A coordinate of a diagram is at most the number of the points at which
the diagram itself meets the edge. -/
theorem edgeCoordinates_le_encard (C : SurfaceDiagram B) (e : ι → Set F) (i : ι) :
    edgeCoordinates C e i ≤ (C.carrier ∩ e i).encard :=
  iInf₂_le C (IsotopicB.refl C)

/-- **Isotopy invariance.** Isotopic diagrams have the same coordinates. -/
theorem edgeCoordinates_eq_of_isotopic {C C' : SurfaceDiagram B} (h : C.IsotopicB C')
    (e : ι → Set F) : edgeCoordinates C e = edgeCoordinates C' e := by
  funext i
  exact le_antisymm (le_iInf₂ fun D hD => iInf₂_le D (h.trans hD))
    (le_iInf₂ fun D hD => iInf₂_le D (h.symm.trans hD))

/-- **The minimum is attained.** Some diagram isotopic to `C` meets the edge in exactly
`n_e(C)` points. -/
theorem exists_isotopic_encard_eq (C : SurfaceDiagram B) (e : ι → Set F) (i : ι) :
    ∃ C' : SurfaceDiagram B, C.IsotopicB C' ∧
      (C'.carrier ∩ e i).encard = edgeCoordinates C e i := by
  have : Nonempty {C' : SurfaceDiagram B // C.IsotopicB C'} := ⟨⟨C, IsotopicB.refl C⟩⟩
  obtain ⟨⟨C', hC'⟩, h⟩ := ciInf_mem
    fun C' : {C' : SurfaceDiagram B // C.IsotopicB C'} => (C'.1.carrier ∩ e i).encard
  refine ⟨C', hC', h.trans ?_⟩
  rw [edgeCoordinates, iInf_subtype']

/-- **The minimal geometric intersection number.** The coordinate of `C` at an edge is `n`
exactly when every diagram isotopic to `C` meets the edge in at least `n` points and some
diagram isotopic to `C` meets it in exactly `n` points. -/
theorem edgeCoordinates_eq_iff (C : SurfaceDiagram B) (e : ι → Set F) (i : ι) (n : ℕ∞) :
    edgeCoordinates C e i = n ↔
      (∀ C' : SurfaceDiagram B, C.IsotopicB C' → n ≤ (C'.carrier ∩ e i).encard) ∧
        ∃ C' : SurfaceDiagram B, C.IsotopicB C' ∧ (C'.carrier ∩ e i).encard = n := by
  constructor
  · rintro rfl
    exact ⟨fun C' hC' => iInf₂_le C' hC', exists_isotopic_encard_eq C e i⟩
  · rintro ⟨hle, C', hC', hn⟩
    exact le_antisymm (hn ▸ iInf₂_le C' hC') (le_iInf₂ hle)

/-- **Zero.** A coordinate of `C` is `0` exactly when `C` can be moved off the edge: some
diagram isotopic to `C` is disjoint from the edge. -/
theorem edgeCoordinates_eq_zero_iff (C : SurfaceDiagram B) (e : ι → Set F) (i : ι) :
    edgeCoordinates C e i = 0 ↔
      ∃ C' : SurfaceDiagram B, C.IsotopicB C' ∧ Disjoint C'.carrier (e i) := by
  rw [edgeCoordinates_eq_iff]
  constructor
  · rintro ⟨-, C', hC', h⟩
    exact ⟨C', hC', disjoint_iff_inter_eq_empty.2 (encard_eq_zero.1 h)⟩
  · rintro ⟨C', hC', h⟩
    exact ⟨fun _ _ => zero_le, C', hC', encard_eq_zero.2 (disjoint_iff_inter_eq_empty.1 h)⟩

/-- **Finite values.** A coordinate of `C` is a natural number exactly when some diagram
isotopic to `C` meets the edge in finitely many points. -/
theorem edgeCoordinates_ne_top_iff (C : SurfaceDiagram B) (e : ι → Set F) (i : ι) :
    edgeCoordinates C e i ≠ ⊤ ↔
      ∃ C' : SurfaceDiagram B, C.IsotopicB C' ∧ (C'.carrier ∩ e i).Finite := by
  constructor
  · intro h
    obtain ⟨C', hC', hn⟩ := exists_isotopic_encard_eq C e i
    exact ⟨C', hC', encard_ne_top_iff.1 (hn ▸ h)⟩
  · rintro ⟨C', hC', hfin⟩ htop
    exact encard_ne_top_iff.2 hfin (top_le_iff.1 (htop ▸ iInf₂_le C' hC'))

/-- **Each edge has its own coordinate.** The coordinates with respect to a family of edges
taken from a larger family are the corresponding coordinates with respect to the larger
family. -/
theorem edgeCoordinates_comp {κ : Type*} (C : SurfaceDiagram B) (e : ι → Set F) (σ : κ → ι) :
    edgeCoordinates C (e ∘ σ) = edgeCoordinates C e ∘ σ :=
  rfl

/-- **Monotonicity.** Enlarging the edges does not lower the coordinates. -/
theorem edgeCoordinates_mono (C : SurfaceDiagram B) {e e' : ι → Set F} (h : ∀ i, e i ⊆ e' i) :
    edgeCoordinates C e ≤ edgeCoordinates C e' := fun i =>
  iInf₂_mono fun _ _ => encard_le_encard (inter_subset_inter_right _ (h i))

/-- **Moving the edges.** The coordinates do not change when the edges are moved by an isotopy
of the surface that fixes the marked points: moving the edges forward is moving the diagram
backward. -/
theorem edgeCoordinates_image_isotopy
    (Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F))
    (hΦ : ∀ x, (Φ x).1 = x.1) (h0 : ∀ p, Φ (0, p) = (0, p)) (hB : ∀ t, ∀ b ∈ B, Φ (t, b) = (t, b))
    (C : SurfaceDiagram B) (e : ι → Set F) :
    edgeCoordinates C (fun i => (fun p => (Φ (1, p)).2) '' e i) = edgeCoordinates C e := by
  have hφB : ∀ b ∈ B, timeDiffeo Φ hΦ 1 b = b := fun b hb => by
    rw [timeDiffeo_apply, hB 1 b hb]
  have hφsB : ∀ b ∈ B, (timeDiffeo Φ hΦ 1).symm b = b := fun b hb =>
    (timeDiffeo Φ hΦ 1).injective
      (((timeDiffeo Φ hΦ 1).apply_symm_apply b).trans (hφB b hb).symm)
  have hcard : ∀ (D : SurfaceDiagram B) (i : ι),
      ((timeDiffeo Φ hΦ 1) '' D.carrier ∩ (fun p => (Φ (1, p)).2) '' e i).encard =
        (D.carrier ∩ e i).encard := fun D i => by
    have h1 : (timeDiffeo Φ hΦ 1) '' D.carrier ∩ (fun p => (Φ (1, p)).2) '' e i =
        (timeDiffeo Φ hΦ 1) '' (D.carrier ∩ e i) :=
      (image_inter (timeDiffeo Φ hΦ 1).injective).symm
    rw [h1]
    exact Function.Injective.encard_image (timeDiffeo Φ hΦ 1).injective _
  funext i
  refine le_antisymm (le_iInf₂ fun D hD => ?_) (le_iInf₂ fun D hD => ?_)
  · -- push `D` forward
    have hiso : D.IsotopicB (map (timeDiffeo Φ hΦ 1) hφB D) :=
      IsImage.isotopic Φ hΦ h0 hB (isImage_map _ hφB D)
    refine (iInf₂_le (map (timeDiffeo Φ hΦ 1) hφB D) (hD.trans hiso)).trans_eq ?_
    rw [map_carrier]
    exact hcard D i
  · -- pull `D` back
    have him : IsImage (timeDiffeo Φ hΦ 1) (map (timeDiffeo Φ hΦ 1).symm hφsB D) D := by
      have h1 := (isImage_map (timeDiffeo Φ hΦ 1).symm hφsB D).symm
        (timeDiffeo Φ hΦ 1).symm.toHomeomorph
      exact h1
    have hiso : (map (timeDiffeo Φ hΦ 1).symm hφsB D).IsotopicB D :=
      IsImage.isotopic Φ hΦ h0 hB him
    refine (iInf₂_le (map (timeDiffeo Φ hΦ 1).symm hφsB D) (hD.trans hiso.symm)).trans_eq ?_
    rw [← hcard (map (timeDiffeo Φ hΦ 1).symm hφsB D) i, him.1]

end Properties

section Square

open Parabolas MarkedSquare

/-- **The arc around the vertex `(0, 0)` of the square.** The parabola arc `x₀ = 1 - x₁²` cuts
the vertex `(0, 0)` off the square: it runs from the side `-3 < x₁ < 0` to the side
`0 < x₁ < 3` across the diagonal.  Its coordinates on the four sides and the diagonal are
`(0, 1, 1, 0, 1)`: an isotopy keeps its two ends on their sides, on the two sides of the marked
point `(0, 0)`, so the arc keeps crossing the diagonal. -/
theorem edgeCoordinates_cornerArc : edgeCoordinates cornerArc edges = ![0, 1, 1, 0, 1] := by
  funext i
  refine le_antisymm ((edgeCoordinates_le_encard cornerArc edges i).trans
    (encard_arc_zero_inter_edges_le i)) (le_iInf₂ fun C' hC' => ?_)
  obtain ⟨h1, h2, h4⟩ := nonempty_inter_edges_of_isotopic_cornerArc hC'
  fin_cases i
  · exact zero_le
  · exact one_le_encard_iff_nonempty.2 h1
  · exact one_le_encard_iff_nonempty.2 h2
  · exact zero_le
  · exact one_le_encard_iff_nonempty.2 h4

/-- **The arc around the vertex `(0, 3)` of the square.** The parabola arc
`x₀ = 1 - (x₁ - 3)²` runs from the side `0 < x₁ < 3` to the side `3 < x₁`; its coordinates are
`(0, 0, 1, 1, 0)`. -/
theorem edgeCoordinates_upperArc : edgeCoordinates upperArc edges = ![0, 0, 1, 1, 0] := by
  funext i
  refine le_antisymm ((edgeCoordinates_le_encard upperArc edges i).trans
    (encard_arc_three_inter_edges_le i)) (le_iInf₂ fun C' hC' => ?_)
  obtain ⟨h2, h3⟩ := nonempty_inter_edges_of_isotopic_upperArc hC'
  fin_cases i
  · exact zero_le
  · exact zero_le
  · exact one_le_encard_iff_nonempty.2 h2
  · exact one_le_encard_iff_nonempty.2 h3
  · exact zero_le

/-- **A multi-curve with two components.** The two corner arcs together have the coordinates
`(0, 1, 2, 1, 1)`: the side `0 < x₁ < 3` carries one end of each arc, and is met twice by every
diagram isotopic to the pair. -/
theorem edgeCoordinates_bothArcs : edgeCoordinates bothArcs edges = ![0, 1, 2, 1, 1] := by
  funext i
  refine le_antisymm ((edgeCoordinates_le_encard bothArcs edges i).trans
    (encard_bothArcs_inter_edges_le i)) (le_iInf₂ fun C' hC' => ?_)
  obtain ⟨h1, h2, h3, h4⟩ := inter_edges_of_isotopic_bothArcs hC'
  fin_cases i
  · exact zero_le
  · exact one_le_encard_iff_nonempty.2 h1
  · exact h2
  · exact one_le_encard_iff_nonempty.2 h3
  · exact one_le_encard_iff_nonempty.2 h4

/-- **Addition.** The coordinates of the two corner arcs together are the sum of the
coordinates of the two arcs. -/
theorem edgeCoordinates_bothArcs_eq_add :
    edgeCoordinates bothArcs edges =
      edgeCoordinates cornerArc edges + edgeCoordinates upperArc edges := by
  rw [edgeCoordinates_bothArcs, edgeCoordinates_cornerArc, edgeCoordinates_upperArc]
  funext i
  fin_cases i
  · exact (add_zero 0).symm
  · exact (add_zero 1).symm
  · exact one_add_one_eq_two.symm
  · exact (zero_add 1).symm
  · exact (add_zero 1).symm

/-- **The coordinates tell the two corner arcs apart.** -/
theorem edgeCoordinates_cornerArc_ne_upperArc :
    edgeCoordinates cornerArc edges ≠ edgeCoordinates upperArc edges := by
  rw [edgeCoordinates_cornerArc, edgeCoordinates_upperArc]
  intro h
  exact one_ne_zero (congrFun h 1)

/-- **Triangle inequalities and parity.** The square has two triangles: one with the sides
`x₁ < -3`, `-3 < x₁ < 0` and the diagonal as edges, the other with the sides `0 < x₁ < 3`,
`3 < x₁` and the diagonal.  In each of them the three coordinates of the two corner arcs obey
the three triangle inequalities, and their sum is even. -/
theorem edgeCoordinates_bothArcs_triangle (t : Fin 3 → Fin 5)
    (ht : t = ![0, 1, 4] ∨ t = ![2, 3, 4]) :
    (∀ k, edgeCoordinates bothArcs edges (t k) ≤
      edgeCoordinates bothArcs edges (t (k + 1)) + edgeCoordinates bothArcs edges (t (k + 2))) ∧
      Even (∑ k, edgeCoordinates bothArcs edges (t k)) := by
  rw [edgeCoordinates_bothArcs]
  rcases ht with rfl | rfl
  · refine ⟨fun k => ?_, 1, ?_⟩
    · fin_cases k
      · show (0 : ℕ∞) ≤ 1 + 1
        exact zero_le
      · show (1 : ℕ∞) ≤ 1 + 0
        exact le_self_add
      · show (1 : ℕ∞) ≤ 0 + 1
        exact le_add_self
    · show ∑ k : Fin 3, (![0, 1, 2, 1, 1] : Fin 5 → ℕ∞) ((![0, 1, 4] : Fin 3 → Fin 5) k) = 1 + 1
      rw [Fin.sum_univ_three]
      show (0 : ℕ∞) + 1 + 1 = 1 + 1
      rw [zero_add]
  · refine ⟨fun k => ?_, 2, ?_⟩
    · fin_cases k
      · show (2 : ℕ∞) ≤ 1 + 1
        exact one_add_one_eq_two.ge
      · show (1 : ℕ∞) ≤ 1 + 2
        exact le_self_add
      · show (1 : ℕ∞) ≤ 2 + 1
        exact le_add_self
    · show ∑ k : Fin 3, (![0, 1, 2, 1, 1] : Fin 5 → ℕ∞) ((![2, 3, 4] : Fin 3 → Fin 5) k) = 2 + 2
      rw [Fin.sum_univ_three]
      show (2 : ℕ∞) + 1 + 1 = 2 + 2
      rw [add_assoc, one_add_one_eq_two]

/-- **The value `⊤`.** The coordinate of the arc around `(0, 0)` at the whole half-plane is
`⊤`: every diagram isotopic to the arc has infinitely many points. -/
theorem edgeCoordinates_cornerArc_univ :
    edgeCoordinates cornerArc (fun _ : Unit => univ) () = ⊤ := by
  refine top_le_iff.1 (le_iInf₂ fun C' hC' => ?_)
  rw [inter_univ]
  exact (encard_eq_top_iff.2 (infinite_carrier_of_isotopic (c := 0) (subset_refl _) hC')).ge

end Square

section NotMinimal

open Parabolas MarkedSquare

/-- **A diagram that is not in minimal position.** On the half-plane marked at `(0, 5)` the
parabola arc `x₀ = 1 - x₁²` meets the ray `x₁ = 0`, `0 < x₀` in one point, and its coordinate
at this ray is `0`: stretching the half-plane about the marked point moves the arc off the ray.
On the square, where `(0, 0)` is marked, the same arc has the coordinate `1` at the same
ray. -/
theorem edgeCoordinates_oneArc_diagonal :
    edgeCoordinates oneArc (fun _ : Unit => diagonal) () = 0 ∧
      (oneArc.carrier ∩ diagonal).encard = 1 := by
  have hdisj : Disjoint stretchedArc.carrier diagonal := by
    rw [stretchedArc_carrier]
    refine disjoint_left.2 fun x hx hd => ?_
    have h1 : x.1 0 = 1 - ((x.1 1 + 5) / 2) ^ 2 := hx
    have h2 : 0 < x.1 0 := hd.1
    have h3 : x.1 1 = 0 := hd.2
    rw [h3] at h1
    norm_num at h1
    linarith
  refine ⟨(edgeCoordinates_eq_zero_iff _ _ _).2
    ⟨stretchedArc, isotopic_oneArc_stretchedArc, hdisj⟩, ?_⟩
  rw [oneArc_carrier, arc_zero_inter_diagonal, encard_singleton]

end NotMinimal

end Skein.SurfaceDiagram.EdgeCoordinatesSanity
