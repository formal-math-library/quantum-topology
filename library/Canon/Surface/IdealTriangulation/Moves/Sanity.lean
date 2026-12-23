/-
Tests for diagonal exchanges and isotopies of ideal triangulations.
-/
import Canon.Surface.IdealTriangulation.EdgeForm
import Canon.Surface.IdealTriangulation.Moves
import Canon.Surface.IdealTriangulation.Vertex
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.FlipSide
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange
import Canon.Lemmas.Surface.IdealRealization.ExchangeUnique
import Canon.Lemmas.Topology.Isotopy
import Canon.Surface.IdealTriangulation.Witnesses.Triangle
import Canon.Surface.IdealTriangulation.Witnesses.Square
import Canon.Lemmas.QuantumTrace.Bridge.IsotopicFaces

/-!
# Tests for the moves between ideal triangulations

* Isotopy: it is reflexive, symmetric and transitive, with the bijections of labels composed;
  renaming the edges of a triangulation gives an isotopic one for the renaming; an isotopy moves
  each point of an edge to the corresponding edge along a path in the surface.  The edges alone are
  compared: a triangulation is isotopic to its mirror image, whose antisymmetric form is minus that
  of the triangulation; where the sides of the faces keep their cyclic order the form is the same.
  Example: the square cut by a curved arc is isotopic to the square cut by the diagonal.
  Non-example: in the disjoint union of two triangles, exchanging the labels of the two triangles
  gives a triangulation which a homeomorphism carries edge by edge onto the first one, but no
  isotopy does.
* Diagonal exchange: the exchanged edge is never a boundary edge and the boundary edges stay the
  same.  At an edge between two different faces the new diagonal is disjoint from the other edges,
  passes through the interior of the two old faces and is not the old diagonal, the sides of the
  two new faces are read off, and the faces outside the square keep their sides.  At an edge whose
  two sides belong to the same face the exchange is the identity, and this is the case exactly
  when the edge is the only one leading to some ideal vertex.  Exchanges are carried along
  homeomorphisms and along renamings of the edges (the reindexing relation).  Two exchanges in a
  row at the same edge restore the other edges and the sides of the faces, the two faces of the
  square being interchanged.  Every triangulation has a diagonal exchange at every interior edge,
  and between two different faces it has one whose new diagonal is straight (two medians of the
  old faces) and which, exchanged again, gives back the edges of the triangulation (the
  reflexivity relation).  The exchange is well defined up to isotopy: the two new faces fill the
  square of the two old ones, any two diagonal exchanges of a triangulation at the same edge are
  isotopic, each is isotopic to the straight one, and two exchanges in a row at the same edge give
  back the triangulation up to isotopy, whichever representatives are taken.  The exchange depends
  on the triangulation only through its edges, not through the parametrisation of its faces, and
  isotopic triangulations, also with renamed edges, have isotopic exchanges.  Examples: the square
  cut by one diagonal is exchanged into the square cut by the other diagonal, in the plane and in
  the space glued from two triangles, and a second exchange gives back the five edges of the first
  square; the once-punctured torus, a square with its opposite sides glued, has a diagonal
  exchange; a triangle folded around a puncture is its own exchange at the folded edge.
  Non-examples: a triangulation is not a diagonal exchange of itself at an edge between two faces,
  the single triangle admits none, and the mirror image of a triangulation of the once-punctured
  torus, which has the side labels of an exchange and the same edges, is not one.
* The two cut squares are not isotopic, for the identity bijection of labels.
-/

namespace Surface

namespace IdealTriangulationMovesSanity

open IdealTriangulation

section IsotopicB

variable {F F' F'' E E' E'' : Type*} {S : Type*} [TopologicalSpace S]

/-- Every ideal triangulation is isotopic to itself. -/
theorem isIsotopic_refl (T : IdealTriangulation S F E) : T.IsIsotopic T (Equiv.refl E) :=
  ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => by simp⟩

/-- Isotopy is symmetric, with the inverse bijection of labels. -/
theorem isIsotopic_symm {T : IdealTriangulation S F E} {T' : IdealTriangulation S F' E'}
    {σ : E ≃ E'} (h : T.IsIsotopic T' σ) : T'.IsIsotopic T σ.symm := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨g.symm, ?_, fun e => ?_⟩
  · have h1 := hg.trans_homeomorph (Homeomorph.IsotopicB.refl g.symm)
    have h2 : g.trans g.symm = Homeomorph.refl S := by
      ext x
      simp
    rw [h2] at h1
    exact h1.symm
  · have h3 := he (σ.symm e)
    rw [Equiv.apply_symm_apply] at h3
    rw [← h3, Set.image_image]
    simp

/-- Isotopy is transitive, with the composed bijection of labels. -/
theorem isIsotopic_trans {T : IdealTriangulation S F E} {T' : IdealTriangulation S F' E'}
    {T'' : IdealTriangulation S F'' E''} {σ : E ≃ E'} {τ : E' ≃ E''} (h : T.IsIsotopic T' σ)
    (h' : T'.IsIsotopic T'' τ) : T.IsIsotopic T'' (σ.trans τ) := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨g', hg', he'⟩ := h'
  refine ⟨g.trans g', hg.trans_homeomorph hg', fun e => ?_⟩
  rw [Equiv.trans_apply, ← he', ← he, Set.image_image]
  rfl

/-- Renaming the edges of a triangulation through a bijection `σ` of labels gives a
triangulation with the same faces, whose edge `σ e` is the edge `e`, and which is isotopic to
the given one for the bijection `σ`. -/
theorem isIsotopic_relabel (T : IdealTriangulation S F E) (σ : E ≃ E') :
    ∃ T' : IdealTriangulation S F E', (∀ f k, T'.side f k = σ (T.side f k)) ∧
      (∀ f, T'.faceSet f = T.faceSet f) ∧ (∀ e, T'.edgeSet (σ e) = T.edgeSet e) ∧
      T.IsIsotopic T' σ :=
  ⟨T.relabel σ, fun _ _ => rfl, fun _ => rfl, relabel_edgeSet T σ,
    Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => by rw [relabel_edgeSet]; simp⟩

/-- An isotopy moves every point of an edge, along a path in the surface, to a point of the
corresponding edge of the other triangulation. -/
theorem exists_joined_of_isIsotopic {T : IdealTriangulation S F E}
    {T' : IdealTriangulation S F' E'} {σ : E ≃ E'} (h : T.IsIsotopic T' σ) {e : E} {x : S}
    (hx : x ∈ T.edgeSet e) : ∃ y ∈ T'.edgeSet (σ e), Joined x y := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨g x, he e ▸ Set.mem_image_of_mem g hx, ?_⟩
  obtain ⟨G, h0, h1, -⟩ := Homeomorph.isotopic_iff.1 hg
  exact ⟨⟨⟨fun t => G (t, x), by fun_prop⟩, h0 x, h1 x⟩⟩

/-- **The form.**  When the sides of the faces of two ideal triangulations keep their cyclic order,
the edges corresponding through a bijection of labels, the two triangulations have the same
antisymmetric form. -/
theorem edgeForm_of_side [Fintype F] [Fintype F'] {T : IdealTriangulation S F E}
    {T' : IdealTriangulation S F' E'} {σ : E ≃ E'} (τ : F ≃ F') (r : F → Fin 3)
    (hs : ∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k)) (a b : E' → ℤ) :
    edgeForm T'.side a b = edgeForm T.side (a ∘ σ) (b ∘ σ) := by
  change ∑ f, ∑ k : Fin 3, (a (T'.side f (k + 1)) * b (T'.side f k) -
    a (T'.side f k) * b (T'.side f (k + 1))) = ∑ f, ∑ k : Fin 3, (a (σ (T.side f (k + 1))) *
      b (σ (T.side f k)) - a (σ (T.side f k)) * b (σ (T.side f (k + 1))))
  refine (Fintype.sum_equiv τ _ _ fun f =>
    Fintype.sum_equiv (Equiv.addRight (r f)) _ _ fun k => ?_).symm
  rw [Equiv.coe_addRight, add_right_comm, hs, hs]

/-- **Mirror images.**  The edges alone are compared: every ideal triangulation is isotopic to its
mirror image, which has the same edges and lists the sides of each face in the opposite order.  The
antisymmetric form of the mirror image is the opposite one. -/
theorem isIsotopic_mirrored [Fintype F] (T : IdealTriangulation S F E) :
    T.IsIsotopic T.mirrored (Equiv.refl E) ∧
      ∀ a b, edgeForm T.mirrored.side a b = -edgeForm T.side a b := by
  refine ⟨⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => by simp [T.mirrored_edgeSet]⟩,
    fun a b => ?_⟩
  change ∑ f, ∑ k : Fin 3, (a (T.side f (-(k + 1))) * b (T.side f (-k)) -
    a (T.side f (-k)) * b (T.side f (-(k + 1)))) = -∑ f, ∑ k : Fin 3, (a (T.side f (k + 1)) *
      b (T.side f k) - a (T.side f k) * b (T.side f (k + 1)))
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Fin.sum_univ_three]
  change a (T.side f 2) * b (T.side f 0) - a (T.side f 0) * b (T.side f 2) +
    (a (T.side f 1) * b (T.side f 2) - a (T.side f 2) * b (T.side f 1)) +
    (a (T.side f 0) * b (T.side f 1) - a (T.side f 1) * b (T.side f 0)) =
    -(a (T.side f 1) * b (T.side f 0) - a (T.side f 0) * b (T.side f 1) +
    (a (T.side f 2) * b (T.side f 1) - a (T.side f 1) * b (T.side f 2)) +
    (a (T.side f 0) * b (T.side f 2) - a (T.side f 2) * b (T.side f 0)))
  ring

end IsotopicB

section Oriented

open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [ConnectedSpace S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {F F' E E' : Type*} {T : IdealTriangulation S F E} {T' : IdealTriangulation S F' E'}
  {σ : E ≃ E'}

/-- **Isotopy on an oriented surface.**  Take two ideal triangulations of a connected surface,
smooth for an orientation of the surface: the sides of every face are listed counterclockwise.
They are isotopic exactly when a homeomorphism isotopic to the identity carries edges onto edges
and faces onto faces, and the sides of corresponding faces correspond in their cyclic order. -/
theorem isIsotopic_iff_exists_image_faceSet (hT : T.IsSmooth (𝓡∂ 2) o)
    (hT' : T'.IsSmooth (𝓡∂ 2) o) : T.IsIsotopic T' σ ↔
      ∃ (τ : F ≃ F') (h : S ≃ₜ S), (Homeomorph.refl S).IsotopicB h ∧
        (∀ e, h '' T.edgeSet e = T'.edgeSet (σ e)) ∧
        (∀ f, h '' T.faceSet f = T'.faceSet (τ f)) ∧
        ∀ f, ∃ r, ∀ k, T'.side (τ f) (k + r) = σ (T.side f k) :=
  ⟨hT.exists_image_faceSet_of_isIsotopic hT', fun ⟨_, h, hh, he, _⟩ => ⟨h, hh, he⟩⟩

/-- Isotopic ideal triangulations of a connected oriented surface have the same edge form, the
form of the commutation relations of the Chekhov–Fock algebra. -/
theorem edgeForm_of_isIsotopic [Fintype F] [Fintype F'] (hT : T.IsSmooth (𝓡∂ 2) o)
    (hT' : T'.IsSmooth (𝓡∂ 2) o) (h : T.IsIsotopic T' σ) (a b : E' → ℤ) :
    edgeForm T'.side a b = edgeForm T.side (a ∘ σ) (b ∘ σ) := by
  obtain ⟨τ, -, -, -, -, hs⟩ := hT.exists_image_faceSet_of_isIsotopic hT' h
  choose r hr using hs
  change ∑ f, ∑ k : Fin 3, _ = ∑ f, ∑ k : Fin 3, _
  rw [← τ.sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (r f))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Equiv.coe_addRight, hr, add_right_comm, hr]
  rfl

/-- The mirror image of a triangulation has the same edges, hence is isotopic to it, and it lists
the sides of every face in the opposite order.  On a connected oriented surface it is not a
triangulation for the same orientation, as soon as the edge form is not zero. -/
theorem not_isSmooth_mirrored [Fintype F] (hT : T.IsSmooth (𝓡∂ 2) o) {a b : E → ℤ}
    (hab : edgeForm T.side a b ≠ 0) :
    T.IsIsotopic T.mirrored (Equiv.refl E) ∧ ¬ T.mirrored.IsSmooth (𝓡∂ 2) o := by
  have hiso : T.IsIsotopic T.mirrored (Equiv.refl E) :=
    ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => by
      rw [Equiv.refl_apply, T.mirrored_edgeSet]
      exact Set.image_id _⟩
  refine ⟨hiso, fun hm => hab ?_⟩
  have h1 := edgeForm_of_isIsotopic hT hm hiso a b
  have h2 : edgeForm T.mirrored.side a b = -edgeForm T.side a b := by
    change ∑ f, ∑ k : Fin 3, _ = -∑ f, ∑ k : Fin 3, _
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_neg_distrib,
      ← Equiv.sum_comp ((Equiv.addRight (1 : Fin 3)).trans (Equiv.neg _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : -(-(k + 1) + 1) = k := by abel
    change a (T.side f (-(-(k + 1) + 1))) * b (T.side f (-(-(k + 1)))) -
      a (T.side f (-(-(k + 1)))) * b (T.side f (-(-(k + 1) + 1))) = _
    rw [hk, neg_neg]
    ring
  have h3 : edgeForm T.mirrored.side a b = edgeForm T.side a b := h1
  omega

end Oriented

/-- A real isotopy.  The square cut by the arc `v (2 - u) = u`, which joins the same two corners
as the diagonal, is isotopic to the square cut by the diagonal, with the same labels: a
continuous family of homeomorphisms of the square, starting at the identity, pushes the diagonal
onto the arc.  The two triangulations are different, since their edges `0` differ. -/
theorem isIsotopic_square_squareCurved :
    square.IsIsotopic squareCurved (Equiv.refl _) ∧
      squareCurved.edgeSet 0 = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
        ((p : unitInterval × unitInterval).2 : ℝ) *
          (2 - ((p : unitInterval × unitInterval).1 : ℝ)) =
            ((p : unitInterval × unitInterval).1 : ℝ)} ∧
      squareCurved.edgeSet 0 ≠ square.edgeSet 0 := by
  refine ⟨⟨squareSlide 1, ?_, fun e => (congr_edgeSet square (squareSlide 1) e).symm⟩,
    squareCurved_edgeSet_zero, fun h => ?_⟩
  · exact Homeomorph.isotopic_iff.2 ⟨⟨fun q => squareSlide q.1 q.2, continuous_squareSlide⟩,
      squareSlide_zero, fun _ => rfl, fun t => (squareSlide t).isHomeomorph⟩
  · have hI : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
    have hc : ((⟨1 / 2, hI⟩, ⟨1 / 2, hI⟩) : unitInterval × unitInterval) ∈ squareCornersᶜ := by
      rintro ⟨h1 | h1, -⟩
      · change (1 / 2 : ℝ) = 0 at h1
        norm_num at h1
      · change (1 / 2 : ℝ) = 1 at h1
        norm_num at h1
    have hm : (⟨(⟨1 / 2, hI⟩, ⟨1 / 2, hI⟩), hc⟩ :
        (squareCornersᶜ : Set (unitInterval × unitInterval))) ∈ square.edgeSet 0 := by
      rw [square_edgeSet]
      change (1 / 2 : ℝ) = 1 / 2
      rfl
    rw [← h, squareCurved_edgeSet_zero] at hm
    have hm' : (1 / 2 : ℝ) * (2 - 1 / 2) = 1 / 2 := hm
    norm_num at hm'

/-- In the disjoint union of two triangles, with the edges labelled by the pairs (triangle,
side), there is a triangulation whose edges are the same arcs with the labels of the two
triangles exchanged.  Any such triangulation is carried edge by edge onto the given one by a
homeomorphism, but it is not isotopic to it with the same indexing: an isotopy keeps every edge
in its component. -/
theorem not_isIsotopic_twoTriangles_swap :
    (∃ T' : IdealTriangulation (IdealRealization twoSide) (Fin 2) (Fin 2 × Fin 3),
      ∀ f k, T'.edgeSet (f, k) = twoTriangles.edgeSet (Equiv.swap 0 1 f, k)) ∧
    ∀ T' : IdealTriangulation (IdealRealization twoSide) (Fin 2) (Fin 2 × Fin 3),
      (∀ f k, T'.edgeSet (f, k) = twoTriangles.edgeSet (Equiv.swap 0 1 f, k)) →
      (∃ h : IdealRealization twoSide ≃ₜ IdealRealization twoSide,
        ∀ e, h '' twoTriangles.edgeSet e = T'.edgeSet e) ∧
      ¬ twoTriangles.IsIsotopic T' (Equiv.refl _) := by
  constructor
  · refine ⟨twoTriangles.relabel twoSwapLabel, fun f k => ?_⟩
    have h := twoTriangles.relabel_edgeSet twoSwapLabel (Equiv.swap 0 1 f, k)
    have h2 : twoSwapLabel (Equiv.swap 0 1 f, k) = (f, k) := by
      change (Equiv.swap 0 1 (Equiv.swap 0 1 f), k) = (f, k)
      rw [Equiv.swap_apply_self]
    rw [h2] at h
    exact h
  intro T' hT'
  have hrel : ∀ e, T'.edgeSet e = twoTriangles.edgeSet (twoSwapLabel e) := fun e => hT' e.1 e.2
  refine ⟨⟨twoSwap, fun e => by rw [hrel, twoSwap_image_edgeSet]⟩, fun h => ?_⟩
  have hx : twoTriangles.faceMap 0 ⟨sideAt 0 (1 / 2), sideAt_mem 0 (by norm_num) (by norm_num)⟩
      ∈ twoTriangles.edgeSet ((0, 0) : Fin 2 × Fin 3) :=
    ⟨0, 0, _, rfl, sideAt_add_two 0 (1 / 2), rfl⟩
  obtain ⟨y, hy, ⟨γ⟩⟩ := exists_joined_of_isIsotopic h hx
  rw [Equiv.refl_apply, hrel] at hy
  have hy1 : twoIndex y = 1 := twoIndex_of_mem_edgeSet hy
  have hc : twoIndex (γ 0) = twoIndex (γ 1) :=
    PreconnectedSpace.constant inferInstance (continuous_twoIndex.comp γ.continuous)
  rw [γ.source, γ.target, hy1, twoIndex_faceMap] at hc
  exact absurd hc (by decide)

section Exchange

variable {F E : Type*} [DecidableEq F] {S : Type*} [TopologicalSpace S]

/-- A diagonal exchange takes place at an interior edge: the exchanged edge is not a boundary
edge. -/
theorem not_isBoundaryEdge_of_isDiagonalExchange {T T' : IdealTriangulation S F E} {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) :
    ¬ T.IsBoundaryEdge (T.side f₁ k₁) := by
  rintro ⟨p, -, huniq⟩
  have h1 := huniq (f₁, k₁) rfl
  have h2 := huniq (f₂, k₂) h.2.1.symm
  exact h.1 (h1.trans h2.symm)

/-- A diagonal exchange does not change which edges are boundary edges. -/
theorem isBoundaryEdge_iff_of_isDiagonalExchange {T T' : IdealTriangulation S F E} {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (e : E) :
    T'.IsBoundaryEdge e ↔ T.IsBoundaryEdge e := by
  obtain ⟨-, -, hside, -, -⟩ := h
  by_cases hne : f₁ = f₂
  · have hsame : T'.side = T.side := by
      rw [hside]
      funext f k
      simp [flipSide, hne]
    unfold IsBoundaryEdge
    rw [hsame]
  -- the four sides of the square are moved around it, the other sides stay
  unfold IsBoundaryEdge
  rw [hside]
  simp only [DiagonalExchange.flipSide_eq k₁ k₂ T.side hne]
  exact ((DiagonalExchange.perm f₁ k₁ f₂ k₂).bijective.existsUnique_iff
    (p := fun q : F × Fin 3 => T.side q.1 q.2 = e)).symm

/-- The new diagonal does not meet the other edges of the old triangulation. -/
theorem disjoint_edgeSet_of_isDiagonalExchange {T T' : IdealTriangulation S F E} {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) {e : E} (he : e ≠ T.side f₁ k₁) :
    Disjoint (T'.edgeSet (T.side f₁ k₁)) (T.edgeSet e) := by
  rw [← h.2.2.2.1 e he]
  exact T'.edgeSet_disjoint he.symm

/-- After a diagonal exchange in the square with sides `a, b, c, d` (counterclockwise, `a, b` in
the face `f₁` and `c, d` in the face `f₂`), the face `f₁` has the sides `b, c` and the face
`f₂` the sides `d, a`, after the diagonal; the other faces keep their sides. -/
theorem side_of_isDiagonalExchange {T T' : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hne : f₁ ≠ f₂) :
    T'.side f₁ k₁ = T.side f₁ k₁ ∧ T'.side f₁ (k₁ + 1) = T.side f₁ (k₁ + 2) ∧
      T'.side f₁ (k₁ + 2) = T.side f₂ (k₂ + 1) ∧ T'.side f₂ k₂ = T.side f₁ k₁ ∧
      T'.side f₂ (k₂ + 1) = T.side f₂ (k₂ + 2) ∧ T'.side f₂ (k₂ + 2) = T.side f₁ (k₁ + 1) ∧
      ∀ f, f ≠ f₁ → f ≠ f₂ → T'.side f = T.side f := by
  obtain ⟨-, hs, hside, -, -⟩ := h
  rw [hside]
  refine ⟨flipSide_fst _ _ _ _ _ hne, flipSide_fst_add_one _ _ _ _ _ hne,
    flipSide_fst_add_two _ _ _ _ _ hne, ?_, flipSide_snd_add_one _ _ _ _ _ hne,
    flipSide_snd_add_two _ _ _ _ _ hne, fun f h1 h2 => ?_⟩
  · rw [flipSide_snd _ _ _ _ _ hne, hs]
  · funext k
    exact flipSide_of_ne _ _ _ _ _ h1 h2 k

/-- Two diagonal exchanges of the same triangulation at the same edge have the same edges, apart
from the new diagonal. -/
theorem edgeSet_eq_of_isDiagonalExchange {T T' T'' : IdealTriangulation S F E} {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (h' : T.IsDiagonalExchange T'' f₁ k₁ f₂ k₂) {e : E} (he : e ≠ T.side f₁ k₁) :
    T'.edgeSet e = T''.edgeSet e := by
  rw [h.2.2.2.1 e he, h'.2.2.2.1 e he]

/-- The new diagonal passes through the interior of each of the two old faces: it has points in
the face `f₁` and points in the face `f₂` which lie on no edge of the old triangulation. -/
theorem exists_pos_of_isDiagonalExchange {T T' : IdealTriangulation S F E} {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hne : f₁ ≠ f₂) :
    (∃ x : idealTriangle, (∀ j, 0 < (x : Fin 3 → ℝ) j) ∧
        T.faceMap f₁ x ∈ T'.edgeSet (T.side f₁ k₁)) ∧
      ∃ x : idealTriangle, (∀ j, 0 < (x : Fin 3 → ℝ) j) ∧
        T.faceMap f₂ x ∈ T'.edgeSet (T.side f₁ k₁) := by
  obtain ⟨-, hs, -, hedge, -, hgeo⟩ := h
  obtain ⟨-, hc₁, hc₂⟩ := hgeo hne
  -- a point of a face near the corner opposite to the side `k` lies on no other edge
  have key : ∀ (f : F) (k : Fin 3), T.side f k = T.side f₁ k₁ →
      ((f, k) = (f₁, k₁) ∨ (f, k) = (f₂, k₂)) →
      ∀ x : idealTriangle, 1 - (1 / 2 : ℝ) < (x : Fin 3 → ℝ) (k + 2) →
        T.faceMap f x ∈ T'.edgeSet (T.side f₁ k₁) → ∀ j, 0 < (x : Fin 3 → ℝ) j := by
    intro f k hfk hcase x hx hmem j
    refine lt_of_le_of_ne (idealTriangle_nonneg x.2 j) fun h0 => ?_
    obtain ⟨m, hm⟩ := exists_side_of_eq_zero h0.symm
    have hmk : m ≠ k := by
      rintro rfl
      rw [hm] at hx
      norm_num at hx
    have hlab : T.side f m ≠ T.side f₁ k₁ := by
      intro hlab
      rcases T.side_le_two (f, m) (f₁, k₁) (f₂, k₂) hlab hs with h1 | h1 | h1
      · rcases hcase with h2 | h2
        · exact hmk ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)
        · exact hne ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
      · exact hne (congrArg Prod.fst h1)
      · rcases hcase with h2 | h2
        · exact hne ((congrArg Prod.fst h2).symm.trans (congrArg Prod.fst h1))
        · exact hmk ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)
    have h1 : T.faceMap f x ∈ T'.edgeSet (T.side f m) := by
      rw [hedge _ hlab]
      exact T.faceMap_mem_edgeSet hm
    exact Set.disjoint_left.1 (T'.edgeSet_disjoint hlab) h1 hmem
  obtain ⟨x, hx, hmem⟩ := hc₁ (1 / 2) (by norm_num)
  obtain ⟨y, hy, hmem'⟩ := hc₂ (1 / 2) (by norm_num)
  exact ⟨⟨x, key f₁ k₁ rfl (Or.inl rfl) x hx hmem, hmem⟩,
    ⟨y, key f₂ k₂ hs.symm (Or.inr rfl) y hy hmem', hmem'⟩⟩

/-- A diagonal exchange replaces the exchanged edge: the new diagonal is not the old one. -/
theorem edgeSet_ne_of_isDiagonalExchange {T T' : IdealTriangulation S F E} {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hne : f₁ ≠ f₂) :
    T'.edgeSet (T.side f₁ k₁) ≠ T.edgeSet (T.side f₁ k₁) := by
  obtain ⟨⟨x, hx, hmem⟩, -⟩ := exists_pos_of_isDiagonalExchange h hne
  intro heq
  rw [heq] at hmem
  exact T.faceMap_notMem_edgeSet_of_pos hx _ hmem

/-- A diagonal exchange in a square is never the identity: a triangulation is not its own
diagonal exchange at an edge between two different faces. -/
theorem not_isDiagonalExchange_self_of_ne (T : IdealTriangulation S F E) {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂) : ¬ T.IsDiagonalExchange T f₁ k₁ f₂ k₂ :=
  fun h => edgeSet_ne_of_isDiagonalExchange h hne rfl

/-- The convention of the source: at an edge whose two sides belong to the same face the
diagonal exchange is the identity.  `T'` is the exchange of `T` at such an edge exactly when it
has the sides and the edges of `T`. -/
theorem isDiagonalExchange_same_face_iff {T T' : IdealTriangulation S F E} {f : F}
    {k₁ k₂ : Fin 3} :
    T.IsDiagonalExchange T' f k₁ f k₂ ↔
      k₁ ≠ k₂ ∧ T.side f k₁ = T.side f k₂ ∧ T'.side = T.side ∧
        ∀ e, T'.edgeSet e = T.edgeSet e := by
  have hflip : flipSide T.side f k₁ f k₂ = T.side := by
    funext g k
    simp [flipSide]
  constructor
  · rintro ⟨hpair, hs, hside, hother, hsame, -⟩
    refine ⟨fun hk => hpair (by rw [hk]), hs, hside.trans hflip, fun e => ?_⟩
    by_cases he : e = T.side f k₁
    · rw [he]
      exact hsame rfl
    · exact hother e he
  · rintro ⟨hk, hs, hside, hedge⟩
    exact ⟨fun h => hk (congrArg Prod.snd h), hs, hside.trans hflip.symm, fun e _ => hedge e,
      fun _ => hedge _, fun hne => absurd rfl hne⟩

/-- In particular a triangulation is its own diagonal exchange at an edge whose two sides belong
to the same face. -/
theorem isDiagonalExchange_self_of_same_face (T : IdealTriangulation S F E) {f : F}
    {k₁ k₂ : Fin 3} (hk : k₁ ≠ k₂) (hs : T.side f k₁ = T.side f k₂) :
    T.IsDiagonalExchange T f k₁ f k₂ :=
  isDiagonalExchange_same_face_iff.2 ⟨hk, hs, rfl, fun _ => rfl⟩

/-- Diagonal exchanges are carried along homeomorphisms of the surface: if the faces of `T₁` and
`T₁'` are the images under a homeomorphism `g` of the faces of `T` and `T'`, with the same side
labels, and `T'` is a diagonal exchange of `T`, then `T₁'` is a diagonal exchange of `T₁`. -/
theorem isDiagonalExchange_of_homeomorph {S' : Type*} [TopologicalSpace S'] (g : S ≃ₜ S')
    {T T' : IdealTriangulation S F E} {T₁ T₁' : IdealTriangulation S' F E} {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (hs : T₁.side = T.side) (hs' : T₁'.side = T'.side)
    (hm : ∀ f x, T₁.faceMap f x = g (T.faceMap f x))
    (hm' : ∀ f x, T₁'.faceMap f x = g (T'.faceMap f x))
    (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) : T₁.IsDiagonalExchange T₁' f₁ k₁ f₂ k₂ := by
  have hedge : ∀ e, T₁.edgeSet e = g '' T.edgeSet e := by
    intro e
    ext s
    constructor
    · rintro ⟨f, k, x, he, hx, rfl⟩
      exact ⟨T.faceMap f x, ⟨f, k, x, by rw [← hs]; exact he, hx, rfl⟩, (hm f x).symm⟩
    · rintro ⟨_, ⟨f, k, x, he, hx, rfl⟩, rfl⟩
      exact ⟨f, k, x, by rw [hs]; exact he, hx, hm f x⟩
  have hedge' : ∀ e, T₁'.edgeSet e = g '' T'.edgeSet e := by
    intro e
    ext s
    constructor
    · rintro ⟨f, k, x, he, hx, rfl⟩
      exact ⟨T'.faceMap f x, ⟨f, k, x, by rw [← hs']; exact he, hx, rfl⟩, (hm' f x).symm⟩
    · rintro ⟨_, ⟨f, k, x, he, hx, rfl⟩, rfl⟩
      exact ⟨f, k, x, by rw [hs']; exact he, hx, hm' f x⟩
  obtain ⟨hpair, hside, hflip, hother, hsame, hgeo⟩ := h
  refine ⟨hpair, by rw [hs]; exact hside, by rw [hs', hs]; exact hflip, fun e he => ?_,
    fun hf => ?_, fun hne => ?_⟩
  · rw [hs] at he
    rw [hedge', hedge, hother e he]
  · rw [hs, hedge', hedge, hsame hf]
  · obtain ⟨hsub, hc₁, hc₂⟩ := hgeo hne
    refine ⟨?_, fun ε hε => ?_, fun ε hε => ?_⟩
    · rw [hs, hedge']
      rintro _ ⟨s, hs0, rfl⟩
      rcases hsub hs0 with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨x, hm f₁ x⟩
      · exact Or.inr ⟨x, hm f₂ x⟩
    · obtain ⟨x, hx, hmem⟩ := hc₁ ε hε
      refine ⟨x, hx, ?_⟩
      rw [hs, hedge', hm]
      exact ⟨_, hmem, rfl⟩
    · obtain ⟨x, hx, hmem⟩ := hc₂ ε hε
      refine ⟨x, hx, ?_⟩
      rw [hs, hedge', hm]
      exact ⟨_, hmem, rfl⟩

/-- The reindexing relation.  Renaming the edges of two triangulations through the same bijection
`σ` of labels does not change whether the second is a diagonal exchange of the first, and the
exchanged edge `i` of the first becomes the edge `σ i`: the exchange at the edge `σ i` of the
re-indexed triangulation is the re-indexed exchange at the edge `i`. -/
theorem isDiagonalExchange_relabel_iff {E' : Type*} (σ : E ≃ E')
    {T T' : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3} :
    (T.relabel σ).side f₁ k₁ = σ (T.side f₁ k₁) ∧
      ((T.relabel σ).IsDiagonalExchange (T'.relabel σ) f₁ k₁ f₂ k₂ ↔
        T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) := by
  have hflip : flipSide (T.relabel σ).side f₁ k₁ f₂ k₂ =
      fun f k => σ (flipSide T.side f₁ k₁ f₂ k₂ f k) := by
    funext f k
    simp only [flipSide, relabel_side]
    split_ifs <;> rfl
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨hpair, hs, hside, hother, hsame, hgeo⟩
    refine ⟨hpair, σ.injective hs, ?_, fun e he => ?_, fun hf => ?_, fun hne => ?_⟩
    · funext f k
      apply σ.injective
      have h1 := congrFun (congrFun hside f) k
      rw [hflip] at h1
      exact h1
    · have h1 := hother (σ e) fun h => he (σ.injective h)
      rwa [relabel_edgeSet, relabel_edgeSet] at h1
    · have h1 := hsame hf
      rwa [relabel_side, relabel_edgeSet, relabel_edgeSet] at h1
    · obtain ⟨hsub, hc₁, hc₂⟩ := hgeo hne
      rw [relabel_side, relabel_edgeSet] at hsub hc₁ hc₂
      exact ⟨hsub, hc₁, hc₂⟩
  · rintro ⟨hpair, hs, hside, hother, hsame, hgeo⟩
    refine ⟨hpair, congrArg σ hs, ?_, fun e he => ?_, fun hf => ?_, fun hne => ?_⟩
    · rw [hflip, ← hside]
      rfl
    · obtain ⟨e, rfl⟩ := σ.surjective e
      rw [relabel_edgeSet, relabel_edgeSet]
      exact hother e fun h => he (congrArg σ h)
    · rw [relabel_side, relabel_edgeSet, relabel_edgeSet]
      exact hsame hf
    · rw [relabel_side, relabel_edgeSet]
      exact hgeo hne

omit [DecidableEq F] in
/-- A corner of a face whose two sides are glued to each other is an ideal vertex by itself: no
other corner is identified with it. -/
theorem eq_of_vertex_eq_of_side_eq (T : IdealTriangulation S F E) {f : F} {k : Fin 3}
    (hs : T.side f k = T.side f (k + 1)) {g : F} {l : Fin 3}
    (h : T.vertex g l = T.vertex f (k + 1)) : (g, l) = (f, k + 1) := by
  have hk : ∀ a : Fin 3, a + 1 + 2 = a := by decide
  have hk' : ∀ a b : Fin 3, a + 2 = b → a = b + 1 := by decide
  have hk'' : ∀ a : Fin 3, a ≠ a + 1 := by decide
  have hne : ((f, k) : F × Fin 3) ≠ (f, k + 1) := fun h => hk'' k (congrArg Prod.snd h)
  -- the only two sides on the edge are the sides `k` and `k + 1` of `f`
  have hside : ∀ p : F × Fin 3, T.side p.1 p.2 = T.side f k → p = (f, k) ∨ p = (f, k + 1) := by
    intro p hp
    rcases T.side_le_two p (f, k) (f, k + 1) hp hs with h1 | h1 | h1
    · exact Or.inl h1
    · exact absurd h1 hne
    · exact Or.inr h1
  have key : ∀ a b : F × Fin 3, CornerGlued T.side a b → (a = (f, k + 1)) = (b = (f, k + 1)) := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨hab, hlab⟩
    refine propext ⟨fun ha => ?_, fun hb => ?_⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
      rcases hside (b₁, b₂ + 2) (hlab.symm.trans hs.symm) with h1 | h1
      · obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
        rw [hk' _ _ h2]
      · exact absurd h1.symm hab
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
      rw [hk] at hab hlab
      rcases hside (a₁, a₂) hlab with h1 | h1
      · exact absurd h1 hab
      · exact h1
  have h1 : Quot.lift (fun a : F × Fin 3 => a = (f, k + 1)) key (T.vertex g l) =
      Quot.lift (fun a : F × Fin 3 => a = (f, k + 1)) key (T.vertex f (k + 1)) := by rw [h]
  exact h1.mpr rfl

/-- The criterion of the source for the convention.  The two sides of the exchanged edge belong
to the same face exactly when this edge is the only edge leading to some ideal vertex, a
puncture of the surface: every side of a face with an end at that vertex lies on the edge. -/
theorem eq_iff_exists_vertex_of_isDiagonalExchange {T T' : IdealTriangulation S F E} {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) :
    f₁ = f₂ ↔ ∃ v : T.Vertex, ∀ f k, (T.vertex f k = v ∨ T.vertex f (k + 1) = v) →
      T.side f k = T.side f₁ k₁ := by
  obtain ⟨hpair, hs, -⟩ := h
  have hk : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
  have hk1 : ∀ a b : Fin 3, a + 1 = b + 1 → a = b := by decide
  constructor
  · rintro rfl
    have hne : k₁ ≠ k₂ := fun h => hpair (by rw [h])
    -- the two sides are the sides `k` and `k + 1` of the face, for some `k`
    obtain ⟨k, hkk, hi⟩ : ∃ k, T.side f₁ k = T.side f₁ (k + 1) ∧ T.side f₁ k = T.side f₁ k₁ := by
      rcases hk k₁ k₂ hne with rfl | rfl
      · exact ⟨k₁, hs, rfl⟩
      · exact ⟨k₂, hs.symm, hs.symm⟩
    refine ⟨T.vertex f₁ (k + 1), fun f l hv => ?_⟩
    rcases hv with hv | hv
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_vertex_eq_of_side_eq T hkk hv)
      rw [← hkk, hi]
    · obtain ⟨rfl, h2⟩ := Prod.mk.inj (eq_of_vertex_eq_of_side_eq T hkk hv)
      rw [hk1 _ _ h2, hi]
  · rintro ⟨v, hv⟩
    obtain ⟨⟨g, l⟩, rfl⟩ := Quot.exists_rep v
    have hl : ∀ a : Fin 3, a + 2 + 1 = a := by decide
    have hl' : ∀ a : Fin 3, a ≠ a + 2 := by decide
    have h1 : T.side g l = T.side f₁ k₁ := hv g l (Or.inl rfl)
    have h2 : T.side g (l + 2) = T.side f₁ k₁ := hv g (l + 2) (Or.inr (by rw [hl]; rfl))
    have hne : ((g, l) : F × Fin 3) ≠ (g, l + 2) := fun h => hl' l (congrArg Prod.snd h)
    have key : ∀ p : F × Fin 3, T.side p.1 p.2 = T.side f₁ k₁ → p.1 = g := by
      intro p hp
      rcases T.side_le_two (g, l) (g, l + 2) p (h1.trans h2.symm) (h2.trans hp.symm) with
        h3 | h3 | h3
      · exact absurd h3 hne
      · exact (congrArg Prod.fst h3).symm
      · exact (congrArg Prod.fst h3).symm
    exact (key (f₁, k₁) rfl).trans (key (f₂, k₂) hs.symm).symm

/-- Two diagonal exchanges in a row at the same edge, between two different faces, restore
everything but the position of the diagonal inside the square.  The other edges are the same
subsets of the surface, the boundary edges are the same, and the two faces of the square have
their old sides again with the names of the two faces interchanged: read from the diagonal, the
first face has the sides of the old second face and the second face those of the old first
face. -/
theorem isDiagonalExchange_twice {T T' T'' : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (h' : T'.IsDiagonalExchange T'' f₁ k₁ f₂ k₂)
    (hne : f₁ ≠ f₂) :
    (∀ e, e ≠ T.side f₁ k₁ → T''.edgeSet e = T.edgeSet e) ∧
      (∀ e, T''.IsBoundaryEdge e ↔ T.IsBoundaryEdge e) ∧
      (T''.side f₁ k₁ = T.side f₂ k₂ ∧ T''.side f₁ (k₁ + 1) = T.side f₂ (k₂ + 1) ∧
        T''.side f₁ (k₁ + 2) = T.side f₂ (k₂ + 2)) ∧
      (T''.side f₂ k₂ = T.side f₁ k₁ ∧ T''.side f₂ (k₂ + 1) = T.side f₁ (k₁ + 1) ∧
        T''.side f₂ (k₂ + 2) = T.side f₁ (k₁ + 2)) ∧
      ∀ f, f ≠ f₁ → f ≠ f₂ → T''.side f = T.side f := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := side_of_isDiagonalExchange h hne
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := side_of_isDiagonalExchange h' hne
  refine ⟨fun e he => ?_, fun e => ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun f h1 h2 => ?_⟩
  · rw [h'.2.2.2.1 e (by rw [a1]; exact he), h.2.2.2.1 e he]
  · rw [isBoundaryEdge_iff_of_isDiagonalExchange h', isBoundaryEdge_iff_of_isDiagonalExchange h]
  · rw [b1, a1, h.2.1]
  · rw [b2, a3]
  · rw [b3, a5]
  · rw [b4, a1]
  · rw [b5, a6]
  · rw [b6, a2]
  · rw [b7 f h1 h2, a7 f h1 h2]

/-- Diagonal exchanges exist, and the reflexivity relation holds for them.  An ideal triangulation
has a diagonal exchange at every edge which is a side of two different faces, whatever the
identifications between the other sides of the square that the two faces form; and this exchange
has a diagonal exchange at the same edge with the edges of the first triangulation, which is
therefore isotopic to it for the identity bijection of labels. -/
theorem exists_isDiagonalExchange (T : IdealTriangulation S F E) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hf : f₁ ≠ f₂) (hs : T.side f₁ k₁ = T.side f₂ k₂) :
    ∃ T' T'' : IdealTriangulation S F E, T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ ∧
      T'.IsDiagonalExchange T'' f₁ k₁ f₂ k₂ ∧ (∀ e, T''.edgeSet e = T.edgeSet e) ∧
      T''.IsIsotopic T (Equiv.refl E) :=
  ⟨T.diagonalExchange hf hs,
    (T.diagonalExchange hf hs).diagonalExchange hf (DiagonalExchange.flipSide_diag hf hs),
    T.isDiagonalExchange_diagonalExchange hf hs,
    (T.diagonalExchange hf hs).isDiagonalExchange_diagonalExchange hf _,
    T.diagonalExchange_diagonalExchange_edgeSet hf hs,
    ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => by
      rw [T.diagonalExchange_diagonalExchange_edgeSet hf hs]
      simp⟩⟩

/-- The new diagonal can be taken straight.  In every ideal triangulation, at every edge between
two different faces, there is a diagonal exchange whose new edge is the union of the two medians
which join the midpoint of the old diagonal to the opposite vertex of each of the two faces. -/
theorem exists_isDiagonalExchange_medians (T : IdealTriangulation S F E) {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂) (hs : T.side f₁ k₁ = T.side f₂ k₂) :
    ∃ T' : IdealTriangulation S F E, T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ ∧
      T'.edgeSet (T.side f₁ k₁) = {s | ∃ x : idealTriangle,
        ((x : Fin 3 → ℝ) k₁ = (x : Fin 3 → ℝ) (k₁ + 1) ∧ T.faceMap f₁ x = s) ∨
        ((x : Fin 3 → ℝ) k₂ = (x : Fin 3 → ℝ) (k₂ + 1) ∧ T.faceMap f₂ x = s)} :=
  ⟨T.diagonalExchange hf hs, T.isDiagonalExchange_diagonalExchange hf hs,
    T.diagonalExchange_edgeSet hf hs⟩

/-- The diagonal exchange is defined at every interior edge: an ideal triangulation has a
diagonal exchange at every edge with two sides, in two different faces or in the same face. -/
theorem exists_isDiagonalExchange_of_side_eq (T : IdealTriangulation S F E) {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (hne : (f₁, k₁) ≠ (f₂, k₂)) (hs : T.side f₁ k₁ = T.side f₂ k₂) :
    ∃ T' : IdealTriangulation S F E, T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ := by
  by_cases hf : f₁ = f₂
  · subst hf
    exact ⟨T, isDiagonalExchange_self_of_same_face T (fun h => hne (by rw [h])) hs⟩
  · obtain ⟨T', -, h, -⟩ := exists_isDiagonalExchange T hf hs
    exact ⟨T', h⟩

/-- The two new faces fill the square.  After a diagonal exchange between two different faces,
the two faces of the new triangulation along the new diagonal cover exactly the square formed by
the two old faces: the new diagonal cuts the square into the two new triangles. -/
theorem faceSet_union_of_isDiagonalExchange {T T' : IdealTriangulation S F E} {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hne : f₁ ≠ f₂) :
    T'.faceSet f₁ ∪ T'.faceSet f₂ = T.faceSet f₁ ∪ T.faceSet f₂ := by
  have h1 := h.inSquare hne
  rw [← SquareChart.range_chart hne h.2.1, ← SquareChart.range_chart hne h1.2.1]
  exact h1.range_eq hne h.2.1

/-- The diagonal exchange is well defined up to isotopy.  Two ideal triangulations obtained from
the same triangulation by the diagonal exchange at the same edge are isotopic, the edges
corresponding through the identity of labels: an isotopy of the surface, which moves nothing
outside the square of the two faces, carries the new diagonal of the one onto the new diagonal
of the other and every other edge onto itself.  So the conditions of the definition (an arc in
the square which runs into its two corners off the old diagonal) leave no choice but the
position of the arc inside its isotopy class. -/
theorem isIsotopic_of_isDiagonalExchange {T T' T'' : IdealTriangulation S F E} {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (h' : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (h'' : T.IsDiagonalExchange T'' f₁ k₁ f₂ k₂) : T'.IsIsotopic T'' (Equiv.refl E) :=
  h'.isIsotopic h''

/-- Every diagonal exchange between two different faces is, up to isotopy, the straight one:
the triangulation whose new edge is the union of the two medians which join the midpoint of the
old diagonal to the opposite vertices of the two faces is a diagonal exchange, and it is isotopic
to any other diagonal exchange at the same edge. -/
theorem isIsotopic_medians_of_isDiagonalExchange {T T' : IdealTriangulation S F E} {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hne : f₁ ≠ f₂) :
    ∃ T₀ : IdealTriangulation S F E, T.IsDiagonalExchange T₀ f₁ k₁ f₂ k₂ ∧
      T₀.edgeSet (T.side f₁ k₁) = {s | ∃ x : idealTriangle,
        ((x : Fin 3 → ℝ) k₁ = (x : Fin 3 → ℝ) (k₁ + 1) ∧ T.faceMap f₁ x = s) ∨
        ((x : Fin 3 → ℝ) k₂ = (x : Fin 3 → ℝ) (k₂ + 1) ∧ T.faceMap f₂ x = s)} ∧
      T₀.IsIsotopic T' (Equiv.refl E) :=
  ⟨T.diagonalExchange hne h.2.1, T.isDiagonalExchange_diagonalExchange hne h.2.1,
    T.diagonalExchange_edgeSet hne h.2.1,
    (T.isDiagonalExchange_diagonalExchange hne h.2.1).isIsotopic h⟩

/-- The diagonal exchange is an involution up to isotopy.  If `T'` is obtained from `T` by the
diagonal exchange at an edge and `T''` from `T'` by the diagonal exchange at the same edge, then
`T''` is isotopic to `T`, the edges corresponding through the identity of labels, whichever
representatives `T'` and `T''` are taken.  (The two faces of the square are interchanged, see
`isDiagonalExchange_twice`; an isotopy of triangulations does not compare the indexing of the
faces.) -/
theorem isIsotopic_of_isDiagonalExchange_twice {T T' T'' : IdealTriangulation S F E} {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (h' : T'.IsDiagonalExchange T'' f₁ k₁ f₂ k₂) : T.IsIsotopic T'' (Equiv.refl E) :=
  h.isIsotopic_twice h'

/-- The diagonal exchange depends on a triangulation only through its edges, not through the
parametrisation of its faces.  If two ideal triangulations have the same side labels and the same
edges, as subsets of the surface, then a diagonal exchange of the first and a diagonal exchange
of the second at the same edge are isotopic, the edges corresponding through the identity of
labels.  (The definition measures the approach to a corner in the barycentric coordinates of the
faces; another parametrisation of the same faces leads to the same isotopy class.) -/
theorem isIsotopic_of_isDiagonalExchange_of_edgeSet_eq {T₁ T₂ T₁' T₂' : IdealTriangulation S F E}
    {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hs : T₂.side = T₁.side) (he : ∀ e, T₂.edgeSet e = T₁.edgeSet e)
    (h₁ : T₁.IsDiagonalExchange T₁' f₁ k₁ f₂ k₂) (h₂ : T₂.IsDiagonalExchange T₂' f₁ k₁ f₂ k₂) :
    T₁'.IsIsotopic T₂' (Equiv.refl E) :=
  h₁.isIsotopic_of_edgeSet_eq hs he h₂

/-- The diagonal exchange is compatible with isotopy and with the renaming of the edges, so it
is well defined on isotopy classes.  Let `T₁` and `T₂` be isotopic, the edge `e` of `T₁`
corresponding to the edge `σ e` of `T₂`, and let every face have the corresponding side labels in
both.  Then a diagonal exchange of `T₁` and a diagonal exchange of `T₂` at the corresponding edge
are isotopic, for the same bijection `σ` of labels. -/
theorem isIsotopic_of_isDiagonalExchange_of_isIsotopic {E' : Type*}
    {T₁ T₁' : IdealTriangulation S F E} {T₂ T₂' : IdealTriangulation S F E'} {σ : E ≃ E'}
    {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hs : ∀ f k, T₂.side f k = σ (T₁.side f k))
    (hiso : T₁.IsIsotopic T₂ σ) (h₁ : T₁.IsDiagonalExchange T₁' f₁ k₁ f₂ k₂)
    (h₂ : T₂.IsDiagonalExchange T₂' f₁ k₁ f₂ k₂) : T₁'.IsIsotopic T₂' σ := by
  obtain ⟨g, hg, hge⟩ := hiso
  -- the first triangulation and its exchange, with the edges renamed, carried along the isotopy
  have hU : ((T₁.relabel σ).congr g).IsDiagonalExchange ((T₁'.relabel σ).congr g) f₁ k₁ f₂ k₂ :=
    isDiagonalExchange_of_homeomorph g (T := T₁.relabel σ) (T' := T₁'.relabel σ) rfl rfl
      (fun _ _ => rfl) (fun _ _ => rfl) ((isDiagonalExchange_relabel_iff σ).2.2 h₁)
  have hside : T₂.side = ((T₁.relabel σ).congr g).side := by
    funext f k
    exact hs f k
  have hedge : ∀ e, T₂.edgeSet e = ((T₁.relabel σ).congr g).edgeSet e := by
    intro e
    obtain ⟨e, rfl⟩ := σ.surjective e
    rw [congr_edgeSet, relabel_edgeSet, hge]
  have h1 : ((T₁'.relabel σ).congr g).IsIsotopic T₂' (Equiv.refl E') :=
    hU.isIsotopic_of_edgeSet_eq hside hedge h₂
  have h2 : T₁'.IsIsotopic ((T₁'.relabel σ).congr g) σ :=
    ⟨g, hg, fun e => by rw [congr_edgeSet, relabel_edgeSet]⟩
  exact isIsotopic_trans h2 h1

end Exchange

/-- The single triangle admits no diagonal exchange: all its edges are boundary edges. -/
theorem not_isDiagonalExchange_triangle (T' : IdealTriangulation idealTriangle Unit (Fin 3))
    (k l : Fin 3) : ¬ triangle.IsDiagonalExchange T' () k () l :=
  fun h => h.1 (Prod.ext rfl h.2.1)

/-- The square cut by a diagonal is not a diagonal exchange of itself: an exchange changes the
sides of the two faces. -/
theorem not_isDiagonalExchange_square_self : ¬ square.IsDiagonalExchange square 0 2 1 0 := by
  intro h
  have h1 := (side_of_isDiagonalExchange h (by decide)).2.1
  exact absurd h1 (by decide)

/-- A real diagonal exchange: the square cut by the diagonal from `(0, 0)` to `(1, 1)` becomes
the square cut by the diagonal from `(1, 0)` to `(0, 1)`, by the exchange at the diagonal, which
is the side `2` of the face `0` and the side `0` of the face `1`.  The new faces have the sides
right, top, diagonal and diagonal, left, bottom. -/
theorem isDiagonalExchange_square :
    square.IsDiagonalExchange squareFlip 0 2 1 0 ∧ squareFlip.side = ![![2, 3, 0], ![0, 4, 1]] ∧
      square.edgeSet 0 = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
        ((p : unitInterval × unitInterval).1 : ℝ) = ((p : unitInterval × unitInterval).2 : ℝ)} ∧
      squareFlip.edgeSet 0 = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
        ((p : unitInterval × unitInterval).1 : ℝ) + ((p : unitInterval × unitInterval).2 : ℝ) =
          1} := by
  -- a point of the face with two equal coordinates `t` and the third one `1 - 2 t`
  have hpt : ∀ (j : Fin 3) (ε : ℝ), 0 < ε → ∃ x : idealTriangle,
      1 - ε < (x : Fin 3 → ℝ) j ∧ (x : Fin 3 → ℝ) (j + 1) = (x : Fin 3 → ℝ) (j + 2) := by
    intro j ε hε
    have ht0 : 0 < min (ε / 3) (1 / 3) := lt_min (by positivity) (by norm_num)
    have ht1 : min (ε / 3) (1 / 3) ≤ 1 / 3 := min_le_right _ _
    have ht2 : min (ε / 3) (1 / 3) ≤ ε / 3 := min_le_left _ _
    refine ⟨⟨fun i => if i = j then 1 - 2 * min (ε / 3) (1 / 3) else min (ε / 3) (1 / 3), ?_⟩,
      ?_, ?_⟩
    · rw [mem_idealTriangle_iff]
      refine ⟨fun i => ?_, ?_, fun i => ?_⟩
      · split_ifs <;> linarith
      · fin_cases j <;> simp <;> ring
      · split_ifs <;> linarith
    · simp only [if_true]
      linarith
    · have h1 : j + 1 ≠ j := by fin_cases j <;> decide
      have h2 : j + 2 ≠ j := by fin_cases j <;> decide
      simp only [if_neg h1, if_neg h2]
  refine ⟨⟨by decide, rfl, ?_, fun e he => ?_, fun hf => absurd hf (by decide),
    fun _ => ⟨fun p _ => ?_, fun ε hε => ?_, fun ε hε => ?_⟩⟩,
    squareFlip_side, square_edgeSet 0, squareFlip_edgeSet 0⟩
  · rw [squareFlip_side]
    funext f k
    revert f k
    decide
  · rw [squareFlip_edgeSet, square_edgeSet]
    have he' : e ≠ 0 := he
    fin_cases e
    · exact absurd rfl he'
    all_goals rfl
  · have h := Set.mem_univ p
    rw [← iUnion_faceSet square, Set.mem_iUnion] at h
    obtain ⟨f, hf⟩ := h
    fin_cases f
    · exact Or.inl hf
    · exact Or.inr hf
  · -- the new diagonal runs into the corner `(1, 0)`, the vertex `1` of the face `0`
    obtain ⟨x, hx, hx'⟩ := hpt 1 ε hε
    refine ⟨x, hx, ?_⟩
    have hc := square_faceMap_coords x
    have hsum := idealTriangle_sum x.2 0
    have h20 : (x : Fin 3 → ℝ) 2 = (x : Fin 3 → ℝ) 0 := hx'
    change square.faceMap 0 x ∈ squareFlip.edgeSet 0
    rw [squareFlip_edgeSet]
    change ((square.faceMap 0 x : unitInterval × unitInterval).1 : ℝ) +
      ((square.faceMap 0 x : unitInterval × unitInterval).2 : ℝ) = 1
    rw [hc.1, hc.2.1]
    have hsum' : (x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 := hsum
    linarith
  · -- and into the corner `(0, 1)`, the vertex `2` of the face `1`
    obtain ⟨x, hx, hx'⟩ := hpt 2 ε hε
    refine ⟨x, hx, ?_⟩
    have hc := square_faceMap_coords x
    have hsum := idealTriangle_sum x.2 0
    have h01 : (x : Fin 3 → ℝ) 0 = (x : Fin 3 → ℝ) 1 := hx'
    change square.faceMap 1 x ∈ squareFlip.edgeSet 0
    rw [squareFlip_edgeSet]
    change ((square.faceMap 1 x : unitInterval × unitInterval).1 : ℝ) +
      ((square.faceMap 1 x : unitInterval × unitInterval).2 : ℝ) = 1
    rw [hc.2.2.1, hc.2.2.2]
    have hsum' : (x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 := hsum
    linarith

/-- The reflexivity relation on the square.  The diagonal exchange of the square cut by the
diagonal from `(1, 0)` to `(0, 1)`, at this diagonal, is the square cut by the first diagonal
again, with its two faces interchanged.  So exchanging twice gives a triangulation with the five
edges of the first one, which is isotopic to it for the identity bijection of labels. -/
theorem isDiagonalExchange_squareFlip :
    squareFlip.IsDiagonalExchange squareHalfTurn 0 2 1 0 ∧
      (∀ e, squareHalfTurn.edgeSet e = square.edgeSet e) ∧
      squareHalfTurn.IsIsotopic square (Equiv.refl _) ∧
      squareHalfTurn.side = ![![3, 4, 0], ![0, 1, 2]] := by
  refine ⟨?_, squareHalfTurn_edgeSet,
    ⟨Homeomorph.refl _, Homeomorph.IsotopicB.refl _, fun e => ?_⟩, squareHalfTurn_side⟩
  · exact isDiagonalExchange_of_homeomorph squareRot (T := square.relabel squareFlipLabel)
      (T' := squareFlip.relabel squareFlipLabel) (T₁ := squareFlip) (T₁' := squareHalfTurn)
      rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      ((isDiagonalExchange_relabel_iff squareFlipLabel).2.2 isDiagonalExchange_square.1)
  · rw [squareHalfTurn_edgeSet]
    simp

/-- The same diagonal exchange in the space glued from two triangles: with the side labels
`1, 2, 0` and `0, 3, 4`, the two triangles are glued along the edge `0` into a square.  The
triangulation of this space by its two triangles has a diagonal exchange at the edge `0`, and the
new diagonal can be taken straight: the union of the two medians that join the midpoint of the
old diagonal to the opposite vertex of each triangle. -/
theorem exists_isDiagonalExchange_glued (side : Fin 2 → Fin 3 → Fin 5)
    (hside : side = ![![1, 2, 0], ![0, 3, 4]]) :
    ∃ T T' : IdealTriangulation (IdealRealization side) (Fin 2) (Fin 5),
      T.side = side ∧ (∀ f x, T.faceMap f x = IdealRealization.mk side f x) ∧
      T.IsDiagonalExchange T' 0 2 1 0 ∧
      T'.edgeSet 0 = {s | ∃ x : idealTriangle,
        ((x : Fin 3 → ℝ) 2 = (x : Fin 3 → ℝ) 0 ∧ s = IdealRealization.mk side 0 x) ∨
        ((x : Fin 3 → ℝ) 0 = (x : Fin 3 → ℝ) 1 ∧ s = IdealRealization.mk side 1 x)} := by
  subst hside
  let g : (squareCornersᶜ : Set (unitInterval × unitInterval)) ≃ₜ
      IdealRealization (![![1, 2, 0], ![0, 3, 4]] : Fin 2 → Fin 3 → Fin 5) :=
    square.toHomeomorph.symm
  have hg : ∀ f x, g (square.faceMap f x) = IdealRealization.mk ![![1, 2, 0], ![0, 3, 4]] f x :=
    fun f x => square.toHomeomorph.symm_apply_apply _
  refine ⟨square.congr g, squareFlip.congr g, rfl, fun f x => hg f x, ?_, ?_⟩
  · exact isDiagonalExchange_of_homeomorph g rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      isDiagonalExchange_square.1
  · rw [congr_edgeSet, squareFlip_edgeSet]
    ext s
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨f, x, rfl⟩ := square.exists_faceMap_eq p
      have hc := square_faceMap_coords x
      have hsum : (x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 :=
        idealTriangle_sum x.2 0
      refine ⟨x, ?_⟩
      fin_cases f
      · left
        have hp' : ((square.faceMap 0 x : unitInterval × unitInterval).1 : ℝ) +
            ((square.faceMap 0 x : unitInterval × unitInterval).2 : ℝ) = 1 := hp
        rw [hc.1, hc.2.1] at hp'
        exact ⟨by linarith, hg 0 x⟩
      · right
        have hp' : ((square.faceMap 1 x : unitInterval × unitInterval).1 : ℝ) +
            ((square.faceMap 1 x : unitInterval × unitInterval).2 : ℝ) = 1 := hp
        rw [hc.2.2.1, hc.2.2.2] at hp'
        exact ⟨by linarith, hg 1 x⟩
    · rintro ⟨x, ⟨hx, rfl⟩ | ⟨hx, rfl⟩⟩
      · have hc := square_faceMap_coords x
        have hsum : (x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 :=
          idealTriangle_sum x.2 0
        refine ⟨square.faceMap 0 x, ?_, hg 0 x⟩
        change ((square.faceMap 0 x : unitInterval × unitInterval).1 : ℝ) +
            ((square.faceMap 0 x : unitInterval × unitInterval).2 : ℝ) = 1
        rw [hc.1, hc.2.1]
        linarith
      · have hc := square_faceMap_coords x
        have hsum : (x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 :=
          idealTriangle_sum x.2 0
        refine ⟨square.faceMap 1 x, ?_, hg 1 x⟩
        change ((square.faceMap 1 x : unitInterval × unitInterval).1 : ℝ) +
            ((square.faceMap 1 x : unitInterval × unitInterval).2 : ℝ) = 1
        rw [hc.2.2.1, hc.2.2.2]
        linarith

/-- A real case of the convention.  One triangle whose sides `0` and `1` are glued to each other
is a face folded around a puncture, inside a disc bounded by the side `2`.  The triangulation of
the glued space by this triangle is its own diagonal exchange at the folded edge, and every
diagonal exchange of it at that edge has its sides and its edges. -/
theorem exists_isDiagonalExchange_folded :
    ∃ (S : Type) (_ : TopologicalSpace S) (T : IdealTriangulation S Unit (Fin 2)),
      (T.side = fun _ => ![0, 0, 1]) ∧ T.IsDiagonalExchange T () 0 () 1 ∧
      ∀ T' : IdealTriangulation S Unit (Fin 2), T.IsDiagonalExchange T' () 0 () 1 →
        T'.side = T.side ∧ ∀ e, T'.edgeSet e = T.edgeSet e := by
  refine ⟨IdealRealization fun (_ : Unit) => (![0, 0, 1] : Fin 3 → Fin 2), inferInstance,
    ofSide _ (by decide) (by unfold SideLeTwo; decide), rfl, ?_, fun T' h => ?_⟩
  · exact isDiagonalExchange_self_of_same_face _ (by decide) rfl
  · exact (isDiagonalExchange_same_face_iff.1 h).2.2

/-- A real diagonal exchange in a square whose sides are identified.  The once-punctured torus
is glued from two triangles whose sides carry the same labels `0, 1, 2`: the two triangles form
a square with diagonal `0` whose opposite sides are glued.  The triangulation by these two
triangles has a diagonal exchange at the edge `0`; the new triangles have the sides `0, 2, 1`,
the edge `0` has been replaced by another arc and the edges `1` and `2` have not moved. -/
theorem exists_isDiagonalExchange_puncturedTorus :
    ∃ T T' : IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3),
      (T.side = fun _ k => k) ∧ T.IsDiagonalExchange T' 0 0 1 0 ∧
        (T'.side = fun _ => ![0, 2, 1]) ∧ T'.edgeSet 0 ≠ T.edgeSet 0 ∧
        ∀ e, e ≠ 0 → T'.edgeSet e = T.edgeSet e := by
  let T : IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3) :=
    ofSide (fun _ k => k) (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)
  obtain ⟨T', -, h, -⟩ := exists_isDiagonalExchange T (f₁ := 0) (f₂ := 1) (k₁ := 0) (k₂ := 0)
    (by decide) rfl
  refine ⟨T, T', rfl, h, ?_, edgeSet_ne_of_isDiagonalExchange h (by decide), h.2.2.2.1⟩
  rw [h.2.2.1]
  funext f k
  change flipSide (fun (_ : Fin 2) (k : Fin 3) => k) 0 0 1 0 f k = _
  revert f k
  decide

/-- A triangulation which has the side labels of a diagonal exchange and the right edges outside
the square need not be one.  In the once-punctured torus, glued from two triangles whose sides
carry the same labels `0, 1, 2`, the mirror image of the triangulation by these two triangles
has the side labels of the diagonal exchange at the edge `0` and the same three edges; it is not
a diagonal exchange, since no edge has been replaced. -/
theorem exists_not_isDiagonalExchange_torus :
    ∃ T T' : IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3),
      T.side 0 0 = T.side 1 0 ∧ T'.side = flipSide T.side 0 0 1 0 ∧
        (∀ e, T'.edgeSet e = T.edgeSet e) ∧ ¬ T.IsDiagonalExchange T' 0 0 1 0 := by
  let T : IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3) :=
    ofSide (fun _ k => k) (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)
  refine ⟨T, T.mirrored, rfl, ?_, T.mirrored_edgeSet, fun h => ?_⟩
  · funext f k
    change -k = flipSide (fun (_ : Fin 2) (k : Fin 3) => k) 0 0 1 0 f k
    revert f k
    decide
  · exact edgeSet_ne_of_isDiagonalExchange h (by decide) (T.mirrored_edgeSet _)

/-- The square cut by one diagonal and the square cut by the other diagonal, with the same
labels on the four sides, are not isotopic for the identity bijection of labels: no homeomorphism
of the square minus its corners carries each edge of the first onto the edge with the same label
of the second. -/
theorem not_isIsotopic_square_squareFlip :
    (¬ ∃ h : (squareCornersᶜ : Set (unitInterval × unitInterval)) ≃ₜ
        (squareCornersᶜ : Set (unitInterval × unitInterval)),
      ∀ e, h '' square.edgeSet e = squareFlip.edgeSet e) ∧
    ¬ square.IsIsotopic squareFlip (Equiv.refl _) := by
  have main : ¬ ∃ h : (squareCornersᶜ : Set (unitInterval × unitInterval)) ≃ₜ
        (squareCornersᶜ : Set (unitInterval × unitInterval)),
      ∀ e, h '' square.edgeSet e = squareFlip.edgeSet e := by
    rintro ⟨h, he⟩
    -- a path from the bottom to the right side which avoids the diagonal
    have hmem : ∀ t : unitInterval, ((1 + (t : ℝ)) / 2 ∈ unitInterval) ∧
        ((t : ℝ) / 2 ∈ unitInterval) := by
      intro t
      obtain ⟨h0, h1⟩ := t.2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hnc : ∀ t : unitInterval,
        ((⟨(1 + (t : ℝ)) / 2, (hmem t).1⟩, ⟨(t : ℝ) / 2, (hmem t).2⟩) :
          unitInterval × unitInterval) ∈ squareCornersᶜ := by
      intro t
      obtain ⟨h0, h1⟩ := t.2
      rintro ⟨h3 | h3, h4 | h4⟩
      · change (1 + (t : ℝ)) / 2 = 0 at h3
        linarith
      · change (1 + (t : ℝ)) / 2 = 0 at h3
        linarith
      · change (1 + (t : ℝ)) / 2 = 1 at h3
        change (t : ℝ) / 2 = 0 at h4
        linarith
      · change (t : ℝ) / 2 = 1 at h4
        linarith
    let γ : unitInterval → (squareCornersᶜ : Set (unitInterval × unitInterval)) := fun t =>
      ⟨(⟨(1 + (t : ℝ)) / 2, (hmem t).1⟩, ⟨(t : ℝ) / 2, (hmem t).2⟩), hnc t⟩
    have hγ : Continuous γ := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact Continuous.subtype_mk (by fun_prop) _
      · exact Continuous.subtype_mk (by fun_prop) _
    let φ : (squareCornersᶜ : Set (unitInterval × unitInterval)) → ℝ := fun p =>
      ((p : unitInterval × unitInterval).1 : ℝ) + ((p : unitInterval × unitInterval).2 : ℝ) - 1
    have hφ : Continuous φ := by
      fun_prop
    have hcont : Continuous fun t => φ (h (γ t)) := hφ.comp (h.continuous.comp hγ)
    -- the start lies on the bottom, the end on the right side
    have h0 : φ (h (γ 0)) < 0 := by
      have hm : h (γ 0) ∈ squareFlip.edgeSet 1 := by
        rw [← he 1]
        refine Set.mem_image_of_mem h ?_
        rw [square_edgeSet]
        change ((0 : unitInterval) : ℝ) / 2 = 0
        simp
      rw [squareFlip_edgeSet] at hm
      have hv : (((h (γ 0)) : unitInterval × unitInterval).2 : ℝ) = 0 := hm
      have hu1 := ((h (γ 0)) : unitInterval × unitInterval).1.2.2
      have hne : (((h (γ 0)) : unitInterval × unitInterval).1 : ℝ) ≠ 1 := fun h1 =>
        (h (γ 0)).2 ⟨Or.inr h1, Or.inl hv⟩
      change (((h (γ 0)) : unitInterval × unitInterval).1 : ℝ) +
        (((h (γ 0)) : unitInterval × unitInterval).2 : ℝ) - 1 < 0
      rw [hv]
      have := lt_of_le_of_ne hu1 hne
      linarith
    have h1 : 0 < φ (h (γ 1)) := by
      have hm : h (γ 1) ∈ squareFlip.edgeSet 2 := by
        rw [← he 2]
        refine Set.mem_image_of_mem h ?_
        rw [square_edgeSet]
        change (1 + ((1 : unitInterval) : ℝ)) / 2 = 1
        simp
      rw [squareFlip_edgeSet] at hm
      have hu : (((h (γ 1)) : unitInterval × unitInterval).1 : ℝ) = 1 := hm
      have hv0 := ((h (γ 1)) : unitInterval × unitInterval).2.2.1
      have hne : (((h (γ 1)) : unitInterval × unitInterval).2 : ℝ) ≠ 0 := fun h1 =>
        (h (γ 1)).2 ⟨Or.inr hu, Or.inl h1⟩
      change 0 < (((h (γ 1)) : unitInterval × unitInterval).1 : ℝ) +
        (((h (γ 1)) : unitInterval × unitInterval).2 : ℝ) - 1
      rw [hu]
      have := lt_of_le_of_ne hv0 (Ne.symm hne)
      linarith
    -- in between the path meets the other diagonal
    obtain ⟨t, ht⟩ : ∃ t, φ (h (γ t)) = 0 :=
      intermediate_value_univ 0 1 hcont ⟨h0.le, h1.le⟩
    have hm : h (γ t) ∈ squareFlip.edgeSet 0 := by
      rw [squareFlip_edgeSet]
      change (((h (γ t)) : unitInterval × unitInterval).1 : ℝ) +
        (((h (γ t)) : unitInterval × unitInterval).2 : ℝ) = 1
      have : (((h (γ t)) : unitInterval × unitInterval).1 : ℝ) +
        (((h (γ t)) : unitInterval × unitInterval).2 : ℝ) - 1 = 0 := ht
      linarith
    rw [← he 0] at hm
    obtain ⟨q, hq, hqe⟩ := hm
    rw [h.injective hqe, square_edgeSet] at hq
    have hq' : (1 + (t : ℝ)) / 2 = (t : ℝ) / 2 := hq
    linarith
  refine ⟨main, fun ⟨h, _, he⟩ => main ⟨h, he⟩⟩

end IdealTriangulationMovesSanity

end Surface
