/-
The links of the points of a simple polyhedron in the piecewise linear category.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.CutSurface
import Canon.Lemmas.Links2.Proofs.SpineComplex.Agreement
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.Gluing
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.LocalLinks
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Models

/-!
# Simple polyhedra and their links

A compact polyhedron is a simple polyhedron without boundary in the piecewise linear sense exactly
when it is one in the topological sense, and exactly when the link of each point is a circle, a
circle with a diameter or the graph of the edges of a tetrahedron.

## Main results

* `Geometry.SimplicialComplex.isClosedPLSimplePolyhedron_iff_isSimpleSpine`: the two senses agree.
* `Geometry.SimplicialComplex.isClosedPLSimplePolyhedron_iff_isSimpleLink`: the links of the points.
-/

noncomputable section

open Set Metric Topology Geometry SpineModel SpinePointKinds TetrahedralCone
open Canon Canon.Ends Canon.GluingSpines HandleCalculus
open Published2.SimpleLink Published2.Links.SpineComplex Published2.Links.SimpleLink

namespace Geometry.SimplicialComplex

variable {E F V I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Two drawings of one finite graph with piecewise affine arcs correspond piecewise affinely. -/
theorem exists_bijOn_drawing [FiniteDimensional ℝ E] [Finite I] {ends : I → V × V} {p : V → E}
    {γ : I → ℝ → E} {p' : V → F} {γ' : I → ℝ → F} (h : IsDrawing ends p γ)
    (h' : IsDrawing ends p' γ')
    (hPL : ∀ i, IsPiecewiseAffineOn (γ i) (Icc (-1) 1))
    (hPL' : ∀ i, IsPiecewiseAffineOn (γ' i) (Icc (-1) 1)) :
    ∃ f : E → F, IsPiecewiseAffineBijOn f (⋃ i, γ i '' Icc (-1) 1) (⋃ i, γ' i '' Icc (-1) 1) := by
  have hI : IsCompactPolyhedron (Icc (-1 : ℝ) 1) := by
    rw [← segment_eq_Icc (by norm_num), ← convexHull_pair]
    exact isCompactPolyhedron_convexHull (toFinite _)
  have hγ : ∀ i, IsPiecewiseAffineBijOn (γ i) (Icc (-1) 1) (γ i '' Icc (-1) 1) := fun i ↦
    ⟨hPL i, (h.injOn i).bijOn_image⟩
  choose g hg hgi using fun i ↦ exists_symm (C := fun _ : Unit ↦ Icc (-1 : ℝ) 1)
    (fun _ ↦ convex_Icc _ _) (fun _ ↦ isCompact_Icc) (iUnion_const _).symm (hγ i)
  have hval : ∀ i, ∀ u ∈ Icc (-1 : ℝ) 1, (γ' i ∘ g i) (γ i u) = γ' i u := fun i u hu ↦
    congrArg (γ' i) ((hgi i).1 hu)
  obtain ⟨f, hf, -⟩ := exists_bijOn_glue (B := fun i ↦ γ i '' Icc (-1) 1)
    (B' := fun i ↦ γ' i '' Icc (-1) 1) (h := fun i ↦ γ' i ∘ g i)
    (fun i ↦ isCompactPolyhedron_image hI (hPL i))
    (fun i ↦ IsPiecewiseAffineBijOn.comp ⟨hPL' i, (h'.injOn i).bijOn_image⟩ (hg i))
    (fun i j ↦ by
      rintro _ ⟨⟨u, hu, rfl⟩, v, hv, he⟩
      rw [hval i u hu, ← he, hval j v hv]
      exact h.eq_of_eq h' hu hv he.symm)
    fun i j ↦ by
      rintro _ ⟨⟨u, hu, rfl⟩, v, hv, he⟩
      exact ⟨γ i u, ⟨⟨u, hu, rfl⟩, v, hv, h'.eq_of_eq h hv hu he⟩, hval i u hu⟩
  exact ⟨f, hf⟩

/-- A combination of two vectors with piecewise affine coefficients is piecewise affine. -/
theorem isPiecewiseAffineOn_combination {a b : ℝ → ℝ} {s : Set ℝ} (ha : IsPiecewiseAffineOn a s)
    (hb : IsPiecewiseAffineOn b s) (v w : E) :
    IsPiecewiseAffineOn (fun u ↦ a u • v + b u • w) s :=
  ((isPiecewiseAffineOn_continuousAffineMap
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w).toContinuousAffineMap) univ).comp
    (ha.prodMk hb) (mapsTo_univ _ _)).congr fun _ _ ↦ rfl

/-- The arcs beside the axis are piecewise affine. -/
theorem isPiecewiseAffineOn_bend (w : Fin 3 → ℝ) (s : Set ℝ) :
    IsPiecewiseAffineOn (bend w) s := by
  have hid : IsPiecewiseAffineOn (fun u : ℝ ↦ u) s :=
    isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ) s
  have hc : ∀ c : ℝ, IsPiecewiseAffineOn (fun _ : ℝ ↦ c) s := fun c ↦ isPiecewiseAffineOn_const c s
  exact isPiecewiseAffineOn_combination
    ((hc _).max ((hc _).min (isPiecewiseAffineOn_const_mul 2 hid)))
    ((hc _).min (isPiecewiseAffineOn_sub (hc _)
      (isPiecewiseAffineOn_const_mul 2 (isPiecewiseAffineOn_abs s)))) _ w

/-- The edges of the tetrahedron are piecewise affine. -/
theorem isPiecewiseAffineOn_cornerEdge (i : {i : Fin 4 × Fin 4 // i.1 < i.2}) (s : Set ℝ) :
    IsPiecewiseAffineOn (cornerEdge i) s := by
  have hid : IsPiecewiseAffineOn (fun u : ℝ ↦ u) s :=
    isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ) s
  have hc : ∀ c : ℝ, IsPiecewiseAffineOn (fun _ : ℝ ↦ c) s := fun c ↦ isPiecewiseAffineOn_const c s
  refine (isPiecewiseAffineOn_combination
    (isPiecewiseAffineOn_const_mul 2⁻¹ (isPiecewiseAffineOn_sub (hc 1) hid))
    (isPiecewiseAffineOn_const_mul 2⁻¹ (isPiecewiseAffineOn_add (hc 1) hid))
    (tetrahedronCorner i.1.1) (tetrahedronCorner i.1.2)).congr fun u _ ↦ ?_
  rw [cornerEdge, div_eq_inv_mul, div_eq_inv_mul]

variable [DecidableEq E] [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {x : E}

/-- A vertex whose link is a drawing of the graph on which a model is a cone, with piecewise affine
arcs, is modelled on the apex. -/
theorem isPLPointOfKind_of_drawing [Finite I] [Nonempty I] (hK : K.faces.Finite)
    (hx : {x} ∈ K.faces) {C m : Set (Fin 3 → ℝ)} (hm : IsCompactPolyhedron m)
    (hmC : m = C ∩ closedBall 0 1) (hCs : ∀ y ∈ C, ∀ s : ℝ, 0 ≤ s → s • y ∈ C)
    {ends : I → V × V} {p : V → Fin 3 → ℝ} {δ : I → ℝ → Fin 3 → ℝ} (hδ : IsDrawing ends p δ)
    (hδPL : ∀ i, IsPiecewiseAffineOn (δ i) (Icc (-1) 1))
    (hδC : {y ∈ C | ‖y‖ = 1} = ⋃ i, δ i '' Icc (-1) 1) {p' : V → E} {γ : I → ℝ → E}
    (hγ : IsDrawing ends p' γ) (hγPL : ∀ i, IsPiecewiseAffineOn (γ i) (Icc (-1) 1))
    (hγK : (K.link {x}).space = ⋃ i, γ i '' Icc (-1) 1) : IsPLPointOfKind K.space m x := by
  have hS : C ∩ sphere 0 1 = ⋃ i, δ i '' Icc (-1) 1 := by
    rw [← hδC]
    ext y
    simp
  obtain ⟨φ, hφ⟩ := exists_bijOn_drawing hγ hδ hγPL hδPL
  rw [← hγK, ← hS] at hφ
  obtain ⟨i⟩ := ‹Nonempty I›
  have hne : (K.link {x}).space.Nonempty := ⟨γ i 0, hγK ▸ mem_iUnion.2 ⟨i, 0, by simp, rfl⟩⟩
  obtain ⟨Φ, hΦ, hval⟩ := exists_bijOn_coneOver (finite_link hK {x}) (isRadialBase_space_link hx)
    (isRadialBase_of_subset_sphere inter_subset_right) hφ
  rw [← space_starComplex_eq_coneOver hne, coneOver_inter_sphere hCs (hne.image φ |>.mono
    hφ.bijOn.image_eq.subset), ← hmC] at hΦ
  have hA : (starComplex K x).faces.Finite := hK.subset fun _ h ↦ h.1
  have hxK : x ∈ K.space := K.convexHull_subset_space hx (subset_convexHull ℝ _ (by simp))
  have hstar : ∀ y ∈ K.space, 0 < bary K x y → y ∈ (starComplex K x).space :=
    fun y hy h ↦ mem_starComplex_of_bary_pos hy h
  have hx1 : bary K x x = 1 := bary_self hx
  obtain ⟨g, hg, hgi⟩ := exists_symm_space hA hΦ
  have hΦx : Φ x = 0 := by
    obtain ⟨b, hb⟩ := hne
    simpa using hval b hb 0 (by simp)
  refine ⟨g, isPLEmbeddingOn_of_injOn hm hg.isPiecewiseAffineOn hg.bijOn.injOn, ?_, ?_, ?_⟩
  · rw [← hΦx]
    exact hgi.1 (hstar x hxK (hx1 ▸ one_pos))
  · rw [hg.bijOn.image_eq]
    exact starComplex_space_subset
  · rw [hg.bijOn.image_eq]
    filter_upwards [(continuousOn_bary hK x x hxK).eventually (lt_mem_nhds (hx1 ▸ one_pos)),
      self_mem_nhdsWithin] with y hy hyK using hstar y hyK hy

/-- The vertices of a spine complex are modelled on the three models. -/
theorem isPLPointOfKind_of_isSpineComplex (h : IsSpineComplex K) (hx : {x} ∈ K.faces) :
    IsPLPointOfKind K.space disc x ∨ IsPLPointOfKind K.space tripleLine x ∨
      IsPLPointOfKind K.space vertexCone x := by
  obtain ⟨n, hn⟩ := h.link x hx
  have hΓ : ∀ e ∈ linkEdges h.finite x, e ∈ K.faces := fun e he ↦ by
    obtain ⟨-, hc, hf⟩ := (mem_linkEdges h.finite).1 he
    exact K.down_closed hf (Finset.subset_insert x e) (Finset.card_pos.1 (by omega))
  have hB := (space_link_eq_baseSet (K := K) (v := x)).trans (baseSet_eq_edgeSpace h)
  have hm : ∀ m ∈ Shadow.shadowModels, IsCompactPolyhedron m := fun m hm ↦
    (Shadow.isCompactPolyhedron_models hm).1
  rcases hn.count with h0 | h2 | h4
  · obtain ⟨p, γ, hγ, hγB, hγPL⟩ := exists_drawing_circle hΓ hn h0
    exact .inl (isPLPointOfKind_of_drawing h.finite hx (hm _ (.inl rfl)) disc_eq_discPlane
      (fun y hy s _ ↦ by simp [discPlane, show y 2 = 0 from hy]) exists_drawing_disc.1
      (fun _ ↦ isPiecewiseAffineOn_bend _ _) exists_drawing_disc.2 hγ hγPL (hB.trans hγB))
  · obtain ⟨p, γ, hγ, hγB, hγPL⟩ := exists_drawing_theta hΓ hn h2
    exact .inr (.inl (isPLPointOfKind_of_drawing h.finite hx (hm _ (.inr (.inl rfl)))
      tripleLine_eq (fun _ ⟨t, k, s, hs, h⟩ c hc ↦ ⟨c * t, k, c * s, by positivity,
        by rw [h, smul_add, smul_smul, smul_smul]⟩) exists_drawing_tripleLine.1
      (fun _ ↦ isPiecewiseAffineOn_bend _ _) exists_drawing_tripleLine.2 hγ hγPL (hB.trans hγB)))
  · obtain ⟨p, γ, hγ, hγB, hγPL⟩ := exists_drawing_tetrahedral hΓ hn h4
    have : Nonempty {i : Fin 4 × Fin 4 // i.1 < i.2} := ⟨⟨(0, 1), by decide⟩⟩
    exact .inr (.inr (isPLPointOfKind_of_drawing h.finite hx (hm _ (.inr (.inr (.inl rfl))))
      vertexCone_eq (fun y hy s hs ↦ smul_mem hs hy) exists_drawing_vertexCone.1
      (fun _ ↦ isPiecewiseAffineOn_cornerEdge _ _) exists_drawing_vertexCone.2 hγ hγPL
      (hB.trans hγB)))

/-- **Simple polyhedra in the piecewise linear and in the topological sense**: a compact polyhedron
whose points have neighbourhoods homeomorphic to those in the three models is a simple polyhedron
without boundary, with piecewise linear homeomorphisms. -/
theorem isClosedPLSimplePolyhedron_iff_isSimpleSpine {X : Set E} :
    IsClosedPLSimplePolyhedron X ↔ IsCompactPolyhedron X ∧ IsSimpleSpine X := by
  constructor
  · rintro ⟨hne, ⟨K, hK, rfl⟩, h⟩
    exact ⟨⟨K, hK, rfl⟩, LineField.isSimpleSpine_space hK ⟨hne, ⟨K, hK, rfl⟩, h⟩⟩
  · rintro ⟨⟨K, hK, rfl⟩, h⟩
    refine ⟨nonempty_coe_sort.1 h.1, ⟨K, hK, rfl⟩, fun x hx ↦ ?_⟩
    obtain ⟨K', hK', hs, hxK'⟩ := exists_subdivision_vertex hK hx
    rw [← hs] at h ⊢
    exact isPLPointOfKind_of_isSpineComplex (isSpineComplex_of_isSimpleSpine hK' h) hxK'

/-- **The links of the points of a simple polyhedron**: a nonempty compact polyhedron is a simple
polyhedron without boundary exactly when the link of each of its points, in every finite complex
over it with this point as a vertex, is a circle, a circle with a diameter or the graph of the edges
of a tetrahedron. -/
theorem isClosedPLSimplePolyhedron_iff_isSimpleLink {X : Set E} :
    IsClosedPLSimplePolyhedron X ↔ X.Nonempty ∧ IsCompactPolyhedron X ∧
      ∀ x ∈ X, ∀ K : SimplicialComplex ℝ E, K.faces.Finite → K.space = X → {x} ∈ K.faces →
        IsSimpleLink (K.link {x}).space := by
  constructor
  · intro hX
    refine ⟨hX.1, hX.2.1, ?_⟩
    rintro x - K hK rfl hx
    rw [space_link_eq_baseSet]
    exact isSimpleLink (LineField.isSpineComplex hK hX) hx
  · rintro ⟨⟨x, hx⟩, ⟨K, hK, rfl⟩, h⟩
    obtain ⟨s, hs, -⟩ := mem_space_iff.1 hx
    refine isClosedPLSimplePolyhedron_iff_isSimpleSpine.2 ⟨⟨K, hK, rfl⟩,
      isSimpleSpine_of_isSimpleLink hK ⟨s, hs⟩ fun q hq ↦ ?_⟩
    rw [← space_link_eq_baseSet]
    exact h q (K.convexHull_subset_space hq (subset_convexHull ℝ _ (by simp))) K hK rfl hq

end Geometry.SimplicialComplex
