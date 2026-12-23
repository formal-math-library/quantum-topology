/-
Tests for ideal triangles among smooth oriented surfaces.
-/
import Canon.Surface.IdealTriangle
import Canon.Surface.IdealTriangulation.Sanity
import Canon.Surface.IdealTriangulation.Smooth.Sanity
import Canon.Lemmas.Surface.IdealRealization.MirroredSmooth
import Canon.Lemmas.Surface.IdealRealization.RotatedSmooth
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for `Surface.IsIdealTriangle`

The first tests say that an ideal triangle is the closed triangle minus its vertices, through
its parametrisation: it has three edges, all of them boundary edges, the parametrisation is a
homeomorphism, and so an ideal triangle is a closed disc minus three points of its boundary
circle, the edges lying on the circle; it is contractible.  Smoothness is not used there.

Then the smooth oriented part: the orientation of an ideal triangle is determined by its
parametrisation, the reversed orientation and the mirror image of the parametrisation fail,
turning the parametrisation by a third of a turn changes nothing, a parametrisation that is not
smooth up to a side fails, and the sides are smooth arcs.

Last, real surfaces: the glued space of one triangle, with its charts and its orientation, is an
ideal triangle, and its boundary is the union of its three edges; a triangle with two of its
sides glued to each other and two disjoint triangles, smooth oriented surfaces with smooth
triangulations, are not ideal triangles.
-/

namespace Surface.IdealTriangleSanity

open scoped Manifold ContDiff
open Module IdealTriangulation IdealTriangulationSmoothSanity

/-! ### An ideal triangle is the triangle without its vertices -/

/-- Reading the sides of every face through a permutation of `0, 1, 2` does not change whether
two sides lie on the same edge. -/
theorem injective_side_comp_iff {F E : Type*} {σ : Fin 3 → Fin 3} (hσ : Function.Injective σ)
    (side : F → Fin 3 → E) :
    Function.Injective (fun p : F × Fin 3 => side p.1 (σ p.2)) ↔
      Function.Injective (fun p : F × Fin 3 => side p.1 p.2) := by
  have hsurj : Function.Surjective σ := Finite.injective_iff_surjective.1 hσ
  constructor
  · intro h p q hpq
    obtain ⟨k, hk⟩ := hsurj p.2
    obtain ⟨l, hl⟩ := hsurj q.2
    have e : ((p.1, k) : F × Fin 3) = (q.1, l) := h (by
      change side p.1 (σ k) = side q.1 (σ l)
      rw [hk, hl]
      exact hpq)
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext e1 (by rw [← hk, ← hl, e2])
  · intro h p q hpq
    have e : ((p.1, σ p.2) : F × Fin 3) = (q.1, σ q.2) := h hpq
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext e1 (hσ e2)

section Smooth

variable {F E : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D] [IsManifold I ∞ D]
  {o o' : Manifold.Orientation I D} {τ : IdealTriangulation D F E}

/-- An ideal triangle has exactly three edges.  (This and the next seven tests hold for every
parametrisation with one face and no two sides glued; smoothness is not used.) -/
theorem card_edges (h : IsIdealTriangle o τ) : Nat.card E = 3 := by
  have hb : Function.Bijective (fun p : F × Fin 3 => τ.side p.1 p.2) :=
    ⟨h.2.1, fun e => by
      obtain ⟨f, k, hfk⟩ := τ.side_surjective e
      exact ⟨(f, k), hfk⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_prod, h.1, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Every edge of an ideal triangle is a boundary edge: it is a side once. -/
theorem isBoundaryEdge (h : IsIdealTriangle o τ) (e : E) : τ.IsBoundaryEdge e := by
  obtain ⟨f, k, rfl⟩ := τ.side_surjective e
  exact ⟨(f, k), rfl, fun p hp => h.2.1 hp⟩

/-- The parametrisation of an ideal triangle is a bijection from the triangle onto the surface:
no two points of the triangle are glued, and the triangle is the whole surface. -/
theorem faceMap_bijective (h : IsIdealTriangle o τ) (f : F) :
    Function.Bijective (τ.faceMap f) := by
  obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.1 h.1
  refine ⟨(τ.faceMap_injective_iff f).2 fun k l hkl => ?_, fun s => ?_⟩
  · have e : ((f, k) : F × Fin 3) = (f, l) := h.2.1 hkl
    exact (Prod.mk.inj e).2
  · obtain ⟨g, x, hx⟩ := τ.exists_faceMap_eq s
    obtain rfl : g = f := Subsingleton.elim _ _
    exact ⟨x, hx⟩

/-- **An ideal triangle is a triangle without its vertices.**  Its parametrisation is a
homeomorphism from the closed triangle minus its three vertices onto the surface. -/
theorem exists_homeomorph_eq_faceMap (h : IsIdealTriangle o τ) (f : F) :
    ∃ φ : idealTriangle ≃ₜ D, ∀ x, φ x = τ.faceMap f x := by
  obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.1 h.1
  refine ⟨(Equiv.ofBijective _ (faceMap_bijective h f)).toHomeomorphOfContinuousOpen
    (τ.continuous_faceMap f) fun U hU => ?_, fun _ => rfl⟩
  refine τ.isOpen_iff_faceMap.2 fun g => ?_
  obtain rfl : g = f := Subsingleton.elim _ _
  have e : τ.faceMap g ⁻¹' (Equiv.ofBijective _ (faceMap_bijective h g) '' U) = U :=
    (faceMap_bijective h g).1.preimage_image U
  have hU' : IsOpen (τ.faceMap g ⁻¹' (Equiv.ofBijective _ (faceMap_bijective h g) '' U)) := by
    rw [e]
    exact hU
  exact hU'

/-- The edge of the side `k` of an ideal triangle is the image of the side `k` of the triangle,
the open segment on which the barycentric coordinate of the vertex `k + 2` vanishes. -/
theorem edgeSet_side (h : IsIdealTriangle o τ) (f : F) (k : Fin 3) :
    τ.edgeSet (τ.side f k) = τ.faceMap f '' {x | (x : Fin 3 → ℝ) (k + 2) = 0} := by
  ext s
  constructor
  · rintro ⟨g, l, x, hl, hx, rfl⟩
    have e : ((g, l) : F × Fin 3) = (f, k) := h.2.1 hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f, k, x, rfl, hx, rfl⟩

/-- **An ideal triangle is a closed disc minus three points of its boundary circle**, up to a
homeomorphism under which exactly the points of the three edges go to the boundary circle.  The
three points are `(1, 0)`, `(-3/5, 4/5)` and `(-3/5, -4/5)`. -/
theorem exists_homeomorph_disc_compl (h : IsIdealTriangle o τ) :
    ∃ ψ : D ≃ₜ ↥({y : Manifold.ClosedBall 2 | (y.val 0 = 1 ∧ y.val 1 = 0) ∨
        (y.val 0 = -(3 / 5) ∧ y.val 1 = 4 / 5) ∨ (y.val 0 = -(3 / 5) ∧ y.val 1 = -(4 / 5))}ᶜ),
      ∀ s : D, ‖(ψ s).1.val‖ = 1 ↔ ∃ e, s ∈ τ.edgeSet e := by
  obtain ⟨hsub, ⟨f⟩⟩ := Nat.card_eq_one_iff_unique.1 h.1
  obtain ⟨φ, hφ⟩ := exists_homeomorph_eq_faceMap h f
  obtain ⟨ψ₀, hψ₀⟩ := IdealTriangulationSanity.exists_homeomorph_disc_compl
  refine ⟨φ.symm.trans ψ₀, fun s => ?_⟩
  obtain ⟨x, rfl⟩ := φ.surjective s
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hψ₀ x, hφ x]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨τ.side f k, f, k, x, rfl, hk, rfl⟩
  · rintro ⟨e, g, k, y, -, hy, hxy⟩
    obtain rfl : g = f := Subsingleton.elim _ _
    obtain rfl : y = x := (faceMap_bijective h g).1 hxy
    exact ⟨k, hy⟩

/-- The three edges of an ideal triangle are open arcs, lines in the surface: each is
homeomorphic to the open unit interval, by the barycentric coordinate along its side. -/
theorem nonempty_homeomorph_edgeSet (h : IsIdealTriangle o τ) (e : E) :
    Nonempty (Set.Ioo (0 : ℝ) 1 ≃ₜ τ.edgeSet e) := by
  obtain ⟨f, k, rfl⟩ := τ.side_surjective e
  obtain ⟨φ, hφ⟩ := exists_homeomorph_eq_faceMap h f
  have hφ' : ⇑φ = τ.faceMap f := funext hφ
  -- the side `k` of the triangle, parametrised by the open unit interval
  let a : Set.Ioo (0 : ℝ) 1 ≃ₜ {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} :=
    { toFun := fun t => ⟨⟨sideAt k t, sideAt_mem k t.2.1 t.2.2⟩, sideAt_add_two k t⟩
      invFun := fun x => ⟨(x.1 : Fin 3 → ℝ) (k + 1),
        (idealTriangle_pos_of_side x.1.2 x.2).2, idealTriangle_lt_one x.1.2 (k + 1)⟩
      left_inv := fun t => Subtype.ext (sideAt_add_one k t)
      right_inv := fun x => Subtype.ext (Subtype.ext (eq_sideAt x.1.2 x.2).symm)
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
        unfold sideAt
        split_ifs
        · exact continuous_const
        · exact continuous_subtype_val
        · exact continuous_const.sub continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_apply (k + 1)).comp
          (continuous_subtype_val.comp continuous_subtype_val) }
  have e1 : τ.edgeSet (τ.side f k) = φ '' {x | (x : Fin 3 → ℝ) (k + 2) = 0} := by
    rw [edgeSet_side h f k, hφ']
  exact ⟨a.trans ((φ.image _).trans (Homeomorph.setCongr e1.symm))⟩

/-- An ideal triangle is contractible. -/
theorem contractibleSpace (h : IsIdealTriangle o τ) : ContractibleSpace D := by
  obtain ⟨-, ⟨f⟩⟩ := Nat.card_eq_one_iff_unique.1 h.1
  obtain ⟨φ, -⟩ := exists_homeomorph_eq_faceMap h f
  have : ContractibleSpace idealTriangle :=
    Surface.convex_idealTriangle.contractibleSpace ⟨_, IdealTriangulationSanity.barycentre_mem⟩
  exact φ.symm.contractibleSpace

/-! ### The smooth structure and the orientation -/

/-- An ideal triangle is a surface: its model space has dimension two. -/
theorem finrank_eq_two (h : IsIdealTriangle o τ) : finrank ℝ E' = 2 :=
  finrank_eq_two_of_isSmooth h.2.2

/-- The parametrisation determines the orientation of an ideal triangle. -/
theorem eq_of_isIdealTriangle (h : IsIdealTriangle o τ) (h' : IsIdealTriangle o' τ) : o = o' :=
  eq_of_isSmooth h.2.2 h'.2.2

/-- An ideal triangle with the reversed orientation and the same parametrisation is not an ideal
triangle: its vertices `0, 1, 2` would follow each other clockwise. -/
theorem not_isIdealTriangle_neg (h : IsIdealTriangle o τ) : ¬ IsIdealTriangle (-o) τ := by
  obtain ⟨-, hne⟩ := Nat.card_eq_one_iff_unique.1 h.1
  exact fun h' => not_isSmooth_neg h.2.2 h'.2.2

/-- With the mirror image of the parametrisation, which lists the sides in the opposite order,
the surface is an ideal triangle for the reversed orientation. -/
theorem isIdealTriangle_neg_mirrored_iff :
    IsIdealTriangle (-o) τ.mirrored ↔ IsIdealTriangle o τ :=
  and_congr Iff.rfl (and_congr (injective_side_comp_iff neg_injective τ.side)
    isSmooth_mirrored_iff)

/-- With the mirror image of the parametrisation and the same orientation, an ideal triangle is
not an ideal triangle: the sides are numbered counterclockwise. -/
theorem not_isIdealTriangle_mirrored (h : IsIdealTriangle o τ) :
    ¬ IsIdealTriangle o τ.mirrored := by
  intro h'
  obtain ⟨-, hne⟩ := Nat.card_eq_one_iff_unique.1 h.1
  exact not_isSmooth_neg h.2.2
    (IsSmooth.of_mirror (fun f x => by rw [mirrored_faceMap, mirror_mirror]) (fun _ => rfl)
      h'.2.2)

/-- **Which vertex is numbered `0` does not matter.**  Turning the parametrisation by a third of
a turn, so that the side `k + 1` becomes the side `k`, gives an ideal triangle for the same
orientation exactly when the given parametrisation does. -/
theorem isIdealTriangle_rotated_iff : IsIdealTriangle o τ.rotated ↔ IsIdealTriangle o τ :=
  and_congr Iff.rfl (and_congr (injective_side_comp_iff (add_left_injective 1) τ.side)
    isSmooth_rotated_iff)

/-- The parametrisation turned by a third of a turn, spelled out: its side `k` is the side
`k + 1` of the given one, it is the given parametrisation after the rotation
`(x 0, x 1, x 2) ↦ (x 2, x 0, x 1)` of the triangle, which sends the vertex `k` to the vertex
`k + 1`, it has the same edges, and with it the surface is an ideal triangle for the same
orientation. -/
theorem isIdealTriangle_rotated (h : IsIdealTriangle o τ) :
    (∀ f k, τ.rotated.side f k = τ.side f (k + 1)) ∧
      (∀ (f : F) (x y : idealTriangle),
        (∀ i, (y : Fin 3 → ℝ) i = (x : Fin 3 → ℝ) (i + 2)) →
          τ.rotated.faceMap f x = τ.faceMap f y) ∧
      (∀ e, τ.rotated.edgeSet e = τ.edgeSet e) ∧ IsIdealTriangle o τ.rotated := by
  refine ⟨fun _ _ => rfl, fun f x y hy => ?_, τ.rotated_edgeSet, isIdealTriangle_rotated_iff.2 h⟩
  rw [rotated_faceMap]
  congr 1
  exact Subtype.ext (funext fun i => (hy i).symm)

/-- The mirror image of the parametrisation, spelled out: its side `k` is the side `-k` of the
given one, it is the given parametrisation after the reflection `(x 0, x 1, x 2) ↦ (x 1, x 0, x 2)`
of the triangle, which exchanges the vertices `0` and `1`, and with it the surface is an ideal
triangle for the reversed orientation. -/
theorem isIdealTriangle_neg_mirrored (h : IsIdealTriangle o τ) :
    (∀ f k, τ.mirrored.side f k = τ.side f (-k)) ∧
      (∀ (f : F) (x y : idealTriangle),
        (∀ i, (y : Fin 3 → ℝ) i = (x : Fin 3 → ℝ) (Equiv.swap 0 1 i)) →
          τ.mirrored.faceMap f x = τ.faceMap f y) ∧
      IsIdealTriangle (-o) τ.mirrored := by
  refine ⟨fun _ _ => rfl, fun f x y hy => ?_, isIdealTriangle_neg_mirrored_iff.2 h⟩
  rw [mirrored_faceMap]
  congr 1
  exact Subtype.ext (funext fun i => (hy i).symm)

/-- The sides of an ideal triangle are smooth arcs: the side `k`, parametrised by the barycentric
coordinate of the vertex `k + 1`, is the restriction to the open unit interval of a map that is
smooth there. -/
theorem exists_contMDiffOn_side (h : IsIdealTriangle o τ) (f : F) (k : Fin 3) :
    ∃ γ : ℝ → D, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Set.Ioo 0 1) ∧
      ∀ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 →
        γ ((x : Fin 3 → ℝ) (k + 1)) = τ.faceMap f x :=
  exists_contMDiffOn_side_of_isSmooth h.2.2 f k

end Smooth

/-! ### A real ideal triangle, and a parametrisation that is not smooth -/

/-- **The glued space of one triangle is an ideal triangle.**  One triangle with three different
labels on its sides, with the charts and the orientation of the glued space and parametrised by
itself, is an ideal triangle. -/
theorem isIdealTriangle_realization [hs : Fact (SideLeTwo triangleSide)] :
    IsIdealTriangle (IdealRealization.orientation (side := triangleSide))
      (ofSide triangleSide (fun e => ⟨(), e, rfl⟩) hs.out) :=
  ⟨Nat.card_unique, fun _ _ hpq => Prod.ext rfl hpq, ofSide_isSmooth _⟩

/-- The boundary of this ideal triangle is the union of its three edges, the images of the three
sides of the triangle. -/
theorem boundary_realization [hs : Fact (SideLeTwo triangleSide)] :
    IsIdealTriangle (IdealRealization.orientation (side := triangleSide))
        (ofSide triangleSide (fun e => ⟨(), e, rfl⟩) hs.out) ∧
      (𝓡∂ 2).boundary (IdealRealization triangleSide) =
        ⋃ e, (ofSide triangleSide (fun e => ⟨(), e, rfl⟩) hs.out).edgeSet e := by
  refine ⟨isIdealTriangle_realization, ?_⟩
  rw [IdealRealization.boundary_eq]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨g, x, j, rfl, hx, -⟩
    exact ⟨triangleSide g j, g, j, x, rfl, hx, rfl⟩
  · rintro ⟨e, f, k, x, -, hx, rfl⟩
    exact ⟨f, x, k, rfl, hx, fun p hp => Prod.ext rfl hp⟩

/-- There is an ideal triangle: a smooth oriented surface with a parametrisation by the triangle
whose side `k` is the edge `k`, and whose boundary is the union of its three edges; it is not an
ideal triangle for the reversed orientation. -/
theorem exists_isIdealTriangle :
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : ChartedSpace (EuclideanHalfSpace 2) D)
      (_ : IsManifold (𝓡∂ 2) ∞ D) (o : Manifold.Orientation (𝓡∂ 2) D)
      (τ : IdealTriangulation D Unit (Fin 3)),
      τ.side = (fun _ k => k) ∧ IsIdealTriangle o τ ∧ ¬ IsIdealTriangle (-o) τ ∧
        (𝓡∂ 2).boundary D = ⋃ e, τ.edgeSet e := by
  have hs : Fact (SideLeTwo triangleSide) := ⟨triangleSide_le_two⟩
  exact ⟨IdealRealization triangleSide, inferInstance, inferInstance, inferInstance,
    IdealRealization.orientation, ofSide triangleSide (fun e => ⟨(), e, rfl⟩) hs.out, rfl,
    isIdealTriangle_realization, not_isIdealTriangle_neg isIdealTriangle_realization,
    boundary_realization.2⟩

/-- **Smoothness up to the sides is part of the notion.**  The glued space of one triangle has
a second parametrisation by the triangle, with the same sides and the same edges and smooth on
the open triangle, for which it is not an ideal triangle, whatever the orientation: it is not
differentiable at the middle of a side. -/
theorem exists_not_isIdealTriangle_of_edgeSet_eq :
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : ChartedSpace (EuclideanHalfSpace 2) D)
      (_ : IsManifold (𝓡∂ 2) ∞ D) (o : Manifold.Orientation (𝓡∂ 2) D)
      (τ τ' : IdealTriangulation D Unit (Fin 3)),
      IsIdealTriangle o τ ∧ τ'.side = τ.side ∧ (∀ e, τ'.edgeSet e = τ.edgeSet e) ∧
      ∀ o' : Manifold.Orientation (𝓡∂ 2) D, ¬ IsIdealTriangle o' τ' := by
  obtain ⟨D, i₁, i₂, i₃, o, τ, τ', h, hs, he, -, hn⟩ := exists_not_isSmooth_of_edgeSet_eq
  have hinj : Function.Injective (fun p : Unit × Fin 3 => τ.side p.1 p.2) := by
    have hsurj : Function.Surjective (τ.side ()) := fun e => by
      obtain ⟨_, k, hk⟩ := τ.side_surjective e
      exact ⟨k, hk⟩
    exact fun p q hpq => Prod.ext rfl (Finite.injective_iff_surjective.2 hsurj hpq)
  exact ⟨D, i₁, i₂, i₃, o, τ, τ', ⟨Nat.card_unique, hinj, h⟩, hs, he, fun o' h' => hn o' h'.2.2⟩

/-! ### Smooth triangulated surfaces that are not ideal triangles -/

/-- **A triangle with two of its sides glued is not an ideal triangle.**  One triangle whose
sides `0` and `1` carry the same label is the only face of a smooth ideal triangulation of an
oriented surface, a disc minus its centre and a point of its boundary circle; that surface is
not an ideal triangle for this parametrisation. -/
theorem exists_isSmooth_not_isIdealTriangle_of_glued :
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : ChartedSpace (EuclideanHalfSpace 2) D)
      (_ : IsManifold (𝓡∂ 2) ∞ D) (o : Manifold.Orientation (𝓡∂ 2) D)
      (τ : IdealTriangulation D Unit (Fin 2)),
      τ.side = (fun _ => ![0, 0, 1]) ∧ τ.IsSmooth (𝓡∂ 2) o ∧ ¬ IsIdealTriangle o τ := by
  obtain ⟨D, i₁, i₂, i₃, o, τ, hs, h, -⟩ :=
    exists_isSmooth_of_pattern (fun _ : Unit => (![0, 0, 1] : Fin 3 → Fin 2)) (by decide)
      (by decide)
  refine ⟨D, i₁, i₂, i₃, o, τ, hs, h, fun h' => ?_⟩
  have e : (((), 0) : Unit × Fin 3) = ((), 1) := h'.2.1 (by
    change τ.side () 0 = τ.side () 1
    rw [hs]
    rfl)
  exact absurd (Prod.mk.inj e).2 (by decide)

/-- **Two disjoint triangles are not an ideal triangle.**  Two triangles none of whose sides are
glued are the faces of a smooth ideal triangulation of an oriented surface, which is not an
ideal triangle for this parametrisation. -/
theorem exists_isSmooth_not_isIdealTriangle_of_two_faces :
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : ChartedSpace (EuclideanHalfSpace 2) D)
      (_ : IsManifold (𝓡∂ 2) ∞ D) (o : Manifold.Orientation (𝓡∂ 2) D)
      (τ : IdealTriangulation D (Fin 2) (Fin 2 × Fin 3)),
      τ.side = (fun f k => (f, k)) ∧ τ.IsSmooth (𝓡∂ 2) o ∧ ¬ IsIdealTriangle o τ := by
  obtain ⟨D, i₁, i₂, i₃, o, τ, hs, h, -⟩ :=
    exists_isSmooth_of_pattern (fun (f : Fin 2) (k : Fin 3) => (f, k)) (fun e => ⟨e.1, e.2, rfl⟩)
      (fun p q _ hpq _ => Or.inl hpq)
  refine ⟨D, i₁, i₂, i₃, o, τ, hs, h, fun h' => ?_⟩
  have e := h'.1
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at e
  exact absurd e (by decide)

end Surface.IdealTriangleSanity
