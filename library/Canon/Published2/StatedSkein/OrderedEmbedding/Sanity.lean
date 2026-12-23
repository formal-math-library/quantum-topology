/-
Tests for the linear map of stated skein modules induced by an ordered embedding of surfaces.
-/
import Canon.Lemmas.Links2.StatedSkein.BigonInHalfPlane
import Canon.Published2.StatedSkein.Functoriality.Sanity
import Canon.Published2.StatedSkein.OrderedEmbedding
import Canon.Skein.BigonGenerator.Sanity

/-!
# Tests for ordered embeddings of surfaces

* Every stated tangle has an ordered image, and the induced map sends its class to the class of the
  image.  Only the order of the edges matters, not the function that gives it.
* If different boundary edges go into different edges, no order is needed, and the map is the
  homomorphism of algebras of `Published2.StatedSkein.map`.
* The bigon around the origin of the half-plane: both edges go into the boundary line.  The arc of
  the bigon becomes an arc which returns to the line, and its value depends on the order of the two
  edges.  The map does not respect products.
* What fails: with a constant function in place of an order this embedding is not an ordered
  embedding.
-/

namespace Published2.StatedSkein.OrderedEmbeddingSanity

open Skein Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  [T2Space S] [SigmaCompactSpace S] {o : Manifold.Orientation I S}
  {o' : Manifold.Orientation I' S'} {ρ ρ' : S → ℝ} {j : S → S'} (R : Type*) [CommRing R] (r : Rˣ)

/-- The induced map sends the class of a stated tangle to the class of its ordered images. -/
theorem orderedMap_mk (h : IsOrderedEmbedding o o' ρ j) {T : StatedSurfaceTangle I S}
    {T' : StatedSurfaceTangle I' S'} (hT : IsOrderedImage ρ j T T') :
    orderedMap h R r (Skein.StatedSkein.mk o R r T) = Skein.StatedSkein.mk o' R r T' :=
  (existsUnique_orderedMap h R r).choose_spec.1 T T' hT

/-- The induced map sends the class of the empty tangle to the class of the empty tangle. -/
theorem orderedMap_one (h : IsOrderedEmbedding o o' ρ j) : orderedMap h R r 1 = 1 :=
  orderedMap_mk R r h (T := StatedTangle.empty I (I.boundary S) ℤˣ)
    (T' := StatedTangle.empty I' (I'.boundary S') ℤˣ)
    ⟨fun _ => 0, contMDiff_const, fun _ _ _ _ _ => rfl, fun _ hp => hp.elim,
      (image_empty _).symm, fun _ => (image_empty _).symm⟩

/-- Every stated tangle has an ordered image. -/
theorem exists_isOrderedImage (h : IsOrderedEmbedding o o' ρ j) (T : StatedSurfaceTangle I S) :
    ∃ T' : StatedSurfaceTangle I' S', IsOrderedImage ρ j T T' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨T', g, hg⟩ := StatedTangle.exists_image_shear
    (⟨h1, h2.injective, h3, h4, by simp, by simp⟩ : IsMarkedEmbedding o o' ∅ ∅ j) h5 h6 T
  exact ⟨T', g, hg⟩

/-- **Only the order matters.**  Two functions which order the edges with a common image in the
same way give the same map. -/
theorem orderedMap_congr (h : IsOrderedEmbedding o o' ρ j) (h' : IsOrderedEmbedding o o' ρ' j)
    (hρ : ∀ x ∈ I.boundary S, ∀ y ∈ I.boundary S,
      connectedComponentIn (I'.boundary S') (j x) = connectedComponentIn (I'.boundary S') (j y) →
        (ρ x < ρ y ↔ ρ' x < ρ' y)) :
    orderedMap h R r = orderedMap h' R r := by
  refine Skein.StatedSkein.linearMap_ext o R r fun T => ?_
  obtain ⟨T', g, hg1, hg2, hg3, hg4⟩ := exists_isOrderedImage h T
  rw [orderedMap_mk R r h ⟨g, hg1, hg2, hg3, hg4⟩]
  exact (orderedMap_mk R r h' ⟨g, hg1, hg2, fun p hp q hq hpb hqb hpq hlt =>
    hg3 p hp q hq hpb hqb hpq ((hρ _ hpb _ hqb hpq).2 hlt), hg4⟩).symm

/-- **Link with the homomorphism of algebras**: if `j` carries different boundary edges into
different edges, then the induced map is the homomorphism of algebras induced by `j`, for every
order of the edges. -/
theorem orderedMap_eq_map (h : IsOrderedEmbedding o o' ρ j) (h' : IsEdgeEmbedding o o' j) :
    orderedMap h R r = (StatedSkein.map h' R r).toLinearMap := by
  refine Skein.StatedSkein.linearMap_ext o R r fun T => ?_
  obtain ⟨T', h₁, h₂⟩ := FunctorialitySanity.exists_image h' T
  refine (orderedMap_mk R r h ⟨fun _ => 0, contMDiff_const, fun _ _ _ _ _ => rfl,
    fun p _ q _ hpb hqb hpq hlt => ?_, ?_, fun l => ?_⟩).trans
      (FunctorialitySanity.map_mk R r h' T T' h₁ h₂).symm
  · exact absurd (h.2.2.2.2.1 _ hpb _ hqb (h'.2.2.2.2 _ hpb _ hqb hpq)) hlt.ne
  · rw [h₁]
    exact image_congr fun p _ => Prod.ext rfl (add_zero _).symm
  · rw [h₂]
    exact image_congr fun p _ => Prod.ext rfl (add_zero _).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space S] [SigmaCompactSpace S] in
/-- An embedding that carries different boundary edges into different edges needs no order. -/
theorem isOrderedEmbedding_const (h : IsEdgeEmbedding o o' j) :
    IsOrderedEmbedding o o' (fun _ => 0) j :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ _ _ _ _ => rfl,
    fun x hx y hy hxy _ => h.2.2.2.2 x hx y hy hxy⟩

end General

/-- The identity of the bigon keeps its edges apart, so no order is needed. -/
theorem isOrderedEmbedding_id :
    IsOrderedEmbedding Bigon.orientation Bigon.orientation (fun _ => 0) id :=
  isOrderedEmbedding_const ⟨contMDiff_id, Topology.IsEmbedding.id,
    Manifold.Orientation.Preserves.id _, fun _ hx => hx, fun _ _ _ _ hxy => hxy⟩

/-! ### The bigon in the half-plane -/

section HalfPlane

open CornerStrip

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The embedding of the bigon around the origin of the half-plane, with the left edge above the
right edge. -/
theorem isOrderedEmbedding_left :
    IsOrderedEmbedding Bigon.orientation halfPlaneOrientation (fun b => -(b.1 : ℝ)) bigonCorner :=
  have h := Bigon.isMarkedEmbedding_bigonCorner
  ⟨h.contMDiff, h.isOpenEmbedding.isEmbedding, h.preserves, h.boundary,
    Bigon.isEdgewiseConst_comp_fst Neg.neg, Bigon.separatesEdges_bigonCorner neg_injective⟩

/-- The same embedding with the right edge above the left edge. -/
theorem isOrderedEmbedding_right :
    IsOrderedEmbedding Bigon.orientation halfPlaneOrientation (fun b => (b.1 : ℝ)) bigonCorner :=
  have h := Bigon.isMarkedEmbedding_bigonCorner
  ⟨h.contMDiff, h.isOpenEmbedding.isEmbedding, h.preserves, h.boundary,
    Bigon.isEdgewiseConst_comp_fst id, Bigon.separatesEdges_bigonCorner Function.injective_id⟩

/-- **An order is needed**: both edges of the bigon go into the boundary line, so a constant
function does not order them. -/
theorem not_isOrderedEmbedding_const :
    ¬ IsOrderedEmbedding Bigon.orientation halfPlaneOrientation (fun _ => 0) bigonCorner := by
  rintro ⟨-, -, -, hb, -, h⟩
  have h0 : ((0 : Icc (0 : ℝ) 1), (0 : ℝ)) ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    (mem_boundary_strip_iff _).2 (Or.inl rfl)
  have h1 : ((1 : Icc (0 : ℝ) 1), (0 : ℝ)) ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    (mem_boundary_strip_iff _).2 (Or.inr rfl)
  have h2 := h _ h0 _ h1 (by
    rw [isPreconnected_boundary_halfPlane.connectedComponentIn (hb _ h0),
      isPreconnected_boundary_halfPlane.connectedComponentIn (hb _ h1)]) rfl
  rw [connectedComponentIn_boundary_strip h0, connectedComponentIn_boundary_strip h1] at h2
  exact zero_ne_one (α := ℝ) (h2.subset rfl)

/-- The class of the empty tangle of the half-plane is the unit. -/
theorem mk_emptyHalfPlaneTangle :
    Skein.StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) = 1 :=
  rfl

/-- Both edges of the bigon go into the boundary line of the half-plane. -/
theorem connectedComponentIn_bigonCorner {x y : Icc (0 : ℝ) 1 × ℝ}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (hy : y ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) :
    connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (bigonCorner x) =
      connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (bigonCorner y) := by
  have h := Bigon.isMarkedEmbedding_bigonCorner
  rw [isPreconnected_boundary_halfPlane.connectedComponentIn (h.boundary x hx),
    isPreconnected_boundary_halfPlane.connectedComponentIn (h.boundary y hy)]

/-- **The arc of the bigon in the half-plane, the left edge above the right edge.**  The ends of
the image are in positive order, and it has the value of a trivial arc: `r⁻¹` for the states
`(+, -)`, `-r⁻⁵` for the states `(-, +)`, and `0` for equal states. -/
theorem orderedMap_left_arcs :
    orderedMap isOrderedEmbedding_left R r (Bigon.arcs R r ![1] ![-1]) = ((r⁻¹ : Rˣ) : R) • 1 ∧
      orderedMap isOrderedEmbedding_left R r (Bigon.arcs R r ![-1] ![1]) =
        -(((r⁻¹) ^ 5 : Rˣ) : R) • 1 ∧
      ∀ s : ℤˣ, orderedMap isOrderedEmbedding_left R r (Bigon.arcs R r ![s] ![s]) = 0 := by
  have key : ∀ s t : ℤˣ, orderedMap isOrderedEmbedding_left R r (Bigon.arcs R r ![s] ![t]) =
      arcCoeff r s t • 1 := fun s t => by
    obtain ⟨T', hT'⟩ :=
      exists_isOrderedImage isOrderedEmbedding_left (Bigon.arcs.tangle 1 ![s] ![t])
    refine (orderedMap_mk R r isOrderedEmbedding_left hT').trans ?_
    obtain ⟨g, hg1, -, hg3, hg4, hg5⟩ := hT'
    refine Bigon.mk_image_arcs_of_left_above R r hg1 hg4 hg5 fun p hp q hq hp1 hq1 => ?_
    have hpb := (mem_boundary_strip_iff p.1).2 (Or.inr hp1)
    have hqb := (mem_boundary_strip_iff q.1).2 (Or.inl hq1)
    refine hg3 p hp q hq hpb hqb (connectedComponentIn_bigonCorner hpb hqb) ?_
    show -(p.1.1 : ℝ) < -(q.1.1 : ℝ)
    rw [hp1, hq1]
    norm_num
  refine ⟨key 1 (-1), (key (-1) 1).trans ?_, fun s => (key s s).trans ?_⟩
  · rw [arcCoeff, if_neg (by decide), if_neg (by decide)]
  · rw [arcCoeff, if_pos rfl, zero_smul]

/-- **The same arc with the right edge above the left edge.**  Its ends are in negative order, and
the values are different: `r` for the states `(+, -)`, `-r⁵` for the states `(-, +)`, and `0` for
equal states. -/
theorem orderedMap_right_arcs :
    orderedMap isOrderedEmbedding_right R r (Bigon.arcs R r ![1] ![-1]) = (r : R) • 1 ∧
      orderedMap isOrderedEmbedding_right R r (Bigon.arcs R r ![-1] ![1]) =
        -((r ^ 5 : Rˣ) : R) • 1 ∧
      ∀ s : ℤˣ, orderedMap isOrderedEmbedding_right R r (Bigon.arcs R r ![s] ![s]) = 0 := by
  have key : ∀ s t : ℤˣ, orderedMap isOrderedEmbedding_right R r (Bigon.arcs R r ![s] ![t]) =
      (-((r ^ 6 : Rˣ) : R) * arcCoeff r t s) • 1 := fun s t => by
    obtain ⟨T', hT'⟩ :=
      exists_isOrderedImage isOrderedEmbedding_right (Bigon.arcs.tangle 1 ![s] ![t])
    refine (orderedMap_mk R r isOrderedEmbedding_right hT').trans ?_
    obtain ⟨g, hg1, -, hg3, hg4, hg5⟩ := hT'
    refine Bigon.mk_image_arcs_of_right_above R r hg1 hg4 hg5 fun p hp q hq hp1 hq1 => ?_
    have hpb := (mem_boundary_strip_iff p.1).2 (Or.inl hp1)
    have hqb := (mem_boundary_strip_iff q.1).2 (Or.inr hq1)
    refine hg3 p hp q hq hpb hqb (connectedComponentIn_bigonCorner hpb hqb) ?_
    show (p.1.1 : ℝ) < (q.1.1 : ℝ)
    rw [hp1, hq1]
    norm_num
  refine ⟨(key 1 (-1)).trans (congrArg (· • 1) ?_), (key (-1) 1).trans (congrArg (· • 1) ?_),
    fun s => (key s s).trans ?_⟩
  · rw [arcCoeff, if_neg (by decide), if_neg (by decide), neg_mul_neg, ← Units.val_mul]
    congr 1
    group
  · rw [arcCoeff, if_neg (by decide), if_pos rfl, neg_mul, ← Units.val_mul]
    congr 2
    group
  · rw [arcCoeff, if_pos rfl, mul_zero, zero_smul]

/-- Over the field with nine elements `𝔽₃[i]`, with `r = i`: the value of the arc with the states
`(+, -)` for the left edge above the right edge is `i⁻¹`. -/
theorem orderedMap_arcs_F9 (h : IsOrderedEmbedding Bigon.orientation halfPlaneOrientation
      (fun b => -(b.1 : ℝ)) bigonCorner) :
    orderedMap h F9 F9.i (Bigon.arcs F9 F9.i ![1] ![-1]) = ((F9.i⁻¹ : F9ˣ) : F9) • 1 :=
  (orderedMap_left_arcs F9 F9.i).1

/-- **The order matters.**  Over the field with nine elements `𝔽₃[i]`, with `r = i`, the two orders
of the edges of the bigon give different maps. -/
theorem orderedMap_left_ne_right :
    orderedMap isOrderedEmbedding_left F9 F9.i ≠ orderedMap isOrderedEmbedding_right F9 F9.i := by
  intro h
  have h1 := DFunLike.congr_fun h (Bigon.arcs F9 F9.i ![1] ![-1])
  rw [(orderedMap_left_arcs F9 F9.i).1, (orderedMap_right_arcs F9 F9.i).1] at h1
  have h2 : ((F9.i⁻¹ : F9ˣ) : F9) = F9.i :=
    Skein.StatedSkein.eq_of_smul_mk_emptyHalfPlaneTangle h1
  have h3 : (F9.i : F9) * ((F9.i⁻¹ : F9ˣ) : F9) = 1 := F9.i.mul_inv
  rw [h2, ← sq, F9.i_sq] at h3
  exact one_ne_zero (α := F9) (by linear_combination F9.three_eq_zero + h3)

/-- **Not a homomorphism of algebras.**  Over the same field the map for the left edge above the
right edge does not respect the products. -/
theorem not_forall_orderedMap_mul :
    ¬ ∀ x y, orderedMap isOrderedEmbedding_left F9 F9.i (x * y) =
      orderedMap isOrderedEmbedding_left F9 F9.i x *
        orderedMap isOrderedEmbedding_left F9 F9.i y := by
  intro h
  have h1 := congrArg (orderedMap isOrderedEmbedding_left F9 F9.i)
    (BigonGeneratorTest.alpha_relations F9 F9.i).2.2.2.2.2.1
  obtain ⟨hb, hc, ha⟩ := orderedMap_left_arcs F9 F9.i
  rw [BigonGeneratorTest.alpha_eq_arcs, BigonGeneratorTest.alpha_eq_arcs,
    BigonGeneratorTest.alpha_eq_arcs, BigonGeneratorTest.alpha_eq_arcs, Units.smul_def, map_sub,
    map_smul, h, h, ha, zero_mul, hb, hc, orderedMap_one, zero_sub, smul_mul_smul_comm, mul_one,
    smul_smul, ← neg_smul] at h1
  have h2 := Skein.StatedSkein.eq_of_smul_mk_emptyHalfPlaneTangle (h1.trans (one_smul F9 _).symm)
  have e4 : F9.i ^ 4 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination ((F9.i : F9) ^ 2 - 1) * F9.i_sq)
  have e5 : F9.i⁻¹ ^ 5 = F9.i⁻¹ :=
    (pow_succ F9.i⁻¹ 4).trans (by rw [inv_pow, e4, inv_one, one_mul])
  rw [e4, e5, inv_one, Units.val_one, one_mul, mul_neg, neg_neg] at h2
  have h3 : (F9.i : F9) * ((F9.i⁻¹ : F9ˣ) : F9) = 1 := F9.i.mul_inv
  have h4 : (-1 : F9) = 1 := by
    linear_combination ((F9.i : F9) * ((F9.i⁻¹ : F9ˣ) : F9) + 1) * h3 - (F9.i : F9) ^ 2 * h2 -
      F9.i_sq
  exact one_ne_zero (α := F9) (by linear_combination F9.three_eq_zero + h4)

end HalfPlane

end Published2.StatedSkein.OrderedEmbeddingSanity
