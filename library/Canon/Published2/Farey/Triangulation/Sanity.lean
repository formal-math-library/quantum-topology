import Canon.Lemmas.Links2.Farey.Geodesic
import Canon.Published2.Farey.Edge
import Canon.Published2.Farey.Triangulation
import Canon.Skein.Teichmuller.FockGoncharov.Surface

/-!
# Tests for the Farey triangulation of a quotient of the upper half plane

For a subgroup without elements of finite order, apart from `1` and `-1`, the quotient is glued from
ideal triangles along the edges. If the subgroup also has finite index, the edges are those of an
ideal triangulation of the quotient, and its faces are the images of the triangles of the Farey
tessellation. The sphere with three punctures has three edges. The quotient by the whole modular
group has a single edge, which is folded in two.
-/

namespace Published2.FareyTriangulationTests

open Published2.Farey Published2.Farey.Tessellation FareySet FareySet.Modular UpperHalfPlane
open scoped MatrixGroups

variable {Γ : Subgroup SL(2, ℤ)}

/-- The edges are the images of the geodesics between the cusps that span an edge of the Farey
tessellation. -/
theorem mem_triangulation_iff {A : Set (MulAction.orbitRel.Quotient Γ ℍ)} :
    A ∈ triangulation Γ ↔ ∃ x y : Cusp, IsEdge x y ∧ Quotient.mk _ '' geodesic x y = A := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g • infty, g • ofRat 0, ?_, image_geodesic Γ g⟩
    rw [IsEdge, abs_det_vec_smul, vec_infty, vec_ofRat]
    simp [det]
  · rintro ⟨x, y, h, rfl⟩
    obtain ⟨g, rfl, rfl⟩ := exists_smul_infty_zero h
    exact ⟨g, (image_geodesic Γ g).symm⟩

/-- Different edges are disjoint. -/
theorem pairwiseDisjoint_triangulation : (triangulation Γ).PairwiseDisjoint id := by
  rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩ hne
  exact Set.disjoint_left.2 fun q h h' => hne (arc_eq_of_mem Γ h h')

/-- The quotient by a subgroup without elements of finite order, apart from `1` and `-1`, is glued
from ideal triangles along the edges. -/
theorem exists_homeomorph (hΓ : ∀ g ∈ Γ, IsOfFinOrder g → g = 1 ∨ g = -1) :
    ∃ (F : Type) (side : F → Fin 3 → triangulation Γ)
      (h : Surface.IdealRealization side ≃ₜ MulAction.orbitRel.Quotient Γ ℍ),
        (∀ e, ∃ f k, side f k = e) ∧ ∀ f k (x : Surface.idealTriangle), x.1 (k + 2) = 0 →
          h (Surface.IdealRealization.mk side f x) ∈ (side f k).1 :=
  ⟨_, side Γ, quotientHomeomorph hΓ, exists_side_eq Γ, fun f k _ => facePoint_mem_side f k⟩

/-- When the subgroup also has finite index, the edges are those of an ideal triangulation of the
quotient. Its faces are the images of the triangles of the Farey tessellation, and none of its edges
lies on a boundary. -/
theorem exists_idealTriangulation [Γ.FiniteIndex]
    (hΓ : ∀ g ∈ Γ, IsOfFinOrder g → g = 1 ∨ g = -1) :
    ∃ (F : Type) (T : Surface.IdealTriangulation (MulAction.orbitRel.Quotient Γ ℍ) F
      (triangulation Γ)), (∀ e, T.edgeSet e = e ∧ ¬ T.IsBoundaryEdge e) ∧
        Set.range T.faceSet = Set.range fun g : SL(2, ℤ) =>
          (fun z : ℍ => Quotient.mk _ (g • z)) '' Teichmuller.standardTriangle := by
  refine ⟨_, idealTriangulation hΓ, fun e => ⟨edgeSet_idealTriangulation hΓ e, ?_⟩, ?_⟩
  · rintro ⟨p, rfl, hp⟩
    obtain ⟨q, hq, h⟩ := exists_ne_side_eq hΓ p
    exact hq (hp q h)
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      exact ⟨Quotient.out f, (faceSet_idealTriangulation hΓ _).symm.trans
        (congrArg _ (DoubleCoset.out_eq' _ _ f))⟩
    · rintro _ ⟨g, rfl⟩
      exact ⟨_, faceSet_idealTriangulation hΓ g⟩

/-- The quotient by the whole modular group has a single edge. The rotation `z ↦ -1 / z` turns the
imaginary axis over, and the edge is the image of one half of it. -/
theorem triangulation_top : triangulation (⊤ : Subgroup SL(2, ℤ)) =
    {Quotient.mk _ '' {z : ℍ | z.re = 0 ∧ 1 ≤ z.im}} := by
  have h (g : SL(2, ℤ)) : arc ⊤ g = Quotient.mk _ '' {z : ℍ | z.re = 0 ∧ 1 ≤ z.im} := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases le_total 1 z.im with h | h
      · exact ⟨z, ⟨hz, h⟩, (mk_smul_eq ⊤ (Subgroup.mem_top g) z).symm⟩
      · refine ⟨ModularGroup.S • z, ⟨re_S_smul hz, ?_⟩, ?_⟩
        · have hz' : (z : ℂ).re = 0 := hz
          have h' : (z : ℂ).im ≤ 1 := h
          have hi : 0 < (z : ℂ).im := z.im_pos
          rw [modular_S_smul]
          change 1 ≤ (-(z : ℂ))⁻¹.im
          rw [Complex.inv_im, Complex.normSq_neg, Complex.neg_im, neg_neg,
            le_div_iff₀ (Complex.normSq_pos.2 z.ne_zero), Complex.normSq_apply, hz']
          nlinarith
        · exact (mk_smul_eq ⊤ (Subgroup.mem_top _) z).trans
            (mk_smul_eq ⊤ (Subgroup.mem_top g) z).symm
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz.1, mk_smul_eq ⊤ (Subgroup.mem_top g) z⟩
  exact Set.Subset.antisymm (Set.range_subset_iff.2 h) (Set.singleton_subset_iff.2 ⟨1, h 1⟩)

/-- An ideal triangulation of a surface that is given by a labelling of the pairs of cusps, and
whose lifted edges are the edges of the Farey tessellation, has the edges of the Farey
triangulation: the label of a pair of cusps belongs to the image of the geodesic between them. -/
theorem exists_equiv_of_isEdge_iff {S E ι : Type*} [TopologicalSpace S] [TopologicalSpace E]
    [SimplyConnectedSpace E] [MulAction Γ E] {p : E → S} {cusp : Cusp → Filter E}
    (T : IdealTriangulation Γ p cusp ι) (h : ∀ x y, T.IsEdge s(x, y) ↔ IsEdge x y) :
    ∃ e : ι ≃ triangulation Γ, ∀ x y i, T.label s(x, y) = some i →
      (e i : Set (MulAction.orbitRel.Quotient Γ ℍ)) = Quotient.mk _ '' geodesic x y :=
  exists_equiv_arc T h

/-- The Sanov group has no elements of finite order. The quotient by it, the sphere with three
punctures, has three edges. -/
theorem card_triangulation_sanov : (∀ g ∈ sanov, IsOfFinOrder g → g = 1 ∨ g = -1) ∧
    Nat.card (triangulation sanov) = 3 := by
  refine ⟨fun g hg h => ?_, ?_⟩
  · obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact Or.inl (congrArg Subtype.val
      ((isFareyAction_iff sanov).1 inferInstance ⟨g, hg⟩ n hn.ne' (Subtype.ext h)))
  · obtain ⟨e, -⟩ := exists_equiv_of_isEdge_iff thricePuncturedSphere
      fun x y => isEdge_ofFareyLabel _ _ _ _ _ _ x y
    rw [← Nat.card_congr e, Nat.card_fin]

/-- The Farey tessellation of the upper half plane itself has infinitely many edges. -/
theorem infinite_triangulation_bot : (triangulation (⊥ : Subgroup SL(2, ℤ))).Infinite := by
  obtain ⟨e, -⟩ := exists_edge_equiv ⊥
  have := infinite_edge_bot
  exact Set.infinite_coe_iff.1 (Infinite.of_injective e e.injective)

/-- The half circle between `-1` and `1` is not an edge of the Farey tessellation. -/
theorem image_circle_notMem : Quotient.mk _ '' {z : ℍ | ‖(z : ℂ)‖ = 1} ∉
    triangulation (⊥ : Subgroup SL(2, ℤ)) := by
  rintro ⟨g, h⟩
  replace h : arc ⊥ g = _ := h
  have h0 (z : ℍ) (hz : ‖(z : ℂ)‖ = 1) : Quotient.mk _ z ∈ arc ⊥ g := h ▸ ⟨z, hz, rfl⟩
  have h1 : arc ⊥ g = arc ⊥ 1 :=
    arc_eq_of_mem ⊥ (h0 I (by simp)) ⟨I, I_re, congrArg _ (one_smul _ _)⟩
  obtain ⟨z, hz, e⟩ := h1 ▸ h0 ⟨⟨3 / 5, 4 / 5⟩, by norm_num⟩ (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num)
  obtain ⟨γ, hγ⟩ := Quotient.exact e
  obtain rfl : γ = 1 := Subsingleton.elim _ _
  have h2 : z.re = 3 / 5 := by
    have := congrArg UpperHalfPlane.re hγ
    simpa using this.symm
  exact absurd (h2.symm.trans hz) (by norm_num)

/-- The edges are the images in the quotient of the edges in `UpperHalfPlane.fareyEdges`. -/
theorem triangulation_eq_quotientFareyEdges :
    triangulation Γ = UpperHalfPlane.quotientFareyEdges Γ := by
  rw [UpperHalfPlane.quotientFareyEdges, UpperHalfPlane.fareyEdges, ← Set.range_comp]
  exact congrArg Set.range (funext fun g => (Set.image_image _ _ _).symm)

end Published2.FareyTriangulationTests
