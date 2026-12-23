/-
Tests of the inclusions of the faces of a bordism with corners.
-/
import Canon.Bordism.TwoMappingCylinder
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Published2.Bordism.BoundaryInclusion
import Canon.Published2.TwoBordism.Faces

/-!
# Tests of the inclusions of the faces

The two inclusions are injective, their images cover the boundary and meet in the corners as the
ends of `S` and `T` and the ends of the cylinders do, and the faces of the cylinder `[0, 1] × S` are
`{0} × S`, `{1} × S` and `[0, 1] × ∂S`.
-/

namespace Published2.TwoBordism.FacesSanity

open scoped Manifold ContDiff
open Set Function BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- **Property.** The inclusion of the horizontal boundary is injective. -/
theorem injective_horizontalInclusion (W : BordismB.TwoBordism S T) :
    Injective (horizontalInclusion W) := by
  rintro (p | p) (q | q) h
  · exact congrArg Sum.inl (congrArg Prod.snd (W.injective_sourceCollar h))
  · exact (Set.disjoint_range_iff.1 W.disjoint_range_sourceCollar_targetCollar _ _ h).elim
  · exact (Set.disjoint_range_iff.1 W.disjoint_range_sourceCollar_targetCollar _ _ h.symm).elim
  · exact congrArg Sum.inr (congrArg Prod.snd (W.injective_targetCollar h))

/-- **Property.** The inclusion of the vertical boundary is injective. -/
theorem injective_verticalInclusion (W : BordismB.TwoBordism S T) :
    Injective (verticalInclusion W) := by
  rintro (p | p) (q | q) h
  · exact congrArg Sum.inl (congrArg Prod.snd (W.injective_inCollar h))
  · exact (Set.disjoint_range_iff.1 W.disjoint_range_inCollar_outCollar _ _ h).elim
  · exact (Set.disjoint_range_iff.1 W.disjoint_range_inCollar_outCollar _ _ h.symm).elim
  · exact congrArg Sum.inr (congrArg Prod.snd (W.injective_outCollar h))

/-- The collar of a face over the height zero is the inclusion of the face. -/
private theorem image_collar {X Y : Type*} (c : EuclideanHalfSpace 1 × X → Y) :
    c '' {p | p.1.1 0 = 0} = range fun x => c (Manifold.halfLineMk 0, x) := by
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  ext y
  constructor
  · rintro ⟨⟨t, x⟩, ht, rfl⟩
    exact ⟨x, congrArg (fun s => c (s, x)) (Manifold.halfLine_ext (h0.trans ht.symm))⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, h0, rfl⟩

/-- **Property.** The boundary is the union of the horizontal and the vertical boundary. -/
theorem range_union_range (W : BordismB.TwoBordism S T) :
    range (horizontalInclusion W) ∪ range (verticalInclusion W) =
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier := by
  rw [W.boundary_eq, image_collar, image_collar, image_collar, image_collar]
  exact congrArg₂ _ (Set.Sum.elim_range _ _) (Set.Sum.elim_range _ _)

/-- **Property.** The source meets the sides in the corners `{0} × M` and `{0} × N`, as the ends
of `S` and the bottoms of the two cylinders. -/
theorem horizontalInclusion_source_corner (W : BordismB.TwoBordism S T) (x : M.carrier)
    (y : N.carrier) :
    horizontalInclusion W (Sum.inl (S.inEnd x)) =
        verticalInclusion W (Sum.inl ((cylinder M).inEnd x)) ∧
      horizontalInclusion W (Sum.inl (S.outEnd y)) =
        verticalInclusion W (Sum.inr ((cylinder N).inEnd y)) := by
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨δ, hδ, h'⟩ := W.exists_sourceCollar_outCollar
  exact ⟨h _ _ x (h0.trans_lt hε) (h0.trans_lt hε), h' _ _ y (h0.trans_lt hδ) (h0.trans_lt hδ)⟩

/-- **Property.** The target meets the sides in the corners `{1} × M` and `{1} × N`, as the ends
of `T` and the tops of the two cylinders. -/
theorem horizontalInclusion_target_corner (W : BordismB.TwoBordism S T) (x : M.carrier)
    (y : N.carrier) :
    horizontalInclusion W (Sum.inr (T.inEnd x)) =
        verticalInclusion W (Sum.inl ((cylinder M).outEnd x)) ∧
      horizontalInclusion W (Sum.inr (T.outEnd y)) =
        verticalInclusion W (Sum.inr ((cylinder N).outEnd y)) := by
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
  obtain ⟨δ, hδ, h'⟩ := W.exists_targetCollar_outCollar
  exact ⟨h _ _ x (h0.trans_lt hε) (h0.trans_lt hε), h' _ _ y (h0.trans_lt hδ) (h0.trans_lt hδ)⟩

/-- **Example.** The source of the cylinder `[0, 1] × S` is `{0} × S`, and its target is
`{1} × S`. -/
theorem horizontalInclusion_cylinder (S : BordismB M N) (p : S.carrier) :
    horizontalInclusion (BordismB.TwoBordism.cylinder S) (Sum.inl p) = (⟨0, by simp⟩, p) ∧
      horizontalInclusion (BordismB.TwoBordism.cylinder S) (Sum.inr p) = (⟨1, by simp⟩, p) :=
  ⟨Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2 (by simp))) rfl,
    Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2 (by simp))) rfl⟩

/-- **Example.** The sides of the cylinder `[0, 1] × S` are `[0, 1] × M` and `[0, 1] × N`. -/
theorem verticalInclusion_cylinder (S : BordismB M N) (p : (cylinder M).carrier)
    (q : (cylinder N).carrier) :
    verticalInclusion (BordismB.TwoBordism.cylinder S) (Sum.inl p) =
        ((cylinderDiffeomorph M p).1, S.inEnd (cylinderDiffeomorph M p).2) ∧
      verticalInclusion (BordismB.TwoBordism.cylinder S) (Sum.inr q) =
        ((cylinderDiffeomorph N q).1, S.outEnd (cylinderDiffeomorph N q).2) :=
  ⟨rfl, rfl⟩

/-- **Non-example.** The middle of the cylinder `[0, 1] × S` over a point outside the boundary of
`S` lies on no face. -/
theorem middle_notMem (S : BordismB M N) (p : S.carrier)
    (hp : p ∉ range (Bordism.boundaryInclusion S)) :
    ((⟨1 / 2, by norm_num, by norm_num⟩, p) : Icc (0 : ℝ) 1 × S.carrier) ∉
      range (horizontalInclusion (BordismB.TwoBordism.cylinder S)) ∪
        range (verticalInclusion (BordismB.TwoBordism.cylinder S)) := by
  rintro (⟨q | q, h⟩ | ⟨q | q, h⟩)
  · rw [(horizontalInclusion_cylinder S q).1] at h
    simpa using congrArg (fun z => (z.1 : ℝ)) h
  · rw [(horizontalInclusion_cylinder S q).2] at h
    have := congrArg (fun z => (z.1 : ℝ)) h
    norm_num at this
  · exact hp ⟨Sum.inl _, congrArg Prod.snd h⟩
  · exact hp ⟨Sum.inr _, congrArg Prod.snd h⟩

/-- **Property.** A bordism equivalent to `W` has the same faces. -/
theorem exists_comp_inclusion_eq {W W' : BordismB.TwoBordism S T} (h : W.Equiv W') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
      (∀ p, ψ (horizontalInclusion W p) = horizontalInclusion W' p) ∧
        ∀ p, ψ (verticalInclusion W p) = verticalInclusion W' p := by
  obtain ⟨ψ, -, ε, hε, hS, hT, hM, hN⟩ := h
  have h0 : (Manifold.halfLineMk 0).1 0 < ε :=
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε
  refine ⟨ψ, ?_, ?_⟩
  · rintro (p | p)
    · exact hS (_, p) h0
    · exact hT (_, p) h0
  · rintro (p | p)
    · exact hM (_, p) h0
    · exact hN (_, p) h0

end Published2.TwoBordism.FacesSanity
