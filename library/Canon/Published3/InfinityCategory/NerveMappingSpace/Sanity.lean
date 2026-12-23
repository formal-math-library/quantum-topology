/-
Tests for the mapping spaces of a coherent nerve.
-/
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Published3.InfinityCategory.NerveMappingSpace

/-!
# Tests for the mapping spaces of a coherent nerve

The comparison map and the isomorphism are computed on vertices and edges.

* The vertex `f` of `Map(X, Y)` corresponds to the edge of `f`.
* An edge `e` of `Map(X, Y)` with end `g` corresponds to the triangle with the edges `𝟙 X` and `g`
  and the homotopy `e`.
-/

namespace Published3.NerveMappingSpaceSanity

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite CoherentNerve InfinityFoundations
open PartialOrder coherentNerve twistedSimplex Links Links.ConstantBase

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}

private theorem value_edge (f : X ⟶ Y) {d} (p : (Chains (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩).obj d) :
    value ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) p = ⟨X, Y, constSimplex f d⟩ :=
  rfl

private theorem value_triangle {g : X ⟶ Y} {e : (sHom X Y) _⦋1⦌}
    (he : (sHom X Y).δ 0 e = homEquiv' X Y (𝟙 X ≫ g)) {d}
    (p : (Chains (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩).obj d) :
    value (triangle (𝟙 X) g e he) p =
      ⟨X, Y, (sHom X Y).map (pathIndicator ⟨1⟩ (m := d.unop.len) p).op e⟩ := by
  refine congrArg (fun q => (⟨X, Y, q⟩ : Σ X Y : C, (sHom X Y).obj d)) ?_
  conv_lhs => rw [chain_eq_map_mk₁_shortToLong d p]
  exact (NatTrans.naturality_apply _ _ _).trans (congrArg _ (twoCell_triangle (𝟙 X) g e he))

open Classical in
private theorem indicator_eq_largest (I : NonemptyFiniteChains (ULift.{v} (Fin 2))) :
    (if (⟨1⟩ : ULift.{v} (Fin 3)) ∈ ((pathThrough ⦋1⦌).obj I).I then (1 : Fin 2) else 0) =
      largest 1 I := by
  have mem : ⟨largest 1 I⟩ ∈ I.finset := Finset.max'_mem _ I.nonempty
  split_ifs with h
  · rcases h with (h | h) | ⟨i, hi, h⟩
    · exact absurd (congrArg ULift.down h) (by decide : (1 : Fin 3) ≠ 0)
    · exact absurd (congrArg ULift.down h) (by decide : (1 : Fin 3) ≠ 2)
    · obtain rfl : i = ⟨1⟩ := ULift.ext _ _ (Fin.castSucc_injective 2 (congrArg ULift.down h))
      exact (Fin.last_le_iff.1 (Finset.le_max' _ _ hi)).symm
  · by_contra h'
    have h' : largest 1 I = 1 := Fin.eq_one_of_ne_zero _ (Ne.symm h')
    exact h (.inr ⟨_, mem, ULift.ext _ _ (congrArg Fin.castSucc h')⟩)

/-- Example: the isomorphism sends the edge of a map `f` of `C` to the vertex `f` of `Map(X, Y)`. -/
theorem rightMappingSpaceIso_edge (f : X ⟶ Y)
    {s : (rightMappingSpace (vertexOf X) (vertexOf Y)) _⦋0⦌}
    (hs : rightCone s = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :
    ((rightMappingSpaceIso (vertexOf X) (vertexOf Y)).hom.app (op ⦋0⦌) s).down =
      lastVertex.app ⦋0⦌ ≫ SSet.yonedaEquiv.symm (homEquiv' X Y f) := by
  refine SSet.hom_ext fun d => ?_
  ext ⟨σ⟩
  refine eq_of_mk_eq ((mk_subdivisionMap s σ).trans ?_)
  rw [hs]
  refine (value_edge f _).trans ?_
  exact congrArg (fun q => (⟨X, Y, (sHom X Y).map (Quiver.Hom.op q) (homEquiv' X Y f)⟩ :
    Σ X Y : C, (sHom X Y).obj d)) (Subsingleton.elim _ _)

/-- Example: the isomorphism sends the triangle of a homotopy `e` to the edge `e` of `Map(X, Y)`. -/
theorem rightMappingSpaceIso_triangle {g : X ⟶ Y} {e : (sHom X Y) _⦋1⦌}
    (he : (sHom X Y).δ 0 e = homEquiv' X Y (𝟙 X ≫ g))
    {s : (rightMappingSpace (vertexOf X) (vertexOf Y)) _⦋1⦌}
    (hs : rightCone s = triangle (𝟙 X) g e he) :
    ((rightMappingSpaceIso (vertexOf X) (vertexOf Y)).hom.app (op ⦋1⦌) s).down =
      lastVertex.app ⦋1⦌ ≫ SSet.yonedaEquiv.symm e := by
  refine SSet.hom_ext fun d => ?_
  ext ⟨σ⟩
  refine eq_of_mk_eq ((mk_subdivisionMap s σ).trans ?_)
  rw [hs]
  refine (value_triangle he _).trans ?_
  exact congrArg (fun q => (⟨X, Y, (sHom X Y).map (Quiver.Hom.op q) e⟩ :
    Σ X Y : C, (sHom X Y).obj d)) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l => indicator_eq_largest (σ.obj l))))

open AugmentedSimplexCategory (inl' inr')

private theorem comp_inv_app {A B K : SSet.{w}} (i : A ≅ B) (p : K ⟶ B) {d} {k : K.obj d}
    {s : A.obj d} (h : i.hom.app d s = p.app d k) : (p ≫ i.inv).app d k = s :=
  (congrArg (i.inv.app d) h.symm).trans (Iso.hom_inv_id_app_apply i d s)

private theorem toRightMappingSpace_eq {x y : (SimplicialNerve C) _⦋0⦌} {n : SimplexCategory}
    {s : (rightMappingSpace x y).obj (op n)} {k : (sHom (x.obj ⟨⟨0⟩⟩) (y.obj ⟨⟨0⟩⟩)).obj (op n)}
    (h : ((rightMappingSpaceIso x y).hom.app (op n) s).down =
      lastVertex.app n ≫ SSet.yonedaEquiv.symm k) :
    (toRightMappingSpace x y).app (op n) ⟨k⟩ = s :=
  comp_inv_app (rightMappingSpaceIso x y) (precompLastVertex _) (ULift.ext _ _ h)

private theorem vertex_ext {v w : (SimplicialNerve C) _⦋0⦌} (h : v.obj ⟨⟨0⟩⟩ = w.obj ⟨⟨0⟩⟩) :
    v = w :=
  (eq_vertexOf_obj v).trans ((congrArg vertexOf h).trans (eq_vertexOf_obj w).symm)

/-- Example: the comparison map sends the vertex `f` of `Map(X, Y)` to the edge of `f`. -/
theorem rightCone_toRightMappingSpace_edge (f : X ⟶ Y) :
    rightCone ((toRightMappingSpace (vertexOf X) (vertexOf Y)).app (op ⦋0⦌) ⟨homEquiv' X Y f⟩) =
      (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  have h₁ : (SimplicialNerve C).map (inr' ⦋0⦌ ⦋0⦌).op
      ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = vertexOf Y :=
    vertex_ext rfl
  have h₂ : (SimplicialNerve C).map (inl' ⦋0⦌ ⦋0⦌).op
      ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        (SimplicialNerve C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (vertexOf X) :=
    vertex_ext rfl
  obtain ⟨s, hs⟩ := exists_rightCone_eq _ h₁ h₂
  rw [← hs, toRightMappingSpace_eq (rightMappingSpaceIso_edge f hs)]

/-- Example: the comparison map sends an edge `e` of `Map(X, Y)` to the triangle of `e`. -/
theorem rightCone_toRightMappingSpace_triangle {g : X ⟶ Y} {e : (sHom X Y) _⦋1⦌}
    (he : (sHom X Y).δ 0 e = homEquiv' X Y (𝟙 X ≫ g)) :
    rightCone ((toRightMappingSpace (vertexOf X) (vertexOf Y)).app (op ⦋1⦌) ⟨e⟩) =
      triangle (𝟙 X) g e he := by
  have h₁ : (SimplicialNerve C).map (inr' ⦋1⦌ ⦋0⦌).op (triangle (𝟙 X) g e he) = vertexOf Y :=
    vertex_ext rfl
  have h₂ : (SimplicialNerve C).map (inl' ⦋1⦌ ⦋0⦌).op (triangle (𝟙 X) g e he) =
      (SimplicialNerve C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (vertexOf X) := by
    have h : inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ 2 := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => by fin_cases i <;> rfl))
    rw [h]
    refine (δ_two_triangle (𝟙 X) g e he).trans (Eq.trans ?_ (NatTrans.naturality_apply (ofNerve C)
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ X)))
    exact congrArg ((ofNerve C).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  obtain ⟨s, hs⟩ := exists_rightCone_eq _ h₁ h₂
  rw [← hs, toRightMappingSpace_eq (rightMappingSpaceIso_triangle he hs)]

end Published3.NerveMappingSpaceSanity
