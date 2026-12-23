/-
Tests for the morphisms of extended surfaces.
-/
import Canon.Bordism.Extended.Sanity
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Canon.Lemmas.Links2.ExtendedSurface.MappingCylinder
import Canon.Published2.ExtendedSurface.Basic

/-!
# Tests for the morphisms of extended surfaces

* An orientation-preserving diffeomorphism is an isomorphism exactly when its mapping cylinder
  carries the one Lagrangian subspace to the other, and exactly when the one is the pull-back of the
  other.  On the 2-sphere all these diffeomorphisms are isomorphisms, and so is the exchange of the
  two sides of a disjoint union.  The identity onto a surface with the opposite orientation is none.
  The identity of the torus does not preserve two different lines, and the Dehn twist carries the
  line of `dx + dy` to the line of `dx` but not to itself.
* Two extended bordisms give the same morphism exactly when their bordisms are equivalent and
  their weights are equal, and every morphism is that of an extended bordism.  The 3-spheres of
  different weights give different endomorphisms of the empty extended surface.
* **Composition is gluing**: the composite of the morphisms of `W₁` and `W₂` is the morphism of `X`
  exactly when `X` is a gluing of the extended bordisms `W₁` and `W₂`, in the sense of
  `BordismB.ExtendedBordismB.IsGluing`.
* On the torus with the lines of `dx`, of `dy` and of `dx + dy` the gluing defect of the two
  cylinders is `-1`, and their composite has the weight `1`.  In the opposite order the defect is
  `1`.  The defect is zero when the middle surface is a 2-sphere, and when one of the two
  morphisms is a cylinder over an extended surface.
* The disjoint union of the morphisms of two extended bordisms is the morphism of their disjoint
  union.
-/

noncomputable section

namespace Published2.ExtendedSurface.BasicSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Manifold.FlatTorus

variable {S T U : ExtendedSurface}

section IsIsomorphism

/-- An orientation-preserving diffeomorphism is an isomorphism exactly when its mapping cylinder
carries the Lagrangian subspace of the source forwards to that of the target. -/
theorem isIsomorphism_iff_pushLagrangian
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    IsIsomorphism S T f.toHomeomorph ↔
      (ExtendedBordismB.mappingCylinder f hf).toBordismB.pushLagrangian S.lagrangian =
        T.lagrangian := by
  rw [(ExtendedBordismB.mappingCylinder_pushLagrangian_pullLagrangian f hf _ T.lagrangian).1]
  exact ⟨fun h => h.comap_lagrangian, fun h => isIsomorphism_toHomeomorph hf h⟩

/-- A diffeomorphism is an isomorphism exactly when it preserves orientation and the pull-backs of
the classes in the Lagrangian subspace of the target are the classes in that of the source. -/
theorem isIsomorphism_iff_map (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) :
    IsIsomorphism S T f.toHomeomorph ↔ S.surface.orientation.Preserves T.surface.orientation f ∧
      T.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian := by
  have hs := surjective_map_diffeomorph f
  have hi : Function.Injective (singularCohomologyB.map ℝ ℝ 1
      (⟨f, f.continuous⟩ : C(S.surface.carrier, T.surface.carrier))) := by
    refine Function.LeftInverse.injective
      (g := singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩) fun c => ?_
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    have hid : (⟨f, f.continuous⟩ : C(S.surface.carrier, T.surface.carrier)).comp
        (⟨f.symm, f.symm.continuous⟩ : C(T.surface.carrier, S.surface.carrier)) =
        ContinuousMap.id T.surface.carrier := ContinuousMap.ext f.apply_symm_apply
    rw [hid, singularCohomologyB.map_id, LinearMap.id_apply]
  constructor
  · intro h
    exact ⟨h.preserves_coe, by
      rw [← h.comap_lagrangian]
      exact Submodule.map_comap_eq_of_surjective hs _⟩
  · rintro ⟨hf, h⟩
    exact isIsomorphism_toHomeomorph hf (by rw [← h, Submodule.comap_map_eq_of_injective hi])

/-- The isomorphisms from the 2-sphere to itself are the homeomorphisms which preserve
orientation. -/
theorem isIsomorphism_extendedTwoSphere_iff
    (f : (ClosedOrientedManifold.sphere 2).carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier) :
    IsIsomorphism extendedTwoSphere extendedTwoSphere f ↔
      (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
        (ClosedOrientedManifold.sphere 2).orientation f :=
  ⟨fun h => h.preserves, fun h => ⟨h, (isLagrangian_sphere _).2⟩⟩

/-- **A diffeomorphism which preserves the Lagrangian subspaces and not the orientation.** The
identity of a surface with points is no isomorphism onto the same surface with the opposite
orientation. -/
theorem not_isIsomorphism_reverse (S : ExtendedSurface) [Nonempty S.surface.carrier] :
    ¬ IsIsomorphism S ⟨S.surface.reverse, S.lagrangian, S.isLagrangian.reverse⟩
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).toHomeomorph := fun h =>
  (S.surface.orientation.preserves_diffeomorph_refl (Classical.arbitrary _)).not_neg
    (h.preserves_coe (Classical.arbitrary _))

/-- The exchange of the two sides of a disjoint union is an isomorphism. -/
theorem isIsomorphism_sumComm (S T : ExtendedSurface) :
    IsIsomorphism (S.sum T) (T.sum S)
      (ClosedOrientedManifold.sumComm S.surface T.surface).toHomeomorph :=
  isIsomorphism_toHomeomorph (ClosedOrientedManifold.preserves_sumComm _ _)
    (ExtendedSurface.sum_lagrangian_comap_sumComm S T)

/-- The identity of a surface is an isomorphism for two Lagrangian subspaces exactly when they are
equal. -/
theorem isIsomorphism_refl_iff (M : BordismB.ClosedOrientedManifold 2)
    {L L' : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)} (hL : M.IsLagrangianB L)
    (hL' : M.IsLagrangianB L') :
    IsIsomorphism ⟨M, L, hL⟩ ⟨M, L', hL'⟩ (Diffeomorph.refl (𝓡 2) M.carrier ∞).toHomeomorph ↔
      L = L' := by
  refine ⟨fun h => Eq.trans (Eq.symm (isIsomorphism_refl ⟨M, L, hL⟩).comap_lagrangian)
    h.comap_lagrangian, ?_⟩
  rintro rfl
  exact isIsomorphism_refl ⟨M, L, hL⟩

/-- **A diffeomorphism which preserves the orientation and not the Lagrangian subspaces.** The
identity of the torus does not carry the line of the first winding class to the line of the
second. -/
theorem not_isIsomorphism_refl_extendedTorus :
    ¬ IsIsomorphism (extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
      (extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))
      (Diffeomorph.refl (𝓡 2) flatTorus.carrier ∞).toHomeomorph := fun h =>
  extendedTorus_lagrangian_ne ((isIsomorphism_refl_iff _ _ _).1 h)

/-- **The direction of the transport.**  The Dehn twist `(x, y) ↦ (x + y, y)` of the torus carries
the line of `dx + dy` to the line of `dx`. -/
theorem isIsomorphism_dehnTwist :
    IsIsomorphism
      (extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
        windingClassOne_add_windingClassTwo_ne_zero)
      (extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ)) dehnTwist.toHomeomorph :=
  isIsomorphism_toHomeomorph preserves_dehnTwist comap_map_dehnTwist_span.1

/-- The Dehn twist does not carry the line of `dx + dy` to itself. -/
theorem not_isIsomorphism_dehnTwist :
    ¬ IsIsomorphism
      (extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
        windingClassOne_add_windingClassTwo_ne_zero)
      (extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
        windingClassOne_add_windingClassTwo_ne_zero) dehnTwist.toHomeomorph := fun h => by
  have e : Submodule.span ℝ {windingClassOne ℝ} =
      Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ} :=
    Eq.trans (Eq.symm isIsomorphism_dehnTwist.comap_lagrangian) h.comap_lagrangian
  exact windingClassOne_notMem_span_add (e ▸ Submodule.mem_span_singleton_self _)

end IsIsomorphism

section Of

/-- Two extended bordisms give the same morphism exactly when their bordisms are equivalent
relative to the ends and their weights are equal. -/
theorem of_eq_of_iff (W W' : ExtendedBordismB S T) :
    Hom.of W = Hom.of W' ↔ W.toBordismB.Equiv W'.toBordismB ∧ W.weight = W'.weight := by
  rw [← BordismB.Hom.mk_eq_mk_iff]
  exact ⟨fun h => ⟨congrArg Hom.bordism h, congrArg Hom.weight h⟩, fun h => Hom.ext h.1 h.2⟩

/-- Every morphism of extended surfaces is represented by an extended bordism. -/
theorem surjective_of : Function.Surjective (Hom.of : ExtendedBordismB S T → Hom S T) := by
  rintro ⟨f, n⟩
  obtain ⟨W, rfl⟩ := f.exists_rep
  exact ⟨⟨W, n⟩, rfl⟩

/-- The 3-spheres of different weights are different endomorphisms of the empty extended
surface. -/
theorem injective_of_extendedSphere : Function.Injective fun n => Hom.of (extendedSphere n) :=
  fun _ _ h => congrArg Hom.weight h

/-- The mapping cylinder of the Dehn twist of the torus is not the morphism of the cylinder, though
both have the weight `0`. -/
theorem of_mappingCylinder_dehnTwist_ne {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1}
    (hu : u ≠ 0) :
    Hom.of (ExtendedBordismB.mappingCylinder (S := extendedTorus u hu) (S' := extendedTorus u hu)
        dehnTwist preserves_dehnTwist) ≠
      Hom.of (ExtendedBordismB.cylinder flatTorus (isLagrangian_flatTorus_span_singleton hu)
        (isLagrangian_flatTorus_span_singleton hu)) := fun h =>
  not_equiv_cylinder_mappingCylinder_dehnTwist hu hu ((of_eq_of_iff _ _).1 h).1

end Of

section Comp

/-- The gluing defect of two extended bordisms is the Maslov index of the three Lagrangian
subspaces for every intersection form of the middle surface. -/
theorem gluingDefect_of_of (W₁ : ExtendedBordismB S T) (W₂ : ExtendedBordismB T U)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)}
    (hβ : T.surface.IsCupPairing (p := 1) (q := 1) ℝ β) :
    gluingDefect (Hom.of W₁) (Hom.of W₂) =
      β.maslovIndexB (W₁.toBordismB.pushLagrangian S.lagrangian) T.lagrangian
        (W₂.toBordismB.pullLagrangian U.lagrangian) := by
  rw [← T.isIntersectionForm_intersectionForm.eq hβ]
  rfl

/-- **Composition is gluing.**  The composite of the morphisms of the extended bordisms `W₁` and
`W₂` is the morphism of `X` exactly when `X` is a gluing of `W₁` and `W₂`. -/
theorem of_comp_of_eq_of_iff (W₁ : ExtendedBordismB S T) (W₂ : ExtendedBordismB T U)
    (X : ExtendedBordismB S U) :
    (Hom.of W₁).comp (Hom.of W₂) = Hom.of X ↔ ∃ j₁ j₂, W₁.IsGluing W₂ X j₁ j₂ := by
  have hβ := T.isIntersectionForm_intersectionForm
  simp only [ExtendedBordismB.isGluing_iff_of_isIntersectionForm hβ, ← gluingDefect_of_of _ _ hβ,
    exists_and_right]
  rw [← BordismB.Hom.mk_comp_mk_eq_mk_iff]
  exact ⟨fun h => ⟨congrArg Hom.bordism h, (congrArg Hom.weight h).symm⟩,
    fun h => Hom.ext h.1 h.2.symm⟩

/-- **The sign of the defect.**  On the torus let `L₁`, `L₂`, `L₃` be the lines of the first winding
class, of the second, and of their sum.  The cylinders from `L₁` to `L₂` and from `L₂` to `L₃` have
the weight `0`, their gluing defect is `-1`, and their composite has the weight `1`. -/
theorem gluingDefect_cylinder_extendedTorus :
    gluingDefect
        (Hom.of (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))))
        (Hom.of (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero))) =
        -1 ∧
      ((Hom.of (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ)))).comp
        (Hom.of (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton
            windingClassOne_add_windingClassTwo_ne_zero)))).weight = 1 := by
  obtain ⟨X, j₁, j₂, hX, hw⟩ := exists_isGluing_cylinder_flatTorus
  have h := congrArg Hom.weight ((of_comp_of_eq_of_iff _ _ X).2 ⟨j₁, j₂, hX⟩)
  refine ⟨?_, h.trans hw⟩
  have h' : (0 : ℤ) + 0 - gluingDefect _ _ = 1 := h.trans hw
  linarith

/-- In the opposite order the gluing defect of the cylinders is `1`. -/
theorem gluingDefect_cylinder_extendedTorus_neg :
    gluingDefect
        (Hom.of (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero)
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))))
        (Hom.of (ExtendedBordismB.cylinder flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ)))) = 1 := by
  obtain ⟨⟨X, j₁, j₂, hX⟩, hw⟩ := exists_isGluing_cylinder_flatTorus_neg
  have h' : (0 : ℤ) + 0 - gluingDefect _ _ = -1 :=
    (congrArg Hom.weight ((of_comp_of_eq_of_iff _ _ X).2 ⟨j₁, j₂, hX⟩)).trans (hw X j₁ j₂ hX)
  linarith

/-- Over the 2-sphere there is no gluing defect: the weights add up. -/
theorem weight_comp_extendedTwoSphere (f : Hom S extendedTwoSphere)
    (g : Hom extendedTwoSphere U) : (f.comp g).weight = f.weight + g.weight := by
  obtain ⟨W, rfl⟩ := surjective_of f
  obtain ⟨W', rfl⟩ := surjective_of g
  have h : gluingDefect (Hom.of W) (Hom.of W') = 0 :=
    gluingDefect_eq_zero_left _ _ _ (isLagrangian_sphere _).2
  show W.weight + W'.weight - gluingDefect _ _ = W.weight + W'.weight
  rw [h, sub_zero]

/-- The cylinder over an extended surface is a unit for the composition. -/
theorem of_cylinder_comp (f : Hom S T) :
    (Hom.of (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)).comp f = f := by
  obtain ⟨W, rfl⟩ := surjective_of f
  obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_isGluing
    (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) W
  refine ((of_comp_of_eq_of_iff _ _ X).2 ⟨j₁, j₂, hX⟩).trans (Hom.ext ?_ ?_)
  · exact (BordismB.Hom.mk_comp_mk_eq_of_isGluing hX.1).symm.trans (BordismB.Hom.id_comp _)
  · exact hX.weight_eq_of_cylinder_left

end Comp

section Tensor

/-- The disjoint union of the morphisms of two extended bordisms is the morphism of their disjoint
union. -/
theorem of_tensor_of {S' T' : ExtendedSurface} (W : ExtendedBordismB S T)
    (W' : ExtendedBordismB S' T') : (Hom.of W).tensor (Hom.of W') = Hom.of (W.sum W') :=
  rfl

/-- The disjoint union of the cylinders over two surfaces is the cylinder over their disjoint
union, and it has the weight `0`. -/
theorem of_cylinder_tensor_of_cylinder (S T : ExtendedSurface) :
    (Hom.of (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)).tensor
        (Hom.of (ExtendedBordismB.cylinder T.surface T.isLagrangian T.isLagrangian)) =
      Hom.of (ExtendedBordismB.cylinder (S.sum T).surface (S.sum T).isLagrangian
        (S.sum T).isLagrangian) :=
  Hom.ext (BordismB.Hom.id_tensor_id S.surface T.surface) rfl

/-- The disjoint union of two 3-spheres has the sum of the two weights. -/
theorem weight_tensor_extendedSphere (m n : ℤ) :
    ((Hom.of (extendedSphere m)).tensor (Hom.of (extendedSphere n))).weight = m + n :=
  rfl

end Tensor

end Published2.ExtendedSurface.BasicSanity

end
