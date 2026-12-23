/-
Tests for the symmetric monoidal category of extended surfaces.
-/
import Canon.Published2.ExtendedSurface.Category.Sanity
import Canon.Published2.ExtendedSurface.Monoidal

/-!
# Tests for the symmetric monoidal category of extended surfaces

* The tensor product of the morphisms of two extended bordisms is the morphism of their disjoint
  union, and its weight is the sum of the weights, even when a gluing defect is present.
* The associativity isomorphisms, the unit isomorphisms and the symmetry have the weight zero, and
  the forgetful functor carries them to those of the bordism category.
* The symmetry is natural, and the symmetry of two copies of a surface with points, such as the
  2-sphere, is not the identity.
* The integers are endomorphisms of the empty extended surface: different integers give different
  endomorphisms, they add up, they act on every morphism by adding to the weight, and they are
  exactly the endomorphisms that lie over the identity.  The 3-sphere of weight `n` is the 3-sphere
  of weight zero multiplied by `n`, and it is not one of these endomorphisms.
-/

noncomputable section

namespace Published2.ExtendedSurface.MonoidalSanity

open scoped Manifold ContDiff
open BordismB BordismB.ClosedOrientedManifold CategoryTheory MonoidalCategory Manifold.FlatTorus
open BasicSanity CategorySanity

attribute [local instance] category monoidalCategory symmetricCategory

variable {S T S' T' : ExtendedSurface}

section Tensor

/-- The tensor product of two extended surfaces is their disjoint union, and the unit is the empty
extended surface. -/
theorem tensorObj_eq_sum (S T : ExtendedSurface) :
    S ⊗ T = S.sum T ∧ 𝟙_ ExtendedSurface = ExtendedSurface.empty :=
  ⟨rfl, rfl⟩

/-- The tensor product of the morphisms of two extended bordisms is the morphism of their disjoint
union. -/
theorem of_tensorHom_of (W : ExtendedBordismB S T) (W' : ExtendedBordismB S' T') :
    (show S ⟶ T from Hom.of W) ⊗ₘ (show S' ⟶ T' from Hom.of W') = Hom.of (W.sum W') :=
  rfl

/-- The forgetful functor carries the tensor product of morphisms to the tensor product. -/
theorem forget_map_tensorHom (f : S ⟶ T) (g : S' ⟶ T') :
    forget.map (f ⊗ₘ g) = forget.map f ⊗ₘ forget.map g :=
  rfl

/-- **Two gluing defects add up.**  The composite of weight one of two cylinders over the torus,
next to itself, has the weight two. -/
theorem weight_comp_tensorHom_comp :
    Hom.weight
      ((cylinderHom flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ)) ⊗ₘ
        cylinderHom flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))) ≫
      (cylinderHom flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero) ⊗ₘ
        cylinderHom flatTorus
          (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
          (isLagrangian_flatTorus_span_singleton
            windingClassOne_add_windingClassTwo_ne_zero))) = 2 := by
  rw [tensorHom_comp_tensorHom]
  exact (congrArg₂ (· + ·) weight_comp_cylinderHom weight_comp_cylinderHom).trans one_add_one_eq_two

end Tensor

section Coherence

/-- The structural isomorphisms have the weight zero. -/
theorem weight_structural (S T U : ExtendedSurface) :
    Hom.weight (α_ S T U).hom = 0 ∧ Hom.weight (λ_ S).hom = 0 ∧ Hom.weight (ρ_ S).hom = 0 ∧
      Hom.weight (β_ S T).hom = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The forgetful functor carries the structural isomorphisms to those of the bordism category. -/
theorem forget_map_structural (S T U : ExtendedSurface) :
    forget.map (α_ S T U).hom = (α_ S.surface T.surface U.surface).hom ∧
      forget.map (λ_ S).hom = (λ_ S.surface).hom ∧
      forget.map (ρ_ S).hom = (ρ_ S.surface).hom ∧
      forget.map (β_ S T).hom = (β_ S.surface T.surface).hom :=
  ⟨bordism_assocHom S T U, bordism_emptySumHom S, bordism_sumEmptyHom S, bordism_commHom S T⟩

/-- The symmetry exchanges two morphisms. -/
theorem tensorHom_comp_braiding (f : S ⟶ T) (g : S' ⟶ T') :
    (f ⊗ₘ g) ≫ (β_ T T').hom = (β_ S S').hom ≫ (g ⊗ₘ f) :=
  BraidedCategory.braiding_naturality f g

/-- **The symmetry is not the identity** for two copies of a surface with points. -/
theorem braiding_hom_ne_id (S : ExtendedSurface) [Nonempty S.surface.carrier] :
    (β_ S S).hom ≠ 𝟙 (S ⊗ S) := fun h =>
  isoOfDiffeo_sumComm_ne_refl S (Iso.ext h)

/-- The symmetry of two 2-spheres is not the identity. -/
theorem braiding_extendedTwoSphere_ne_id :
    (β_ extendedTwoSphere extendedTwoSphere).hom ≠ 𝟙 (extendedTwoSphere ⊗ extendedTwoSphere) :=
  haveI := nonempty_extendedTwoSphere_carrier
  braiding_hom_ne_id extendedTwoSphere

end Coherence

section WeightEnd

/-- The weight of the endomorphism of `n` is `n`, and it lies over the identity. -/
theorem weight_weightEnd (n : ℤ) :
    Hom.weight (weightEnd (.ofAdd n)) = n ∧
      forget.map (weightEnd (.ofAdd n)) = 𝟙 (forget.obj (𝟙_ ExtendedSurface)) :=
  ⟨rfl, rfl⟩

/-- Different integers give different endomorphisms of the unit. -/
theorem injective_weightEnd : Function.Injective weightEnd := fun _ _ h =>
  congrArg Hom.weight h

/-- **The integers are exactly the endomorphisms of the unit which lie over the identity.** -/
theorem exists_weightEnd_eq_iff (f : 𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface) :
    (∃ n, weightEnd n = f) ↔ forget.map f = 𝟙 (forget.obj (𝟙_ ExtendedSurface)) := by
  constructor
  · rintro ⟨n, rfl⟩
    rfl
  · exact fun h => ⟨.ofAdd (Hom.weight f), Hom.ext h.symm rfl⟩

/-- The integer `n` acts on a morphism by adding `n` to its weight. -/
theorem weightEnd_tensorHom_comp (n : ℤ) (f : S ⟶ T) :
    (weightEnd (.ofAdd n) ⊗ₘ f) ≫ (λ_ T).hom =
      (λ_ S).hom ≫ (show S ⟶ T from ⟨Hom.bordism f, n + Hom.weight f⟩) :=
  weighted_tensor_comp n f

/-- The 3-sphere of weight `n` is the 3-sphere of weight zero after the endomorphism of `n`. -/
theorem weightEnd_comp_of_extendedSphere (n : ℤ) :
    (show 𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface from weightEnd (.ofAdd n)) ≫
      (show 𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface from Hom.of (extendedSphere 0)) =
      Hom.of (extendedSphere n) :=
  (weighted_comp n (Hom.of (extendedSphere 0))).trans (Hom.ext rfl (add_zero n))

/-- The 3-sphere is not one of the endomorphisms of the integers: it has a point. -/
theorem weightEnd_ne_of_extendedSphere (m : Multiplicative ℤ) (n : ℤ) :
    weightEnd m ≠ (show 𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface from
      Hom.of (extendedSphere n)) := fun h => by
  obtain ⟨e, -⟩ := BordismB.Hom.mk_eq_mk_iff.1 (congrArg Hom.bordism h)
  obtain ⟨x⟩ := nonempty_extendedSphere_carrier n
  exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) (e.symm x).2

end WeightEnd

end Published2.ExtendedSurface.MonoidalSanity

end
