/-
Tests for the category of extended surfaces.
-/
import Canon.Lemmas.Bordism.MappingCylinderIsotopy
import Canon.Lemmas.Links2.ExtendedSurface.Lagrangian
import Canon.Published2.ExtendedSurface.Basic.Sanity
import Canon.Published2.ExtendedSurface.Category

/-!
# Tests for the category of extended surfaces

* An extended bordism represents the identity exactly when its bordism is equivalent to the
  cylinder and its weight is zero.  Two extended bordisms compose to a third exactly when the third
  is a gluing of them.
* **The weights do not add up**: on the torus with three lines, two morphisms of weight zero have a
  composite of weight one.
* The cylinder between two Lagrangian subspaces of one surface is an isomorphism, but the cylinders
  between three Lagrangian subspaces of the torus do not compose to the cylinder.
* The isomorphism of a diffeomorphism: it is functorial, it has the weight zero, its bordism is the
  mapping cylinder, and isotopic diffeomorphisms give the same isomorphism.  The Dehn twist of the
  torus gives an isomorphism between two different lines, and the exchange of two 2-spheres gives
  an automorphism which is not the identity.
* The forgetful functor is full and reaches every closed oriented surface.  It is not faithful: the
  cylinder over a surface with the weight one is not the identity.  It identifies different extended
  surfaces.
-/

noncomputable section

namespace Published2.ExtendedSurface.CategorySanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory Manifold.FlatTorus

open BasicSanity

attribute [local instance] category

variable {S T U : ExtendedSurface}

section Category

/-- An extended bordism represents the identity exactly when its bordism is equivalent to the
cylinder and its weight is zero. -/
theorem of_eq_id_iff (W : ExtendedBordismB S S) :
    Hom.of W = 𝟙 S ↔ W.toBordismB.Equiv (BordismB.cylinder S.surface) ∧ W.weight = 0 :=
  of_eq_of_iff W (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)

/-- Composition in the category is the gluing of extended bordisms. -/
theorem comp_eq_of_iff (W₁ : ExtendedBordismB S T) (W₂ : ExtendedBordismB T U)
    (X : ExtendedBordismB S U) :
    (show S ⟶ T from Hom.of W₁) ≫ (show T ⟶ U from Hom.of W₂) = Hom.of X ↔
      ∃ j₁ j₂, W₁.IsGluing W₂ X j₁ j₂ :=
  of_comp_of_eq_of_iff W₁ W₂ X

/-- The cylinder over a surface between two of its Lagrangian subspaces, as a morphism. -/
def cylinderHom (M : BordismB.ClosedOrientedManifold 2)
    {L L' : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)} (hL : M.IsLagrangianB L)
    (hL' : M.IsLagrangianB L') : (⟨M, L, hL⟩ : ExtendedSurface) ⟶ ⟨M, L', hL'⟩ :=
  Hom.of (ExtendedBordismB.cylinder M hL hL')

/-- **The weights do not add up.**  On the torus with the lines of `dx`, of `dy` and of `dx + dy`
the two cylinders have the weight zero and their composite has the weight one. -/
theorem weight_comp_cylinderHom :
    Hom.weight (cylinderHom flatTorus
        (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
        (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ)) ≫
      cylinderHom flatTorus
        (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
        (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero)) = 1 :=
  gluingDefect_cylinder_extendedTorus.2

/-- So the weight of a composite is not always the sum of the weights. -/
theorem exists_weight_comp_ne_add :
    ∃ (S T U : ExtendedSurface) (f : S ⟶ T) (g : T ⟶ U),
      Hom.weight (f ≫ g) ≠ Hom.weight f + Hom.weight g :=
  ⟨_, _, _, _, _, weight_comp_cylinderHom.trans_ne one_ne_zero⟩

/-- So the cylinders between three Lagrangian subspaces do not compose to the cylinder. -/
theorem cylinderHom_comp_cylinderHom_ne :
    cylinderHom flatTorus
        (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
        (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ)) ≫
      cylinderHom flatTorus
        (isLagrangian_flatTorus_span_singleton (windingClassTwo_ne_zero ℝ))
        (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero) ≠
      cylinderHom flatTorus
        (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ))
        (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero) :=
  fun h => one_ne_zero (weight_comp_cylinderHom.symm.trans (congrArg Hom.weight h))

/-- Going from a Lagrangian subspace to another one and back is the identity. -/
theorem cylinderHom_comp_cylinderHom_self (M : BordismB.ClosedOrientedManifold 2)
    {L L' : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)} (hL : M.IsLagrangianB L)
    (hL' : M.IsLagrangianB L') : cylinderHom M hL hL' ≫ cylinderHom M hL' hL = 𝟙 _ := by
  obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_isGluing
    (ExtendedBordismB.cylinder M hL hL') (ExtendedBordismB.cylinder M hL' hL)
  refine ((comp_eq_of_iff _ _ X).2 ⟨j₁, j₂, hX⟩).trans ((of_eq_id_iff X).2 ⟨?_, ?_⟩)
  · refine BordismB.Hom.mk_eq_mk_iff.1 ?_
    exact (BordismB.Hom.mk_comp_mk_eq_of_isGluing hX.1).symm.trans (BordismB.Hom.id_comp _)
  · exact hX.weight_eq_zero_of_cylinder_cylinder

end Category

section IsoOfDiffeo

/-- The bordism of the isomorphism of a diffeomorphism is the cylinder of the diffeomorphism, and
its weight is zero. -/
theorem isoOfDiffeo_hom (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (h : IsIsomorphism S T f.toHomeomorph) :
    forget.map (isoOfDiffeo f h).hom = BordismB.Hom.ofDiffeo f h.preserves_coe ∧
      Hom.weight (isoOfDiffeo f h).hom = 0 :=
  ⟨congrArg Hom.bordism (of_mappingCylinder f h.preserves_coe), rfl⟩

/-- The identity diffeomorphism gives the identity. -/
theorem isoOfDiffeo_refl (S : ExtendedSurface) :
    isoOfDiffeo (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (isIsomorphism_refl S) =
      Iso.refl S :=
  Iso.ext (of_mappingCylinder_refl S)

/-- A composite of diffeomorphisms gives the composite of the isomorphisms. -/
theorem isoOfDiffeo_trans (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : IsIsomorphism S T f.toHomeomorph)
    (g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier)
    (hg : IsIsomorphism T U g.toHomeomorph) :
    isoOfDiffeo f hf ≪≫ isoOfDiffeo g hg = isoOfDiffeo (f.trans g) (hf.trans hg) :=
  Iso.ext (of_mappingCylinder_comp_of_mappingCylinder f hf g hg)

/-- Isotopic diffeomorphisms give the same isomorphism. -/
theorem isoOfDiffeo_eq_of_isotopic
    {f g : BordismB.ClosedOrientedManifold.OrientedDiffeo S.surface T.surface} (h : f.Isotopic g)
    (hf : IsIsomorphism S T f.1.toHomeomorph) (hg : IsIsomorphism S T g.1.toHomeomorph) :
    isoOfDiffeo f.1 hf = isoOfDiffeo g.1 hg := by
  refine Iso.ext ?_
  refine (of_mappingCylinder f.1 f.2).trans (Eq.trans ?_ (of_mappingCylinder g.1 g.2).symm)
  exact Hom.ext h.ofDiffeo_eq rfl

/-- **The Dehn twist** of the torus gives an isomorphism from the torus with the line of `dx + dy`
to the torus with the line of `dx`. -/
def dehnTwistIso :
    extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
        windingClassOne_add_windingClassTwo_ne_zero ≅
      extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ) :=
  isoOfDiffeo dehnTwist isIsomorphism_dehnTwist

/-- The isomorphism of the Dehn twist is not the cylinder between the two lines. -/
theorem dehnTwistIso_hom_ne :
    dehnTwistIso.hom ≠ cylinderHom flatTorus
      (isLagrangian_flatTorus_span_singleton windingClassOne_add_windingClassTwo_ne_zero)
      (isLagrangian_flatTorus_span_singleton (windingClassOne_ne_zero ℝ)) := fun h =>
  not_equiv_cylinder_mappingCylinder_dehnTwist _ _ ((of_eq_of_iff _ _).1 h).1

/-- The exchange of two copies of a surface with points gives an automorphism which is not the
identity. -/
theorem isoOfDiffeo_sumComm_ne_refl (S : ExtendedSurface) [Nonempty S.surface.carrier] :
    isoOfDiffeo (S := S.sum S) (T := S.sum S)
        (BordismB.ClosedOrientedManifold.sumComm S.surface S.surface) (isIsomorphism_sumComm S S) ≠
      Iso.refl (S.sum S) := fun h =>
  ExtendedBordismB.not_equiv_cylinder_mappingCylinder_sumComm S
    ((of_eq_id_iff _).1 (congrArg Iso.hom h)).1

end IsoOfDiffeo

section Forget

/-- The forgetful functor is full. -/
theorem full_forget : forget.Full :=
  ⟨fun f => ⟨⟨f, 0⟩, rfl⟩⟩

/-- Every closed oriented surface is the surface of an extended surface. -/
theorem surjective_forget_obj : Function.Surjective forget.obj := fun M =>
  (exists_isLagrangianB M).elim fun L hL => ⟨⟨M, L, hL⟩, rfl⟩

/-- **The forgetful functor is not faithful**: the cylinder over an extended surface with the weight
one lies over the identity, and it is not the identity. -/
theorem not_faithful_forget : ¬ forget.Faithful := fun h =>
  one_ne_zero (congrArg Hom.weight (h.map_injective
    (show forget.map (⟨BordismB.Hom.id _, 1⟩ : ExtendedSurface.empty ⟶ ExtendedSurface.empty) =
      forget.map (𝟙 ExtendedSurface.empty) from rfl)))

/-- Two different extended surfaces may have the same surface. -/
theorem not_injective_forget_obj : ¬ Function.Injective forget.obj := fun h => by
  have e : extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ) =
      extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ) := h rfl
  have e' := (ExtendedSurface.mk.injEq _ _ _ _ _ _).mp e
  exact extendedTorus_lagrangian_ne (eq_of_heq e'.2)

end Forget

end Published2.ExtendedSurface.CategorySanity

end
