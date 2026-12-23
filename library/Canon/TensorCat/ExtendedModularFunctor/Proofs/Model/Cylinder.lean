/-
Mapping cylinders of morphisms of extended surfaces between smooth models.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.Proofs.IsotopicCylinder
import Canon.Lemmas.DGGPR.LawsHold
import Canon.Lemmas.DGGPR.Universal.Category
import Canon.Lemmas.LinearAlgebra.Lagrangian
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Cylinder.Weight
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.DiscDiffeomorph

/-!
# The cobordism of a morphism of extended surfaces

A morphism `(f, n)` of extended surfaces gives, between any two smooth models and any colours of
the circles, the class of the cylinder of a representing diffeomorphism with the weight `n`.  It
does not depend on the choices, and these classes compose as the morphisms do.

## Main definitions

* `BordismPresentation.ModularFunctor.cylinderMor X Y f l`.
* `BordismPresentation.ModularFunctor.modelIso X Y l`: the change of model.

## Main results

* `BordismPresentation.ModularFunctor.cylinderMor_eq_homMk`.
* `BordismPresentation.ModularFunctor.cylinderMor_id`.
* `BordismPresentation.ModularFunctor.cylinderMor_comp`.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory
  DGGPR

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S T U : ParametrizedSurface}

namespace SmoothModel

/-- A diffeomorphism onto a model acts on cohomology as the homeomorphism of the model. -/
theorem exists_diffeomorph_map_eq (Y : SmoothModel T) :
    ∃ g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier,
      T.surface.orientation.Preserves Y.surface.orientation g ∧
        singularCohomologyB.map ℝ ℝ 1
            (⟨g, g.continuous⟩ : C(T.surface.carrier, Y.surface.carrier)) =
          singularCohomologyB.map ℝ ℝ 1 (Y.homeo : C(T.surface.carrier, Y.surface.carrier)) := by
  obtain ⟨d, H, hbij, h0, h1, -⟩ := exists_diffeomorph_path Y.homeo isCompact_empty
    fun x hx => absurd hx (notMem_empty x)
  exact ⟨d, preserves_of_path Y.preserves H hbij h0 h1,
    (singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1
      (⟨⟨H, fun x => h0 x, fun x => h1 x⟩⟩ :
        (Y.homeo : C(T.surface.carrier, Y.surface.carrier)).Homotopic ⟨d, d.continuous⟩)).symm⟩

/-- The Maslov index of subspaces carried to a model is that on the extended surface. -/
theorem maslovIndexB_comap_homeo (Y : SmoothModel T)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1)}
    (hβ : Y.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    (A B L : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)) :
    β.maslovIndexB
        (A.comap
          (singularCohomologyB.map ℝ ℝ 1 (Y.homeo : C(T.surface.carrier, Y.surface.carrier))))
        (B.comap
          (singularCohomologyB.map ℝ ℝ 1 (Y.homeo : C(T.surface.carrier, Y.surface.carrier))))
        (L.comap
          (singularCohomologyB.map ℝ ℝ 1 (Y.homeo : C(T.surface.carrier, Y.surface.carrier)))) =
      T.form.maslovIndexB A B L := by
  obtain ⟨g, hg, he⟩ := Y.exists_diffeomorph_map_eq
  rw [← he, ← maslovIndexB_comap_diffeomorph g hg T.isLagrangian.choose_spec.1 hβ,
    Submodule.map_comap_eq_of_surjective (CGP.surjective_map_of_leftInverse ⟨g, g.continuous⟩
      ⟨g.symm, g.symm.continuous⟩ g.symm_apply_apply)]
  rfl

end SmoothModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X : SmoothModel S} {Y : SmoothModel T}

/-- Weighted cylinders of representatives of isotopic homeomorphisms are diffeomorphic. -/
theorem isDiffeomorphic_of_represents {σ : S.index ≃ T.index} {h h' : DiscHomeo σ}
    {d d' : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier} {n : ℤ} {l : T.index → C}
    {M M' : DecoratedCobordism (X.decorate fun i => l (σ i)) (Y.decorate l)}
    (hd : X.Represents Y h d) (hd' : X.Represents Y h' d') (hh : Isotopic h h')
    (hM : IsWeightedCylinder M d n) (hM' : IsWeightedCylinder M' d' n) : M.IsDiffeomorphic M' := by
  obtain ⟨H, hbij, h0, h1, V, hV, hmem, hfix⟩ := hd.exists_isotopy hd' hh
  have hd0 := isDiffeomorphic_of_isotopy hM.1 hM'.1 H hbij h0 h1 hV
    (by rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact hmem j) hfix
  have := hd0.withWeight n
  rw [show ({ ({ M with weight := 0 } : DecoratedCobordism (X.decorate fun i => l (σ i))
      (Y.decorate l)) with weight := n } : DecoratedCobordism _ _) = M by cases M; cases hM.2; rfl,
    show ({ ({ M' with weight := 0 } : DecoratedCobordism (X.decorate fun i => l (σ i))
      (Y.decorate l)) with weight := n } : DecoratedCobordism _ _) = M' by
        cases M'; cases hM'.2; rfl] at this
  exact this

variable (X Y) in
/-- A homeomorphism respecting the discs has a weighted cylinder of a representative. -/
theorem exists_cylinder_represents {σ : S.index ≃ T.index} (h : DiscHomeo σ) (n : ℤ)
    (l : T.index → C) :
    ∃ (d : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier)
      (M : DecoratedCobordism (X.decorate fun i => l (σ i)) (Y.decorate l)),
      X.Represents Y h d ∧ IsWeightedCylinder M d n := by
  obtain ⟨d, hd, -⟩ := X.exists_discDiffeomorph Y h (r := 0) (by norm_num)
  obtain ⟨M, hM⟩ := IsWeightedCylinder.exists_of_image_marks
    (S := X.decorate fun i => l (σ i)) (T := Y.decorate l) hd.preserves (hd.image_marks l) n
  exact ⟨d, M, hd, hM⟩

variable (X Y) in
/-- The class of a weighted cylinder of a representative of a homeomorphism. -/
def cylinderOfHomeo {σ : S.index ≃ T.index} (h : DiscHomeo σ) (n : ℤ) (l : T.index → C) :
    (⟨X.decorate fun i => l (σ i)⟩ : Cob (cobordismLaws C)) ⟶ ⟨Y.decorate l⟩ :=
  Cob.homMk (exists_cylinder_represents X Y h n l).choose_spec.choose
    (exists_cylinder_represents X Y h n l).choose_spec.choose_spec.2.isAdmissible

variable (X Y) in
/-- **The cobordism of a morphism of extended surfaces** between two models, for colours of the
circles. -/
def cylinderMor (f : Morphism S T) (l : T.index → C) :
    (⟨X.decorate fun i => l (f.perm i)⟩ : Cob (cobordismLaws C)) ⟶ ⟨Y.decorate l⟩ :=
  Quot.liftOn f.isotopyClass (fun h => cylinderOfHomeo X Y h f.weight l) fun h h' hh => by
    obtain ⟨hd, hM⟩ := (exists_cylinder_represents X Y h f.weight l).choose_spec.choose_spec
    obtain ⟨hd', hM'⟩ := (exists_cylinder_represents X Y h' f.weight l).choose_spec.choose_spec
    exact Cob.homMk_congr _ _ (isDiffeomorphic_of_represents hd hd' hh hM hM')

/-- Any weighted cylinder of any representative gives the cobordism of the morphism. -/
theorem cylinderMor_eq_homMk (f : Morphism S T) (l : T.index → C) {h : DiscHomeo f.perm}
    (hh : Quot.mk _ h = f.isotopyClass)
    {d : X.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier} (hd : X.Represents Y h d)
    {M : DecoratedCobordism (X.decorate fun i => l (f.perm i)) (Y.decorate l)}
    (hM : IsWeightedCylinder M d f.weight) :
    cylinderMor X Y f l = Cob.homMk (S := ⟨X.decorate fun i => l (f.perm i)⟩) (T := ⟨Y.decorate l⟩)
      M hM.isAdmissible := by
  obtain ⟨hd', hM'⟩ := (exists_cylinder_represents X Y h f.weight l).choose_spec.choose_spec
  rw [cylinderMor, ← hh]
  exact Cob.homMk_congr _ _ (isDiffeomorphic_of_represents hd' hd
    ⟨⟨fun p => h.1 p.2, h.1.continuous.comp continuous_snd⟩, fun _ => rfl, fun _ => rfl,
      fun _ => ⟨h, fun _ => rfl⟩⟩ hM' hM)

/-- An isomorphism of decorated surfaces which represents a morphism of weight zero is the
cobordism of the morphism. -/
theorem cylinderMor_eq_ofIso (f : Morphism S T) (l : T.index → C) {h : DiscHomeo f.perm}
    (hh : Quot.mk _ h = f.isotopyClass) (hw : f.weight = 0)
    (g : SurfaceIso (X.decorate fun i => l (f.perm i)) (Y.decorate l))
    (hg : X.Represents Y h g.toDiffeomorph) :
    cylinderMor X Y f l = Cob.ofIso (S := ⟨X.decorate fun i => l (f.perm i)⟩)
      (T := ⟨Y.decorate l⟩) g := by
  obtain ⟨A, hA, hcyl⟩ := (cobordismLaws C).exists_cylinder g
  rw [Cob.ofIso_eq_homMk (S := ⟨X.decorate fun i => l (f.perm i)⟩) (T := ⟨Y.decorate l⟩) g hA hcyl]
  exact cylinderMor_eq_homMk f l hh hg (hw ▸ IsWeightedCylinder.of_isMappingCylinder hcyl)

variable (X) in
/-- The identity gives the identity. -/
theorem cylinderMor_id (l : S.index → C) :
    cylinderMor X X (Morphism.id S) l = 𝟙 (⟨X.decorate l⟩ : Cob (cobordismLaws C)) := by
  rw [← Cob.ofIso_refl]
  exact cylinderMor_eq_ofIso (X := X) (Y := X) (Morphism.id S) l rfl rfl
    (SurfaceIso.refl (X.decorate l)) (SmoothModel.Represents.refl X)

/-- **The cobordisms of morphisms compose as the morphisms.** -/
theorem cylinderMor_comp {W : SmoothModel U} (g : Morphism T U) (f : Morphism S T)
    (l : U.index → C) :
    cylinderMor X W (g.comp f) l =
      cylinderMor X Y f (fun j => l (g.perm j)) ≫ cylinderMor Y W g l := by
  obtain ⟨h, hh⟩ := Quot.exists_rep f.isotopyClass
  obtain ⟨k, hk⟩ := Quot.exists_rep g.isotopyClass
  obtain ⟨d, A, hd, hA⟩ := exists_cylinder_represents X Y h f.weight fun j => l (g.perm j)
  obtain ⟨e, B, he, hB⟩ := exists_cylinder_represents Y W k g.weight l
  obtain ⟨β, hβ, -⟩ := W.isLagrangian
  obtain ⟨Z, hZ⟩ := DecoratedCobordism.exists_isGluing A B
  rw [cylinderMor_eq_homMk f _ hh hd hA, cylinderMor_eq_homMk g l hk he hB]
  refine Eq.trans ?_ (Cob.homMk_comp (L := cobordismLaws C)
    (S := ⟨X.decorate fun i => l (g.perm (f.perm i))⟩) (T := ⟨Y.decorate fun j => l (g.perm j)⟩)
    (U := ⟨W.decorate l⟩) hA.isAdmissible hB.isAdmissible
    (hZ.isAdmissible hA.isAdmissible hB.isAdmissible) hZ).symm
  have hc : Quot.mk _ ⟨h.1.trans k.1, h.2.trans k.2⟩ = (g.comp f).isotopyClass := by
    show _ = Morphism.compClass g f
    rw [Morphism.compClass, ← hh, ← hk]
    rfl
  have hpush : ∀ L : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1),
      g.push L = L.comap (singularCohomologyB.map ℝ ℝ 1
        (k.1 : C(T.surface.carrier, U.surface.carrier))) := fun L => by
    rw [Morphism.push, ← hk]
  have hpushf : f.push S.lagrangian = S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      (h.1 : C(S.surface.carrier, T.surface.carrier))) := by
    rw [Morphism.push, ← hh]
  refine cylinderMor_eq_homMk (g.comp f) l hc (hd.trans he) ?_
  have hglue := IsWeightedCylinder.of_isGluing (S := X.decorate fun i => l (g.perm (f.perm i)))
    (T := Y.decorate fun j => l (g.perm j)) (U := W.decorate l) (f := d) (g := e) hd.preserves
    (hd.image_marks fun j => l (g.perm j)) hA he.preserves (he.image_marks l) hB hZ hβ
  have hw : (g.comp f).weight = g.weight + f.weight - β.maslovIndexB
      (((X.decorate fun i => l (g.perm (f.perm i))).lagrangian.comap
        (singularCohomologyB.map ℝ ℝ 1 ⟨d, d.continuous⟩)).comap
        (singularCohomologyB.map ℝ ℝ 1 ⟨e, e.continuous⟩))
      ((Y.decorate fun j => l (g.perm j)).lagrangian.comap
        (singularCohomologyB.map ℝ ℝ 1 ⟨e, e.continuous⟩))
      (W.decorate l).lagrangian := by
    show g.weight + f.weight - _ = _
    congr 1
    show _ = β.maslovIndexB (((S.lagrangian.comap _).comap _).comap _)
      ((T.lagrangian.comap _).comap _) (U.lagrangian.comap _)
    rw [hd.comap_lagrangian, he.comap_lagrangian, he.comap_lagrangian,
      W.maslovIndexB_comap_homeo hβ, hpushf, hpush, hpush]
  exact hw ▸ hglue

/-- Changing the model and changing it back gives the identity. -/
theorem cylinderMor_id_comp_id (X Y : SmoothModel S) (l : S.index → C) :
    cylinderMor X Y (Morphism.id S) l ≫ cylinderMor Y X (Morphism.id S) l =
      𝟙 (⟨X.decorate l⟩ : Cob (cobordismLaws C)) := by
  have hp : ∀ L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1),
      (Morphism.id S).push L = L := fun L => by
    show L.comap (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id S.surface.carrier)) = L
    rw [singularCohomologyB.map_id, Submodule.comap_id]
  have hμ : S.form.maslovIndexB S.lagrangian S.lagrangian S.lagrangian = 0 :=
    LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right _ _
      fun a ha b hb => S.isLagrangian.choose_spec.2.apply_eq_zero ha hb
  have hw : ((Morphism.id S).comp (Morphism.id S)).weight = 0 := by
    show (0 : ℤ) + 0 - _ = 0
    rw [hp, hp, hμ]
    rfl
  refine (cylinderMor_comp (X := X) (Y := Y) (W := X) (Morphism.id S) (Morphism.id S) l).symm.trans
    ?_
  rw [← Cob.ofIso_refl]
  exact cylinderMor_eq_ofIso (X := X) (Y := X) ((Morphism.id S).comp (Morphism.id S)) l rfl hw
    (SurfaceIso.refl (X.decorate l)) (SmoothModel.Represents.refl X)

/-- **Change of model**: the identity morphism gives an isomorphism between any two models. -/
def modelIso (X Y : SmoothModel S) (l : S.index → C) :
    (⟨X.decorate l⟩ : Cob (cobordismLaws C)) ≅ ⟨Y.decorate l⟩ where
  hom := cylinderMor X Y (Morphism.id S) l
  inv := cylinderMor Y X (Morphism.id S) l
  hom_inv_id := cylinderMor_id_comp_id X Y l
  inv_hom_id := cylinderMor_id_comp_id Y X l

end BordismPresentation.ModularFunctor

end
