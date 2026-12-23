import Canon.Other.Proofs.Lemmas.Algebra.LagrangianExistence
import Canon.Other.Proofs.TQFT.Weighted.Category

/-!
# The Maslov extension of the bordism category of surfaces

Weighted bordisms of surfaces with Lagrangians are symmetric monoidal under disjoint union and,
forgetting Lagrangians and weights, a central extension of the bordism category by the integers:
every surface has a Lagrangian and the weight acts by disjoint union with the empty bordism of that
weight.

## Main definitions

* `Canon.Bord.maslovExtension`, with `ExtendedSurface.monoidalCategory`, `symmetricCategory`,
  `forget`.
-/

noncomputable section

namespace Canon

open scoped _root_.Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace ExtendedSurface

variable {S T U R : ExtendedSurface} {φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
  {hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ}

/-- The disjoint union of two morphisms: the weights add. -/
def sumHom {S' T' : ExtendedSurface} (f : S ⟶ T) (g : S' ⟶ T') :
    S.disjointUnion S' ⟶ T.disjointUnion T' :=
  ⟨Bord.sumHom f.bordism g.bordism, f.weight + g.weight⟩

theorem relationImage_sumHom {S' T' : ExtendedSurface} (f : S.toBord ⟶ T.toBord)
    (g : S'.toBord ⟶ T'.toBord) :
    relationImage (relation (S := S.disjointUnion S') (T := T.disjointUnion T') (Bord.sumHom f g))
        (S.disjointUnion S').lagrangian =
      (relationImage (relation f) S.lagrangian).comap (RealFirstCohomology.map inlMap) ⊓
        (relationImage (relation g) S'.lagrangian).comap
          (RealFirstCohomology.map inrMap) := by
  obtain ⟨W, rfl⟩ := Bord.homMk_surjective f
  obtain ⟨V, rfl⟩ := Bord.homMk_surjective g
  ext w
  simp only [Submodule.mem_inf, Submodule.mem_comap, mem_relationImage]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨h₁, h₂⟩ := (Bordism.boundaryRelation_sum W V (v, w)).1 h
    exact ⟨⟨_, hv.1, h₁⟩, ⟨_, hv.2, h₂⟩⟩
  · rintro ⟨⟨v, hv, h⟩, ⟨v', hv', h'⟩⟩
    obtain ⟨u, rfl, rfl⟩ := exists_map_inlMap_eq_map_inrMap_eq v v'
    exact ⟨u, ⟨hv, hv'⟩, (Bordism.boundaryRelation_sum W V (u, w)).2 ⟨h, h'⟩⟩

theorem relationPreimage_sumHom {S' T' : ExtendedSurface} (f : S.toBord ⟶ T.toBord)
    (g : S'.toBord ⟶ T'.toBord) :
    relationPreimage
        (relation (S := S.disjointUnion S') (T := T.disjointUnion T') (Bord.sumHom f g))
        (T.disjointUnion T').lagrangian =
      (relationPreimage (relation f) T.lagrangian).comap
          (RealFirstCohomology.map inlMap) ⊓
        (relationPreimage (relation g) T'.lagrangian).comap
          (RealFirstCohomology.map inrMap) := by
  obtain ⟨W, rfl⟩ := Bord.homMk_surjective f
  obtain ⟨V, rfl⟩ := Bord.homMk_surjective g
  ext v
  simp only [Submodule.mem_inf, Submodule.mem_comap, mem_relationPreimage]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨h₁, h₂⟩ := (Bordism.boundaryRelation_sum W V (v, w)).1 h
    exact ⟨⟨_, hw.1, h₁⟩, ⟨_, hw.2, h₂⟩⟩
  · rintro ⟨⟨w, hw, h⟩, ⟨w', hw', h'⟩⟩
    obtain ⟨u, rfl, rfl⟩ := exists_map_inlMap_eq_map_inrMap_eq w w'
    exact ⟨u, ⟨hw, hw'⟩, (Bordism.boundaryRelation_sum W V (v, u)).2 ⟨h, h'⟩⟩

/-- The gluing defect adds on disjoint unions. -/
theorem gluingDefect_sumHom {S' T' U' : ExtendedSurface} (f : S.toBord ⟶ T.toBord)
    (g : T.toBord ⟶ U.toBord) (f' : S'.toBord ⟶ T'.toBord) (g' : T'.toBord ⟶ U'.toBord) :
    gluingDefect (S := S.disjointUnion S') (T := T.disjointUnion T') (U := U.disjointUnion U')
        (Bord.sumHom f f') (Bord.sumHom g g') =
      gluingDefect f g + gluingDefect f' g' := by
  rw [gluingDefect_eq, gluingDefect_eq f, gluingDefect_eq f', relationImage_sumHom,
    relationPreimage_sumHom]
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology
    (T.surface.disjointUnion T'.surface)
  exact maslovIndex_directSum
    (U := RealFirstCohomology (T.surface.disjointUnion T'.surface).carrier)
    (RealFirstCohomology.map inlMap) (RealFirstCohomology.map inrMap)
    exists_map_inlMap_eq_map_inrMap_eq
    (T.surface.cupForm_disjointUnion T'.surface) _ _ _ _ _ _

theorem preservesLagrangian_sumAssoc (S T U : ExtendedSurface) :
    PreservesLagrangian (S := (S.disjointUnion T).disjointUnion U)
      (T := S.disjointUnion (T.disjointUnion U))
      (Diffeomorph.sumAssoc (𝓡 2) _ ∞ _ _) := by
  intro v
  simp only [Submodule.mem_inf, Submodule.mem_comap, RealFirstCohomology.map_map]
  exact and_assoc.symm

theorem preservesLagrangian_sumComm (S T : ExtendedSurface) :
    PreservesLagrangian (S := S.disjointUnion T) (T := T.disjointUnion S)
      (Diffeomorph.sumComm (𝓡 2) _ ∞ _) := by
  intro v
  simp only [Submodule.mem_inf, Submodule.mem_comap, RealFirstCohomology.map_map]
  exact and_comm

theorem preservesLagrangian_sumEmpty (S : ExtendedSurface) :
    PreservesLagrangian (S := S.disjointUnion ExtendedSurface.empty) (T := S)
      (Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier ∞) := by
  intro v
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_top, and_true]
  rfl

theorem preservesLagrangian_emptySum (S : ExtendedSurface) :
    PreservesLagrangian (S := ExtendedSurface.empty.disjointUnion S) (T := S)
      ((Diffeomorph.sumComm (𝓡 2) (ClosedOrientedManifold.empty 2).carrier ∞ _).trans
        (Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier ∞)) := by
  intro v
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_top, true_and]
  rfl

theorem PreservesLagrangian.symm (h : PreservesLagrangian φ) : PreservesLagrangian φ.symm := by
  intro w
  have hw := h (RealFirstCohomology.map ⟨φ, φ.continuous⟩ w)
  rw [map_map_diffeomorph w] at hw
  exact hw.symm

/-- The isomorphism of weight zero given by a diffeomorphism keeping the Lagrangians. -/
def isoOfDiffeomorph (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ)
    (h : PreservesLagrangian φ) : S ≅ T where
  hom := ofDiffeomorph φ hφ
  inv := ofDiffeomorph φ.symm hφ.symm_diffeomorph
  hom_inv_id := hom_ext (Bord.isoOfDiffeomorph (X := S.toBord) (Y := T.toBord) φ hφ).hom_inv_id
    (ofDiffeomorph_comp_weight h _)
  inv_hom_id := hom_ext (Bord.isoOfDiffeomorph (X := S.toBord) (Y := T.toBord) φ hφ).inv_hom_id
    (ofDiffeomorph_comp_weight h.symm _)

instance instMonoidalCategoryStruct : MonoidalCategoryStruct ExtendedSurface where
  tensorObj := disjointUnion
  tensorHom f g := sumHom f g
  whiskerLeft S _ _ g := sumHom (𝟙 S) g
  whiskerRight f T := sumHom f (𝟙 T)
  tensorUnit := ExtendedSurface.empty
  associator S T U := isoOfDiffeomorph (S := (S.disjointUnion T).disjointUnion U)
    (T := S.disjointUnion (T.disjointUnion U)) (Diffeomorph.sumAssoc (𝓡 2) _ ∞ _ _)
    (isOrientationPreserving_sumAssoc _ _ _ (n := ∞) (by simp))
    (preservesLagrangian_sumAssoc S T U)
  leftUnitor S := isoOfDiffeomorph (S := ExtendedSurface.empty.disjointUnion S) (T := S)
    ((Diffeomorph.sumComm (𝓡 2) (ClosedOrientedManifold.empty 2).carrier ∞ _).trans
      (Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier ∞))
    (IsOrientationPreserving.trans_diffeomorph
      (X := (ClosedOrientedManifold.empty 2).disjointUnion S.surface)
      (Y := S.surface.disjointUnion (ClosedOrientedManifold.empty 2)) (Z := S.surface)
      (isOrientationPreserving_sumComm _ _ (n := ∞))
      (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp)))
    (preservesLagrangian_emptySum S)
  rightUnitor S := isoOfDiffeomorph (S := S.disjointUnion ExtendedSurface.empty) (T := S)
    (Diffeomorph.sumEmpty (𝓡 2) S.surface.carrier ∞)
    (isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))
    (preservesLagrangian_sumEmpty S)

/-- A morphism of weight zero that carries one Lagrangian to the other. -/
def IsNeutral (f : S ⟶ T) : Prop :=
  relationImage (relation f.bordism) S.lagrangian = T.lagrangian ∧ f.weight = 0

theorem isNeutral_id (S : ExtendedSurface) : IsNeutral (𝟙 S) :=
  ⟨relationImage_id _, rfl⟩

theorem isNeutral_ofDiffeomorph (h : PreservesLagrangian φ) : IsNeutral (ofDiffeomorph φ hφ) :=
  ⟨relationImage_ofDiffeomorph h, rfl⟩

theorem IsNeutral.comp {f : S ⟶ T} {g : T ⟶ U} (hf : IsNeutral f) (hg : IsNeutral g) :
    IsNeutral (f ≫ g) := by
  refine ⟨?_, by rw [comp_weight_of_image hf.1, hf.2, hg.2, add_zero]⟩
  show relationImage (relation (f.bordism ≫ g.bordism)) _ = _
  rw [show relation (f.bordism ≫ g.bordism) =
      relationComp (relation f.bordism) (relation g.bordism)
    from Bord.boundaryRelation_comp _ _, relationImage_comp, hf.1, hg.1]

theorem IsNeutral.tensor {S' T' : ExtendedSurface} {f : S ⟶ T} {g : S' ⟶ T'} (hf : IsNeutral f)
    (hg : IsNeutral g) : IsNeutral (f ⊗ₘ g) :=
  ⟨(relationImage_sumHom f.bordism g.bordism).trans (by rw [hf.1, hg.1]; rfl),
    show f.weight + g.weight = 0 by rw [hf.2, hg.2, add_zero]⟩

theorem IsNeutral.whiskerRight {f : S ⟶ T} (hf : IsNeutral f) (U : ExtendedSurface) :
    IsNeutral (f ▷ U) :=
  hf.tensor (isNeutral_id U)

theorem IsNeutral.whiskerLeft {f : S ⟶ T} (hf : IsNeutral f) (U : ExtendedSurface) :
    IsNeutral (U ◁ f) :=
  (isNeutral_id U).tensor hf

theorem IsNeutral.weight_eq {f g : S ⟶ T} (hf : IsNeutral f) (hg : IsNeutral g) :
    f.weight = g.weight :=
  hf.2.trans hg.2.symm

theorem isNeutral_associator (S T U : ExtendedSurface) :
    IsNeutral (α_ S T U).hom ∧ IsNeutral (α_ S T U).inv :=
  ⟨isNeutral_ofDiffeomorph (preservesLagrangian_sumAssoc S T U),
    isNeutral_ofDiffeomorph (preservesLagrangian_sumAssoc S T U).symm⟩

theorem isNeutral_leftUnitor (S : ExtendedSurface) : IsNeutral (λ_ S).hom :=
  isNeutral_ofDiffeomorph (preservesLagrangian_emptySum S)

theorem isNeutral_rightUnitor (S : ExtendedSurface) : IsNeutral (ρ_ S).hom :=
  isNeutral_ofDiffeomorph (preservesLagrangian_sumEmpty S)

theorem tensorHom_comp_tensorHom_hom {S₁ T₁ U₁ S₂ T₂ U₂ : ExtendedSurface} (f₁ : S₁ ⟶ T₁)
    (f₂ : S₂ ⟶ T₂) (g₁ : T₁ ⟶ U₁) (g₂ : T₂ ⟶ U₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  refine hom_ext (tensorHom_comp_tensorHom f₁.bordism f₂.bordism g₁.bordism g₂.bordism) ?_
  show (f₁.weight + f₂.weight) + (g₁.weight + g₂.weight) -
      gluingDefect (S := S₁.disjointUnion S₂) (T := T₁.disjointUnion T₂)
        (U := U₁.disjointUnion U₂)
        (Bord.sumHom f₁.bordism f₂.bordism) (Bord.sumHom g₁.bordism g₂.bordism) =
      (f₁.weight + g₁.weight - gluingDefect f₁.bordism g₁.bordism) +
        (f₂.weight + g₂.weight - gluingDefect f₂.bordism g₂.bordism)
  rw [gluingDefect_sumHom]
  omega

/-- Disjoint union as the tensor product of weighted bordisms, with the empty surface as unit;
disjoint unions of spaces are associative and unital up to cylinders of weight zero. -/
instance monoidalCategory : MonoidalCategory ExtendedSurface := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun S T => hom_ext (id_tensorHom_id S.toBord T.toBord) (add_zero 0))
  (id_tensorHom := fun _ _ _ _ => rfl)
  (tensorHom_id := fun _ _ => rfl)
  (tensorHom_comp_tensorHom := tensorHom_comp_tensorHom_hom)
  (associator_naturality := fun f₁ f₂ f₃ => hom_ext
    (MonoidalCategory.associator_naturality f₁.bordism f₂.bordism f₃.bordism) (by
      erw [comp_ofDiffeomorph_weight (preservesLagrangian_sumAssoc _ _ _),
        ofDiffeomorph_comp_weight (preservesLagrangian_sumAssoc _ _ _)]
      exact add_assoc _ _ _))
  (leftUnitor_naturality := fun f => hom_ext (Bord.leftUnitor_naturality_hom f.bordism) (by
      erw [comp_ofDiffeomorph_weight (preservesLagrangian_emptySum _),
        ofDiffeomorph_comp_weight (preservesLagrangian_emptySum _)]
      exact zero_add _))
  (rightUnitor_naturality := fun f => hom_ext (Bord.rightUnitor_naturality_hom f.bordism) (by
      erw [comp_ofDiffeomorph_weight (preservesLagrangian_sumEmpty _),
        ofDiffeomorph_comp_weight (preservesLagrangian_sumEmpty _)]
      exact add_zero _))
  (pentagon := fun R S T U => hom_ext (Bord.pentagon_hom R.toBord S.toBord T.toBord U.toBord)
    ((((isNeutral_associator R S T).1.tensor (isNeutral_id U)).comp
      ((isNeutral_associator R _ U).1.comp
        ((isNeutral_id R).tensor (isNeutral_associator S T U).1))).weight_eq
      ((isNeutral_associator _ T U).1.comp (isNeutral_associator R S _).1)))
  (triangle := fun S T => hom_ext (Bord.triangle_hom S.toBord T.toBord)
    (((isNeutral_associator S _ T).1.comp
      ((isNeutral_id S).tensor (isNeutral_leftUnitor T))).weight_eq
      ((isNeutral_rightUnitor S).tensor (isNeutral_id T))))

/-- The exchange of the two sides of a disjoint union, of weight zero. -/
def braidingIso (S T : ExtendedSurface) : S ⊗ T ≅ T ⊗ S :=
  isoOfDiffeomorph (S := S.disjointUnion T) (T := T.disjointUnion S)
    (Diffeomorph.sumComm (𝓡 2) _ ∞ _) (isOrientationPreserving_sumComm _ _ (n := ∞))
    (preservesLagrangian_sumComm S T)

theorem isNeutral_braiding (S T : ExtendedSurface) :
    IsNeutral (braidingIso S T).hom ∧ IsNeutral (braidingIso S T).inv :=
  ⟨isNeutral_ofDiffeomorph (preservesLagrangian_sumComm S T),
    isNeutral_ofDiffeomorph (preservesLagrangian_sumComm S T).symm⟩

/-- The symmetric braiding of weighted bordisms: the cylinder of the exchange, of weight zero. -/
instance symmetricCategory : SymmetricCategory ExtendedSurface where
  braiding := braidingIso
  braiding_naturality_right S _ _ f := hom_ext
    (Bord.braidingIso_naturality_right S.toBord f.bordism) (by
      erw [comp_ofDiffeomorph_weight (preservesLagrangian_sumComm _ _),
        ofDiffeomorph_comp_weight (preservesLagrangian_sumComm _ _)]
      exact add_comm _ _)
  braiding_naturality_left f T := hom_ext
    (Bord.braidingIso_naturality_left f.bordism T.toBord) (by
      erw [comp_ofDiffeomorph_weight (preservesLagrangian_sumComm _ _),
        ofDiffeomorph_comp_weight (preservesLagrangian_sumComm _ _)]
      exact add_comm _ _)
  hexagon_forward S T U := hom_ext
    (Bord.braidingIso_hexagon_forward S.toBord T.toBord U.toBord)
    (((isNeutral_associator S T U).1.comp ((isNeutral_braiding S _).1.comp
      (isNeutral_associator T U S).1)).weight_eq (((isNeutral_braiding S T).1.whiskerRight U).comp
      ((isNeutral_associator T S U).1.comp ((isNeutral_braiding S U).1.whiskerLeft T))))
  hexagon_reverse S T U := hom_ext
    (Bord.braidingIso_hexagon_reverse S.toBord T.toBord U.toBord)
    (((isNeutral_associator S T U).2.comp ((isNeutral_braiding _ U).1.comp
      (isNeutral_associator U S T).2)).weight_eq (((isNeutral_braiding T U).1.whiskerLeft S).comp
      ((isNeutral_associator S U T).2.comp ((isNeutral_braiding S U).1.whiskerRight T))))
  symmetry S T := hom_ext (Bord.braidingIso_symmetry S.toBord T.toBord)
    (ofDiffeomorph_comp_weight (preservesLagrangian_sumComm _ _) _)

/-- The functor that forgets Lagrangians and weights. -/
@[simps]
def forget : ExtendedSurface ⥤ Bord 2 where
  obj := toBord
  map f := f.bordism

/-- Forgetting respects disjoint unions and their exchanges. -/
instance : forget.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun S T U => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.id_comp,
          Category.comp_id]
        rfl
      left_unitality := fun S => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun S => by
        simp only [Iso.refl_hom]
        erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
        rfl }
  braided S T := (Category.id_comp _).trans (Category.comp_id _).symm

/-- The endomorphism of the empty surface of a given weight. -/
def weightEnd : Multiplicative ℤ →* End (𝟙_ ExtendedSurface) where
  toFun a := ⟨𝟙 (ExtendedSurface.empty).toBord, a.toAdd⟩
  map_one' := rfl
  map_mul' a b := by
    refine hom_ext (Category.id_comp (𝟙 (ExtendedSurface.empty).toBord)).symm ?_
    exact (add_comm a.toAdd b.toAdd).trans
      (comp_weight_of_image (S := 𝟙_ ExtendedSurface) (T := 𝟙_ ExtendedSurface)
        (f := Hom.mk (𝟙 _) b.toAdd) (relationImage_id _) (Hom.mk (𝟙 _) a.toAdd)).symm

/-- Acting by a weight keeps the bordism and adds to the weight. -/
theorem weightEnd_smul (f : S ⟶ T) (a : ℤ) :
    (λ_ S).inv ≫ (weightEnd (.ofAdd a) ⊗ₘ f) ≫ (λ_ T).hom = ⟨f.bordism, a + f.weight⟩ := by
  refine hom_ext ?_ ?_
  · show (λ_ S.toBord).inv ≫ (𝟙 (𝟙_ (Bord 2)) ⊗ₘ f.bordism) ≫ (λ_ T.toBord).hom =
      f.bordism
    erw [Bord.leftUnitor_naturality_hom, Iso.inv_hom_id_assoc]
  · refine (ofDiffeomorph_comp_weight (preservesLagrangian_emptySum S).symm _).trans ?_
    exact comp_ofDiffeomorph_weight (preservesLagrangian_emptySum T) _

/-- Every closed oriented surface carries a Lagrangian. -/
theorem forget_obj_surjective : Function.Surjective forget.obj := fun X =>
  let ⟨L, hL⟩ := exists_isLagrangian X.manifold.cupForm_isAlt
  ⟨⟨X.manifold, L, hL⟩, rfl⟩

end ExtendedSurface

namespace Bord

open ExtendedSurface in
/-- The central extension of the bordism category of surfaces by integer weights with the Maslov
correction, through which theories with a framing anomaly are functors.

-/
def maslovExtension : CentralExtension ℤ 2 where
  Obj := ExtendedSurface
  forget := ExtendedSurface.forget
  weight := weightEnd
  forget_obj_surjective := ExtendedSurface.forget_obj_surjective
  forget_map_surjective f := ⟨⟨f, 0⟩, rfl⟩
  existsUnique_weight f g h := by
    refine ⟨g.weight - f.weight, ?_, fun a ha => ?_⟩
    · show (λ_ _).inv ≫ (weightEnd (.ofAdd _) ⊗ₘ f) ≫ (λ_ _).hom = g
      rw [weightEnd_smul]
      exact hom_ext h (sub_add_cancel _ _)
    · have this : a + f.weight = g.weight :=
        congrArg ExtendedSurface.Hom.weight ((weightEnd_smul f a).symm.trans ha)
      omega

end Bord

end Canon

end
