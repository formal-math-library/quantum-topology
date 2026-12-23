import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationLagrangian
import Canon.Other.Proofs.TQFT.CentralExtension

/-!
# The category of weighted bordisms

Surfaces with Lagrangians and bordisms with integer weights form a category, the weights of a
composite being corrected by a Maslov index.

## Main definitions

* `Canon.ExtendedSurface.Hom S T`: a morphism, with `WeightedBordism.homMk`;
* `Canon.ExtendedSurface.category`.
-/

noncomputable section

namespace Canon

open scoped _root_.Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace ExtendedSurface

/-- The bordism category object underlying a surface with Lagrangian. -/
abbrev toBord (S : ExtendedSurface) : Bord 2 := ⟨S.surface⟩

/-- A morphism of surfaces with Lagrangians: a bordism up to equivalence, with an integer, its
weight.

-/
@[ext]
structure Hom (S T : ExtendedSurface) : Type 1 where
  /-- The class of the bordism. -/
  bordism : S.toBord ⟶ T.toBord
  /-- The weight. -/
  weight : ℤ

variable {S T U R : ExtendedSurface}

/-- The boundary relation of a morphism of the underlying surfaces, in their cohomology. -/
abbrev relation (f : S.toBord ⟶ T.toBord) : Submodule ℝ
    (RealFirstCohomology S.surface.carrier × RealFirstCohomology T.surface.carrier) :=
  Bord.boundaryRelation (X := S.toBord) (Y := T.toBord) f

/-- The correction of the weight of a composite: the index of the Lagrangian of the first end
pushed forwards, that of the middle surface, and that of the last end pulled back. -/
def gluingDefect (f : S.toBord ⟶ T.toBord) (g : T.toBord ⟶ U.toBord) : ℤ :=
  Quotient.liftOn₂ f g
    (fun M N => maslovIndex T.surface.cupForm (M.pushLagrangian S.lagrangian) T.lagrangian
      (N.pullLagrangian U.lagrangian))
    fun M N M' N' hM hN => by
      simp only [Bordism.pushLagrangian_eq, Bordism.pullLagrangian_eq,
        Bordism.IsEquivalent.boundaryRelation_eq hM, Bordism.IsEquivalent.boundaryRelation_eq hN]

/-- The correction in terms of the boundary relations of the two bordisms. -/
theorem gluingDefect_eq (f : S.toBord ⟶ T.toBord) (g : T.toBord ⟶ U.toBord) :
    gluingDefect f g = maslovIndex T.surface.cupForm (relationImage (relation f) S.lagrangian)
      T.lagrangian (relationPreimage (relation g) U.lagrangian) := by
  obtain ⟨M, rfl⟩ := Bord.homMk_surjective f
  obtain ⟨N, rfl⟩ := Bord.homMk_surjective g
  show maslovIndex _ (M.pushLagrangian _) _ (N.pullLagrangian _) = _
  rw [Bordism.pushLagrangian_eq, Bordism.pullLagrangian_eq]
  rfl

theorem relationImage_id (L : Submodule ℝ (RealFirstCohomology S.surface.carrier)) :
    relationImage (relation (𝟙 S.toBord)) L = L := by
  ext w
  rw [mem_relationImage]
  refine ⟨fun ⟨v, hv, h⟩ => ?_, fun hw => ⟨w, hw, ?_⟩⟩
  · have h' := (Bordism.boundaryRelation_cylinder _ _ _).1 h
    rw [show w = v from h'.trans (RealFirstCohomology.map_id_apply v)]
    exact hv
  · exact (Bordism.boundaryRelation_cylinder _ _ _).2 (RealFirstCohomology.map_id_apply w).symm

theorem relationPreimage_id (L : Submodule ℝ (RealFirstCohomology S.surface.carrier)) :
    relationPreimage (relation (𝟙 S.toBord)) L = L := by
  ext v
  rw [mem_relationPreimage]
  refine ⟨fun ⟨w, hw, h⟩ => ?_, fun hv => ⟨v, hv, ?_⟩⟩
  · have h' := (Bordism.boundaryRelation_cylinder _ _ _).1 h
    rw [show v = w from ((RealFirstCohomology.map_id_apply v).symm.trans h'.symm)]
    exact hw
  · exact (Bordism.boundaryRelation_cylinder _ _ _).2 (RealFirstCohomology.map_id_apply v).symm

/-- The gluing defects of three bordisms agree in the two orders of gluing. -/
theorem gluingDefect_assoc (f : S.toBord ⟶ T.toBord) (g : T.toBord ⟶ U.toBord)
    (h : U.toBord ⟶ R.toBord) :
    gluingDefect f g + gluingDefect (f ≫ g) h = gluingDefect g h + gluingDefect f (g ≫ h) := by
  simp only [gluingDefect_eq, Bord.boundaryRelation_comp, relationImage_comp, relationPreimage_comp]
  obtain ⟨F, rfl⟩ := Bord.homMk_surjective f
  obtain ⟨H, rfl⟩ := Bord.homMk_surjective h
  exact maslovIndex_relation_assoc T.surface.cupForm_isAlt U.surface.cupForm_isAlt
    T.surface.cupForm_nondegenerate U.surface.cupForm_nondegenerate
    (Bord.isLagrangian_boundaryRelation g) (F.isLagrangian_relationImage S.isLagrangian)
    T.isLagrangian U.isLagrangian (H.isLagrangian_relationPreimage R.isLagrangian)

/-- The category of surfaces with Lagrangians and weighted bordisms.

-/
instance category : Category.{1} ExtendedSurface where
  Hom := Hom
  id S := ⟨𝟙 S.toBord, 0⟩
  comp f g := ⟨f.bordism ≫ g.bordism, f.weight + g.weight - gluingDefect f.bordism g.bordism⟩
  id_comp {S T} f := by
    refine Hom.ext (Category.id_comp f.bordism) ?_
    show (0 : ℤ) + f.weight - gluingDefect (𝟙 S.toBord) f.bordism = f.weight
    rw [gluingDefect_eq, relationImage_id,
      maslovIndex_self (ClosedOrientedManifold.cupForm_isAlt _)]
    omega
  comp_id {S T} f := by
    refine Hom.ext (Category.comp_id f.bordism) ?_
    show f.weight + 0 - gluingDefect f.bordism (𝟙 T.toBord) = f.weight
    rw [gluingDefect_eq, relationPreimage_id,
      maslovIndex_self_right (ClosedOrientedManifold.cupForm_isAlt _)]
    omega
  assoc f g h := by
    refine Hom.ext (Category.assoc f.bordism g.bordism h.bordism) ?_
    show f.weight + g.weight - gluingDefect f.bordism g.bordism + h.weight -
        gluingDefect (f.bordism ≫ g.bordism) h.bordism =
      f.weight + (g.weight + h.weight - gluingDefect g.bordism h.bordism) -
        gluingDefect f.bordism (g.bordism ≫ h.bordism)
    have := gluingDefect_assoc f.bordism g.bordism h.bordism
    omega

@[simp] theorem id_bordism : (𝟙 S : S ⟶ S).bordism = 𝟙 S.toBord := rfl
@[simp] theorem id_weight : (𝟙 S : S ⟶ S).weight = 0 := rfl

@[simp] theorem comp_bordism (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).bordism = f.bordism ≫ g.bordism := rfl

theorem comp_weight (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).weight = f.weight + g.weight - gluingDefect f.bordism g.bordism := rfl

@[ext]
theorem hom_ext {f g : S ⟶ T} (h : f.bordism = g.bordism) (h' : f.weight = g.weight) : f = g :=
  Hom.ext h h'

/-- A diffeomorphism of surfaces carries one Lagrangian to the other. -/
def PreservesLagrangian (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) : Prop :=
  ∀ v : RealFirstCohomology S.surface.carrier,
    RealFirstCohomology.map ⟨φ.symm, φ.symm.continuous⟩ v ∈ T.lagrangian ↔ v ∈ S.lagrangian


variable {φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
  {hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ}

theorem map_map_diffeomorph (w : RealFirstCohomology T.surface.carrier) :
    RealFirstCohomology.map ⟨φ.symm, φ.symm.continuous⟩
      (RealFirstCohomology.map ⟨φ, φ.continuous⟩ w) = w := by
  rw [RealFirstCohomology.map_map]
  refine (congrArg (fun g => RealFirstCohomology.map g w) ?_).trans
    (RealFirstCohomology.map_id_apply w)
  exact ContinuousMap.ext φ.apply_symm_apply

theorem relationImage_ofDiffeomorph (h : PreservesLagrangian φ) :
    relationImage (relation (Bord.ofDiffeomorph (X := S.toBord) (Y := T.toBord) φ hφ))
      S.lagrangian = T.lagrangian := by
  ext w
  rw [mem_relationImage]
  refine ⟨fun ⟨v, hv, hr⟩ => ?_, fun hw => ?_⟩
  · rw [show w = RealFirstCohomology.map ⟨φ.symm, φ.symm.continuous⟩ v from
      (Bordism.boundaryRelation_cylinder φ hφ _).1 hr]
    exact (h v).2 hv
  · refine ⟨RealFirstCohomology.map ⟨φ, φ.continuous⟩ w, (h _).1 ?_,
      (Bordism.boundaryRelation_cylinder φ hφ _).2 (map_map_diffeomorph w).symm⟩
    rwa [map_map_diffeomorph]

theorem relationPreimage_ofDiffeomorph (h : PreservesLagrangian φ) :
    relationPreimage
      (relation (Bord.ofDiffeomorph (X := S.toBord) (Y := T.toBord) φ hφ))
      T.lagrangian = S.lagrangian := by
  ext v
  rw [mem_relationPreimage]
  refine ⟨fun ⟨w, hw, hr⟩ => (h v).1 ?_, fun hv =>
    ⟨_, (h v).2 hv, (Bordism.boundaryRelation_cylinder φ hφ _).2 rfl⟩⟩
  rwa [← show w = RealFirstCohomology.map ⟨φ.symm, φ.symm.continuous⟩ v from
    (Bordism.boundaryRelation_cylinder φ hφ _).1 hr]

/-- The morphism of weight zero given by the cylinder of a diffeomorphism. -/
def ofDiffeomorph (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ) : S ⟶ T :=
  ⟨Bord.ofDiffeomorph φ hφ, 0⟩

/-- Behind a morphism that carries one Lagrangian to the other, weights add. -/
theorem comp_weight_of_image {f : S ⟶ T}
    (h : relationImage (relation f.bordism) S.lagrangian = T.lagrangian) (g : T ⟶ U) :
    (f ≫ g).weight = f.weight + g.weight := by
  rw [comp_weight, gluingDefect_eq, h, maslovIndex_self T.surface.cupForm_isAlt]
  omega

theorem ofDiffeomorph_comp_weight (h : PreservesLagrangian φ) (g : T ⟶ U) :
    (ofDiffeomorph φ hφ ≫ g).weight = g.weight := by
  rw [comp_weight, gluingDefect_eq]
  simp only [ofDiffeomorph]
  rw [relationImage_ofDiffeomorph h, maslovIndex_self T.surface.cupForm_isAlt]
  omega

theorem comp_ofDiffeomorph_weight (h : PreservesLagrangian φ) (f : R ⟶ S) :
    (f ≫ ofDiffeomorph φ hφ).weight = f.weight := by
  rw [comp_weight, gluingDefect_eq]
  simp only [ofDiffeomorph]
  rw [relationPreimage_ofDiffeomorph h, maslovIndex_self_right S.surface.cupForm_isAlt]
  omega

end ExtendedSurface

/-- The morphism of weighted bordisms that a weighted bordism represents.
-/
def WeightedBordism.homMk {S T : ExtendedSurface} (M : WeightedBordism S T) :
    ExtendedSurface.category.Hom S T :=
  ⟨Bord.homMk M.bordism, M.weight⟩

end Canon

end
