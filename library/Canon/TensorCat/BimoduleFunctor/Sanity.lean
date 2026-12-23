import Canon.CategoryTheory.Monoidal.Fusion.BrauerPicard.Bimodule
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.Lemmas.TensorCat.DualNumberTorsion
import Canon.Lemmas.TensorCat.FiniteModules.VectCoherence
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Lemmas.TensorCat.PointedAction
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Lemmas.TensorCat.PointedLinear
import Canon.TensorCat.BimoduleFunctor
import Canon.TensorCat.LinearFunctor.Sanity

/-!
# Tests for bimodule functors and bimodule transformations

* General properties: a bimodule functor is additive, linear and preserves epimorphisms;
  its lineators are isomorphisms and are compatible with the inverses of the middle
  associators; identities, composites and inverses of bimodule transformations are
  bimodule transformations.
* Composition: the identity functor and the composite of two bimodule functors are
  bimodule functors, with the identity and the composite lineators, and whiskering a
  bimodule transformation by a functor on either side gives a bimodule transformation.
* Finitely generated modules over finite-dimensional algebras, with finite-dimensional
  vector spaces acting on both sides: the underlying functors of bimodule functors are
  exactly the right exact linear functors, and all natural transformations between bimodule
  functors are bimodule transformations. Over the dual numbers, tensoring with the module
  `(ε)` is such a functor and does not preserve monomorphisms, while the submodule killed by
  `ε` is an additive linear functor that preserves monomorphisms and underlies no bimodule
  functor.
* The pointed category of a bicharacter over a field, as a bimodule category over itself.
  The lineators of a bimodule endofunctor have non-zero scalars `χₗ c m` and `χᵣ m d`
  satisfying two cocycle conditions and one mixed condition, which comes from the
  compatibility with the middle associators; every such pair of families of units is
  realised on the identity functor (`Pointed.idBimoduleFunctor`). Two characters give an
  example with non-trivial lineators; a family that depends on the middle variable, with
  trivial right lineators, is excluded by the mixed condition.
* Translation by a group element is a bimodule functor whose underlying functor is not
  isomorphic to the identity (`Pointed.translationBimoduleFunctor`).
* A natural transformation between two identity functors with lineators is a bimodule
  transformation exactly when its scalars intertwine the left and the right families. With
  trivial lineators on both sides these are the constant families of scalars; from trivial
  lineators to right lineators the sign character only zero is one; and when the lineators
  differ by a coboundary the family of scalars `(-1) ^ m`, which is not an identity, is one,
  while the identity is not.
* Bimodule functors and bimodule transformations are the right exact linear ones among those of
  `MonoidalCategory.BimoduleFunctor`, which are not assumed linear.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
  MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section General

variable {k : Type w} [Field k]
variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N : Type u}
  [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]

/-- The underlying functor of a bimodule functor is additive. -/
theorem BimoduleFunctor.map_add (F : BimoduleFunctor k C D M N) {m m' : M} (f g : m ⟶ m') :
    F.toFunctor.map (f + g) = F.toFunctor.map f + F.toFunctor.map g := by
  obtain ⟨h, -, -⟩ := F.isRightExactLinear
  exact CategoryTheory.Functor.map_add F.toFunctor

/-- The underlying functor of a bimodule functor is linear. -/
theorem BimoduleFunctor.map_smul (F : BimoduleFunctor k C D M N) {m m' : M} (r : k)
    (f : m ⟶ m') : F.toFunctor.map (r • f) = r • F.toFunctor.map f := by
  obtain ⟨h₁, h₂, -⟩ := F.isRightExactLinear
  exact CategoryTheory.Functor.map_smul F.toFunctor r f

/-- The underlying functor of a bimodule functor preserves epimorphisms. -/
theorem BimoduleFunctor.epi_map (F : BimoduleFunctor k C D M N) {m m' : M} (f : m ⟶ m')
    [Epi f] : Epi (F.toFunctor.map f) :=
  IsRightExactLinear.epi_map k F.isRightExactLinear f

/-- The lineators of a bimodule functor are compatible with the inverses of the middle
associators. -/
theorem BimoduleFunctor.middle_inv (F : BimoduleFunctor k C D M N) (c : C) (m : M) (d : D) :
    F.toFunctor.map (BimoduleCategory.middleAssocIso c m d).inv ≫
        δᵣ F.toFunctor (c ⊙ₗ m) d ≫ (δₗ F.toFunctor c m ⊵ᵣ d) =
      δₗ F.toFunctor c (m ⊙ᵣ d) ≫ (c ⊴ₗ δᵣ F.toFunctor m d) ≫
        (BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) d).inv := by
  rw [← cancel_mono (BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) d).hom,
    ← cancel_epi (F.toFunctor.map (BimoduleCategory.middleAssocIso c m d).hom)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [F.middle c m d, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The left lineators of a bimodule functor are isomorphisms. -/
theorem BimoduleFunctor.isIso_δₗ (F : BimoduleFunctor k C D M N) (c : C) (m : M) :
    IsIso (δₗ F.toFunctor c m) :=
  inferInstance

/-- The right lineators of a bimodule functor are isomorphisms. -/
theorem BimoduleFunctor.isIso_δᵣ (F : BimoduleFunctor k C D M N) (m : M) (d : D) :
    IsIso (δᵣ F.toFunctor m d) :=
  inferInstance

end General

section Transformation

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N : Type u} [Category.{v} M] [Category.{v} N]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N]
variable {F G H : M ⥤ N} [F.LeftLinear C] [F.RightLinear D] [G.LeftLinear C] [G.RightLinear D]
  [H.LeftLinear C] [H.RightLinear D]

/-- The identity of a functor is a bimodule transformation. -/
theorem isBimoduleTransformation_identity : IsBimoduleTransformation C D (𝟙 F) := by
  constructor <;> intros <;> simp

/-- The composite of two bimodule transformations is a bimodule transformation. -/
theorem isBimoduleTransformation_vcomp {η : F ⟶ G} {θ : G ⟶ H}
    (hη : IsBimoduleTransformation C D η) (hθ : IsBimoduleTransformation C D θ) :
    IsBimoduleTransformation C D (η ≫ θ) := by
  constructor
  · intro c m
    simp only [NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [← Category.assoc, hη.1, Category.assoc, hθ.1]
  · intro m d
    simp only [NatTrans.comp_app, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [← Category.assoc, hη.2, Category.assoc, hθ.2]

/-- The inverse of an invertible bimodule transformation is a bimodule transformation. -/
theorem isBimoduleTransformation_inv (e : F ≅ G) (h : IsBimoduleTransformation C D e.hom) :
    IsBimoduleTransformation C D e.inv := by
  constructor
  · intro c m
    have h₁ := h.1 c m
    rw [← cancel_epi (e.hom.app (c ⊙ₗ m)), ← Category.assoc, ← h₁, Category.assoc,
      ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id_app,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id, Iso.hom_inv_id_app_assoc]
  · intro m d
    have h₂ := h.2 m d
    rw [← cancel_epi (e.hom.app (m ⊙ᵣ d)), ← Category.assoc, ← h₂, Category.assoc,
      ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id_app,
      MonoidalRightAction.id_actionHomLeft, Category.comp_id, Iso.hom_inv_id_app_assoc]

end Transformation

section Composition

variable {k : Type w} [Field k]
variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N P : Type u}
  [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]
  [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction D P] [BimoduleCategory C D P]

variable (k C D M) in
/-- The identity functor is a bimodule functor, with identity lineators. -/
theorem BimoduleFunctor.exists_toFunctor_eq_id :
    ∃ (F : BimoduleFunctor k C D M M) (e : F.toFunctor = 𝟭 M),
      (∀ (c : C) (m : M), δₗ F.toFunctor c m = eqToHom (by rw [e]; rfl)) ∧
        ∀ (m : M) (d : D), δᵣ F.toFunctor m d = eqToHom (by rw [e]; rfl) :=
  ⟨{ toFunctor := 𝟭 M
     leftLinear := leftLinearId
     rightLinear := rightLinearId
     isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
     middle := fun c m d => by simp [δₗ_leftLinearId, δᵣ_rightLinearId] },
    rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Bimodule functors compose: the composite of the underlying functors of two bimodule
functors is the underlying functor of a bimodule functor, whose lineators are the
composites `G (δ F) ≫ δ G` of the lineators of the two. -/
theorem BimoduleFunctor.exists_toFunctor_eq_comp (F : BimoduleFunctor k C D M N)
    (G : BimoduleFunctor k C D N P) :
    ∃ (H : BimoduleFunctor k C D M P) (e : H.toFunctor = F.toFunctor ⋙ G.toFunctor),
      (∀ (c : C) (m : M), δₗ H.toFunctor c m =
        eqToHom (by rw [e]; rfl) ≫ G.toFunctor.map (δₗ F.toFunctor c m) ≫
          δₗ G.toFunctor c (F.toFunctor.obj m) ≫ eqToHom (by rw [e]; rfl)) ∧
        ∀ (m : M) (d : D), δᵣ H.toFunctor m d =
          eqToHom (by rw [e]; rfl) ≫ G.toFunctor.map (δᵣ F.toFunctor m d) ≫
            δᵣ G.toFunctor (F.toFunctor.obj m) d ≫ eqToHom (by rw [e]; rfl) :=
  ⟨{ toFunctor := F.toFunctor ⋙ G.toFunctor
     leftLinear := leftLinearComp F.toFunctor G.toFunctor
     rightLinear := rightLinearComp F.toFunctor G.toFunctor
     isRightExactLinear := isRightExactLinear_comp_functor k F.isRightExactLinear
       G.isRightExactLinear
     middle := middle_comp F.toFunctor G.toFunctor F.middle G.middle },
    rfl, fun c m => by simp [δₗ_leftLinearComp], fun m d => by simp [δᵣ_rightLinearComp]⟩

end Composition

section Whiskering

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N P : Type u} [Category.{v} M] [Category.{v} N] [Category.{v} P]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N]
  [MonoidalLeftAction C P] [MonoidalRightAction D P]

/-- Whiskering a bimodule transformation on the left by a functor that commutes with the
actions gives a bimodule transformation, for the composite lineators. -/
theorem isBimoduleTransformation_whiskerLeft (F : M ⥤ N) [F.LeftLinear C] [F.RightLinear D]
    {G H : N ⥤ P} [G.LeftLinear C] [G.RightLinear D] [H.LeftLinear C] [H.RightLinear D]
    {η : G ⟶ H} (hη : IsBimoduleTransformation C D η) :
    letI := leftLinearComp (C := C) F G
    letI := rightLinearComp (C := D) F G
    letI := leftLinearComp (C := C) F H
    letI := rightLinearComp (C := D) F H
    IsBimoduleTransformation C D (Functor.whiskerLeft F η) := by
  constructor
  · intro c m
    have h := hη.1 c (F.obj m)
    simp only [δₗ_leftLinearComp, Functor.comp_obj, Category.assoc, Functor.whiskerLeft_app]
    rw [h, ← NatTrans.naturality_assoc]
  · intro m d
    have h := hη.2 (F.obj m) d
    simp only [δᵣ_rightLinearComp, Functor.comp_obj, Category.assoc, Functor.whiskerLeft_app]
    rw [h, ← NatTrans.naturality_assoc]

/-- Whiskering a bimodule transformation on the right by a functor that commutes with the
actions gives a bimodule transformation, for the composite lineators. -/
theorem isBimoduleTransformation_whiskerRight {F G : M ⥤ N} [F.LeftLinear C]
    [F.RightLinear D] [G.LeftLinear C] [G.RightLinear D] {η : F ⟶ G}
    (hη : IsBimoduleTransformation C D η) (H : N ⥤ P) [H.LeftLinear C] [H.RightLinear D] :
    letI := leftLinearComp (C := C) F H
    letI := rightLinearComp (C := D) F H
    letI := leftLinearComp (C := C) G H
    letI := rightLinearComp (C := D) G H
    IsBimoduleTransformation C D (Functor.whiskerRight η H) := by
  constructor
  · intro c m
    have h := hη.1 c m
    simp only [δₗ_leftLinearComp, Functor.comp_obj, Category.assoc, Functor.whiskerRight_app]
    rw [← δₗ_naturality_right, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]
  · intro m d
    have h := hη.2 m d
    simp only [δᵣ_rightLinearComp, Functor.comp_obj, Category.assoc, Functor.whiskerRight_app]
    rw [← δᵣ_naturality_left, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]

end Whiskering

section Pointed

open Pointed

variable {G : Type u} {K : Type v} [AddCommGroup G] [Field K] {b : Bicharacter G K}

/-- The middle associator of the pointed category, as a bimodule category over itself, has
scalar `1`. -/
theorem Pointed.scalar_regular_middleAssocIso_hom (c m d : Pointed b) :
    scalar (BimoduleCategory.middleAssocIso c m d).hom = 1 :=
  rfl

/-- The identity functor of the pointed category, as a bimodule functor of the pointed
category over itself, with left lineators the unit scalars `χₗ c m` and right lineators the
unit scalars `χᵣ m d`. -/
def Pointed.idBimoduleFunctor (b : Bicharacter G K) (χₗ χᵣ : G → G → Kˣ)
    (hl : ∀ c c' m, χₗ (c + c') m = χₗ c (c' + m) * χₗ c' m)
    (hr : ∀ m d d', χᵣ m (d + d') = χᵣ (m + d) d' * χᵣ m d)
    (hm : ∀ c m d, χₗ c (m + d) * χᵣ m d = χᵣ (c + m) d * χₗ c m) :
    BimoduleFunctor K (Pointed b) (Pointed b) (Pointed b) (Pointed b) where
  toFunctor := 𝟭 (Pointed b)
  leftLinear := idLeftLinear b χₗ hl
  rightLinear := idRightLinear b χᵣ hr
  isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
  middle c m d := hom_ext (by
    have h := congrArg (fun t : Kˣ => (t : K)) (hm c.deg m.deg d.deg)
    simpa [scalar_regular_middleAssocIso_hom] using h)

/-- The scalars of the left lineators of `Pointed.idBimoduleFunctor`. -/
theorem Pointed.scalar_δₗ_idBimoduleFunctor (χₗ χᵣ : G → G → Kˣ)
    (hl : ∀ c c' m, χₗ (c + c') m = χₗ c (c' + m) * χₗ c' m)
    (hr : ∀ m d d', χᵣ m (d + d') = χᵣ (m + d) d' * χᵣ m d)
    (hm : ∀ c m d, χₗ c (m + d) * χᵣ m d = χᵣ (c + m) d * χₗ c m) (c m : Pointed b) :
    scalar (δₗ (idBimoduleFunctor b χₗ χᵣ hl hr hm).toFunctor c m) = χₗ c.deg m.deg :=
  rfl

/-- The scalars of the right lineators of `Pointed.idBimoduleFunctor`. -/
theorem Pointed.scalar_δᵣ_idBimoduleFunctor (χₗ χᵣ : G → G → Kˣ)
    (hl : ∀ c c' m, χₗ (c + c') m = χₗ c (c' + m) * χₗ c' m)
    (hr : ∀ m d d', χᵣ m (d + d') = χᵣ (m + d) d' * χᵣ m d)
    (hm : ∀ c m d, χₗ c (m + d) * χᵣ m d = χᵣ (c + m) d * χₗ c m) (m d : Pointed b) :
    scalar (δᵣ (idBimoduleFunctor b χₗ χᵣ hl hr hm).toFunctor m d) = χᵣ m.deg d.deg :=
  rfl

/-- For a bimodule endofunctor of the pointed category over itself, the scalars of the left
and right lineators satisfy the mixed condition coming from the middle associators. -/
theorem Pointed.scalar_δₗ_mul_scalar_δᵣ
    (F : BimoduleFunctor K (Pointed b) (Pointed b) (Pointed b) (Pointed b)) (c m d : Pointed b) :
    scalar (δₗ F.toFunctor c (m ⊗ d)) * scalar (δᵣ F.toFunctor m d) =
      scalar (δᵣ F.toFunctor (c ⊗ m) d) * scalar (δₗ F.toFunctor c m) := by
  have h := congrArg scalar (F.middle c m d)
  have h₁ : scalar (F.toFunctor.map (BimoduleCategory.middleAssocIso c m d).hom) = 1 :=
    scalar_map_associator_hom F.toFunctor c m d
  simp only [scalar_comp, h₁, one_mul, scalar_actionHomRight_left, scalar_actionHomLeft_right]
    at h
  rw [scalar_regular_middleAssocIso_hom, mul_one] at h
  exact h

/-- For a functor of the pointed category that commutes with the left action of the pointed
category on itself, the scalars of the lineators satisfy a cocycle condition. -/
theorem Pointed.scalar_δₗ_tensor (F : Pointed b ⥤ Pointed b) [F.LeftLinear (Pointed b)]
    (c c' m : Pointed b) :
    scalar (δₗ F (c ⊗ c') m) = scalar (δₗ F c (c' ⊗ m)) * scalar (δₗ F c' m) := by
  have h := congrArg scalar (δₗ_associativity F c c' m)
  have h₁ : scalar (F.map (αₗ c c' m).hom) = 1 := scalar_map_associator_hom F c c' m
  simpa [h₁] using h

/-- For a functor of the pointed category that commutes with the right action of the pointed
category on itself, the scalars of the lineators satisfy a cocycle condition. -/
theorem Pointed.scalar_δᵣ_tensor (F : Pointed b ⥤ Pointed b) [F.RightLinear (Pointed b)]
    (m d d' : Pointed b) :
    scalar (δᵣ F m (d ⊗ d')) = scalar (δᵣ F (m ⊗ d) d') * scalar (δᵣ F m d) := by
  have h := congrArg scalar (δᵣ_associativity F m d d')
  have h₁ : scalar (F.map (αᵣ m d d').hom) = 1 := scalar_map_associator_inv F m d d'
  simpa [h₁] using h

/-- Bimodule endofunctors of the pointed category over itself whose lineators have given
scalars exist exactly for the pairs of families that satisfy the two cocycle conditions and
the mixed condition. -/
theorem Pointed.exists_bimoduleFunctor_iff (χₗ χᵣ : G → G → Kˣ) :
    (∃ F : BimoduleFunctor K (Pointed b) (Pointed b) (Pointed b) (Pointed b),
        (∀ c m : Pointed b, scalar (δₗ F.toFunctor c m) = χₗ c.deg m.deg) ∧
          ∀ m d : Pointed b, scalar (δᵣ F.toFunctor m d) = χᵣ m.deg d.deg) ↔
      (∀ c c' m, χₗ (c + c') m = χₗ c (c' + m) * χₗ c' m) ∧
        (∀ m d d', χᵣ m (d + d') = χᵣ (m + d) d' * χᵣ m d) ∧
          ∀ c m d, χₗ c (m + d) * χᵣ m d = χᵣ (c + m) d * χₗ c m := by
  constructor
  · rintro ⟨F, hFl, hFr⟩
    refine ⟨fun c c' m => Units.ext ?_, fun m d d' => Units.ext ?_,
      fun c m d => Units.ext ?_⟩
    · have h := scalar_δₗ_tensor F.toFunctor (⟨c⟩ : Pointed b) ⟨c'⟩ ⟨m⟩
      rw [hFl, hFl, hFl] at h
      simpa using h
    · have h := scalar_δᵣ_tensor F.toFunctor (⟨m⟩ : Pointed b) ⟨d⟩ ⟨d'⟩
      rw [hFr, hFr, hFr] at h
      simpa using h
    · have h := scalar_δₗ_mul_scalar_δᵣ F (⟨c⟩ : Pointed b) ⟨m⟩ ⟨d⟩
      rw [hFl, hFl, hFr, hFr] at h
      simpa using h
  · rintro ⟨hl, hr, hm⟩
    exact ⟨idBimoduleFunctor b χₗ χᵣ hl hr hm, fun c m => rfl, fun m d => rfl⟩

/-- Example: two characters `φ` and `ψ` give a bimodule endofunctor of the pointed category
over itself with left lineators `φ c` and right lineators `ψ d`. -/
theorem Pointed.exists_bimoduleFunctor_characters (φ ψ : G → Kˣ)
    (hφ : ∀ x y, φ (x + y) = φ x * φ y) (hψ : ∀ x y, ψ (x + y) = ψ x * ψ y) :
    ∃ F : BimoduleFunctor K (Pointed b) (Pointed b) (Pointed b) (Pointed b),
      (∀ c m : Pointed b, scalar (δₗ F.toFunctor c m) = φ c.deg) ∧
        ∀ m d : Pointed b, scalar (δᵣ F.toFunctor m d) = ψ d.deg :=
  (exists_bimoduleFunctor_iff (fun c _ => φ c) (fun _ d => ψ d)).mpr
    ⟨fun c c' _ => hφ c c', fun _ d d' => (hψ d d').trans (mul_comm _ _),
      fun _ _ _ => mul_comm _ _⟩

/-- On the integers, no bimodule endofunctor of the pointed category over itself has trivial
right lineators and left lineators `θ (c + m) / θ m`, where `θ` is `-1` at `1` and `1`
elsewhere: these satisfy the cocycle condition of the left lineators, but the mixed condition
fails. -/
theorem Pointed.not_exists_bimoduleFunctor_shift :
    ¬ ∃ F : BimoduleFunctor ℚ (Pointed (trivialBicharacter ℚ ℤ))
        (Pointed (trivialBicharacter ℚ ℤ)) (Pointed (trivialBicharacter ℚ ℤ))
        (Pointed (trivialBicharacter ℚ ℤ)),
      (∀ c m : Pointed (trivialBicharacter ℚ ℤ), scalar (δₗ F.toFunctor c m) =
          (((if c.deg + m.deg = 1 then -1 else 1) * (if m.deg = 1 then -1 else 1)⁻¹ : ℚˣ) : ℚ)) ∧
        ∀ m d : Pointed (trivialBicharacter ℚ ℤ), scalar (δᵣ F.toFunctor m d) = 1 := by
  rintro ⟨F, hFl, hFr⟩
  have h := scalar_δₗ_mul_scalar_δᵣ F (⟨1⟩ : Pointed (trivialBicharacter ℚ ℤ)) ⟨0⟩ ⟨2⟩
  rw [hFl, hFl, hFr, hFr] at h
  norm_num at h

/-- A natural transformation between two identity functors of the pointed category with
lineators given by families of scalars is a bimodule transformation exactly when its scalars
intertwine the two left families and the two right families. -/
theorem Pointed.isBimoduleTransformation_idBimoduleFunctor_iff (χₗ χᵣ χₗ' χᵣ' : G → G → Kˣ)
    (hl : ∀ c c' m, χₗ (c + c') m = χₗ c (c' + m) * χₗ c' m)
    (hr : ∀ m d d', χᵣ m (d + d') = χᵣ (m + d) d' * χᵣ m d)
    (hm : ∀ c m d, χₗ c (m + d) * χᵣ m d = χᵣ (c + m) d * χₗ c m)
    (hl' : ∀ c c' m, χₗ' (c + c') m = χₗ' c (c' + m) * χₗ' c' m)
    (hr' : ∀ m d d', χᵣ' m (d + d') = χᵣ' (m + d) d' * χᵣ' m d)
    (hm' : ∀ c m d, χₗ' c (m + d) * χᵣ' m d = χᵣ' (c + m) d * χₗ' c m)
    (η : (idBimoduleFunctor b χₗ χᵣ hl hr hm).toFunctor ⟶
      (idBimoduleFunctor b χₗ' χᵣ' hl' hr' hm').toFunctor) :
    IsBimoduleTransformation (Pointed b) (Pointed b) η ↔
      (∀ c m : Pointed b, χₗ c.deg m.deg * scalar (η.app m) =
          scalar (η.app (c ⊗ m)) * χₗ' c.deg m.deg) ∧
        ∀ m d : Pointed b, χᵣ m.deg d.deg * scalar (η.app m) =
          scalar (η.app (m ⊗ d)) * χᵣ' m.deg d.deg := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun c m => congrArg scalar (h₁ c m), fun m d => congrArg scalar (h₂ m d)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun c m => hom_ext (h₁ c m), fun m d => hom_ext (h₂ m d)⟩

/-- The identity functor of the pointed category of the integers over the rationals, with
trivial lineators. -/
def Pointed.plainId : BimoduleFunctor ℚ (Pointed (trivialBicharacter ℚ ℤ))
    (Pointed (trivialBicharacter ℚ ℤ)) (Pointed (trivialBicharacter ℚ ℤ))
    (Pointed (trivialBicharacter ℚ ℤ)) :=
  idBimoduleFunctor (trivialBicharacter ℚ ℤ) (fun _ _ => 1) (fun _ _ => 1)
    (fun _ _ _ => (one_mul 1).symm) (fun _ _ _ => (one_mul 1).symm) (fun _ _ _ => rfl)

/-- The identity functor of the pointed category of the integers over the rationals, with
trivial left lineators and with right lineators the sign character `(-1) ^ d`. -/
def Pointed.signId : BimoduleFunctor ℚ (Pointed (trivialBicharacter ℚ ℤ))
    (Pointed (trivialBicharacter ℚ ℤ)) (Pointed (trivialBicharacter ℚ ℤ))
    (Pointed (trivialBicharacter ℚ ℤ)) :=
  idBimoduleFunctor (trivialBicharacter ℚ ℤ) (fun _ _ => 1) (fun _ d => (-1) ^ d)
    (fun _ _ _ => (one_mul 1).symm) (fun _ d d' => (zpow_add (-1 : ℚˣ) d d').trans (mul_comm _ _))
    (fun _ _ _ => mul_comm _ _)

/-- A natural transformation from `Pointed.plainId` to `Pointed.signId` all of whose scalars
are `1`, such as the identity, commutes with the left lineators. -/
theorem Pointed.δₗ_plainId_signId (η : plainId.toFunctor ⟶ signId.toFunctor)
    (hη : ∀ m, scalar (η.app m) = 1) (c m : Pointed (trivialBicharacter ℚ ℤ)) :
    δₗ plainId.toFunctor c m ≫ (c ⊴ₗ η.app m) = η.app (c ⊙ₗ m) ≫ δₗ signId.toFunctor c m :=
  hom_ext (by
    rw [scalar_comp, scalar_comp, scalar_actionHomRight_left, hη, hη]
    rfl)

/-- A natural transformation from `Pointed.plainId` to `Pointed.signId` all of whose scalars
are `1`, such as the identity, is not a bimodule transformation: it does not commute with
the right lineators. -/
theorem Pointed.not_isBimoduleTransformation_plainId_signId
    (η : plainId.toFunctor ⟶ signId.toFunctor) (hη : ∀ m, scalar (η.app m) = 1) :
    ¬ IsBimoduleTransformation (Pointed (trivialBicharacter ℚ ℤ))
      (Pointed (trivialBicharacter ℚ ℤ)) η := by
  intro h
  have h₁ := congrArg scalar (h.2 (⟨0⟩ : Pointed (trivialBicharacter ℚ ℤ)) ⟨1⟩)
  rw [scalar_comp, scalar_comp, scalar_actionHomLeft_right, hη, hη] at h₁
  change ((1 : ℚˣ) : ℚ) * 1 = 1 * (((-1 : ℚˣ) ^ (1 : ℤ) : ℚˣ) : ℚ) at h₁
  norm_num at h₁

/-- The left lineators of a bimodule endofunctor of the pointed category have non-zero
scalars. -/
theorem Pointed.scalar_δₗ_ne_zero
    (F : BimoduleFunctor K (Pointed b) (Pointed b) (Pointed b) (Pointed b)) (c m : Pointed b) :
    scalar (δₗ F.toFunctor c m) ≠ 0 := by
  intro h
  have h₁ := congrArg scalar (Functor.LeftLinear.δₗ_comp_μₗ (F := F.toFunctor) c m)
  rw [scalar_comp, h, zero_mul, scalar_id] at h₁
  exact zero_ne_one h₁

/-- The right lineators of a bimodule endofunctor of the pointed category have non-zero
scalars. -/
theorem Pointed.scalar_δᵣ_ne_zero
    (F : BimoduleFunctor K (Pointed b) (Pointed b) (Pointed b) (Pointed b)) (m d : Pointed b) :
    scalar (δᵣ F.toFunctor m d) ≠ 0 := by
  intro h
  have h₁ := congrArg scalar (Functor.RightLinear.δᵣ_comp_μᵣ (F := F.toFunctor) m d)
  rw [scalar_comp, h, zero_mul, scalar_id] at h₁
  exact zero_ne_one h₁

/-- Translation by `h` on the pointed category: the functor that adds `h` to the degree of
an object and keeps the scalar of a morphism. -/
def Pointed.translation (b : Bicharacter G K) (h : G) : Pointed b ⥤ Pointed b where
  obj x := ⟨x.deg + h⟩
  map f := ⟨scalar f, fun hne => scalar_eq_zero f fun h' => hne (congrArg (· + h) h')⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The degree of a translated object. -/
@[simp] theorem Pointed.deg_translation_obj (h : G) (x : Pointed b) :
    ((translation b h).obj x).deg = x.deg + h :=
  rfl

/-- The scalar of a translated morphism. -/
@[simp] theorem Pointed.scalar_translation_map (h : G) {x y : Pointed b} (f : x ⟶ y) :
    scalar ((translation b h).map f) = scalar f :=
  rfl

/-- Translation is right exact linear: it is additive, linear and an equivalence. -/
theorem Pointed.isRightExactLinear_translation (h : G) :
    IsRightExactLinear K (translation b h) := by
  have : (translation b h).Additive := ⟨rfl⟩
  have : (translation b h).Linear K := ⟨fun _ _ => rfl⟩
  have : (translation b h).Faithful := ⟨fun {x y} f g h' => by
    have h₁ : scalar ((translation b h).map f) = scalar ((translation b h).map g) := by rw [h']
    exact hom_ext h₁⟩
  have : (translation b h).Full :=
    ⟨fun g => ⟨⟨scalar g, fun hne => scalar_eq_zero g fun h' => hne (add_right_cancel h')⟩, rfl⟩⟩
  have : (translation b h).EssSurj :=
    ⟨fun y => ⟨⟨y.deg - h⟩, ⟨isoOfUnit 1 (sub_add_cancel y.deg h)⟩⟩⟩
  have : (translation b h).IsEquivalence := {}
  exact isRightExactLinear_of_isLeftAdjoint K (translation b h)

/-- Translating after acting on the left has the same degree as acting after
translating. -/
theorem Pointed.deg_translation_actionObj_left (h : G) (c m : Pointed b) :
    ((translation b h).obj (c ⊙ₗ m)).deg = (c ⊙ₗ (translation b h).obj m).deg :=
  add_assoc c.deg m.deg h

/-- Translating after acting on the right has the same degree as acting after
translating. -/
theorem Pointed.deg_translation_actionObj_right (h : G) (m d : Pointed b) :
    ((translation b h).obj (m ⊙ᵣ d)).deg = ((translation b h).obj m ⊙ᵣ d).deg :=
  add_right_comm m.deg d.deg h

/-- Translation commutes with the left action of the pointed category on itself, through
the isomorphisms `(c + m) + h = c + (m + h)` with scalar `1`. -/
@[instance_reducible]
def Pointed.translationLeftLinear (b : Bicharacter G K) (h : G) :
    (translation b h).LeftLinear (Pointed b) where
  μₗ c m := ofScalar 1 (deg_translation_actionObj_left h c m).symm
  δₗ c m := ofScalar 1 (deg_translation_actionObj_left h c m)
  μₗ_naturality_left f m := hom_ext (by simp)
  μₗ_naturality_right c _ _ f := hom_ext (by simp)
  μₗ_associativity c c' m := hom_ext (by simp)
  μₗ_unitality m := hom_ext (by simp)
  δₗ_naturality_left f m := hom_ext (by simp)
  δₗ_naturality_right c _ _ f := hom_ext (by simp)
  δₗ_associativity c c' m := hom_ext (by simp)
  δₗ_unitality_inv m := hom_ext (by simp)
  μₗ_comp_δₗ c m := hom_ext (by simp)
  δₗ_comp_μₗ c m := hom_ext (by simp)

/-- Translation commutes with the right action of the pointed category on itself, through
the isomorphisms `(m + d) + h = (m + h) + d` with scalar `1`. -/
@[instance_reducible]
def Pointed.translationRightLinear (b : Bicharacter G K) (h : G) :
    (translation b h).RightLinear (Pointed b) where
  μᵣ m d := ofScalar 1 (deg_translation_actionObj_right h m d).symm
  δᵣ m d := ofScalar 1 (deg_translation_actionObj_right h m d)
  μᵣ_naturality_right m _ _ f := hom_ext (by simp)
  μᵣ_naturality_left f d := hom_ext (by simp)
  μᵣ_associativity m d d' := hom_ext (by simp)
  μᵣ_unitality m := hom_ext (by simp)
  δᵣ_naturality_right m _ _ f := hom_ext (by simp)
  δᵣ_naturality_left f d := hom_ext (by simp)
  δᵣ_associativity m d d' := hom_ext (by simp)
  δᵣ_unitality_inv m := hom_ext (by simp)
  μᵣ_comp_δᵣ m d := hom_ext (by simp)
  δᵣ_comp_μᵣ m d := hom_ext (by simp)

/-- Translation by `h`, as a bimodule functor of the pointed category over itself: its
underlying functor is not the identity, and its lineators are the rebracketings
`(c + m) + h = c + (m + h)` and `(m + d) + h = (m + h) + d`. -/
def Pointed.translationBimoduleFunctor (b : Bicharacter G K) (h : G) :
    BimoduleFunctor K (Pointed b) (Pointed b) (Pointed b) (Pointed b) where
  toFunctor := translation b h
  leftLinear := translationLeftLinear b h
  rightLinear := translationRightLinear b h
  isRightExactLinear := isRightExactLinear_translation h
  middle _ _ _ := hom_ext rfl

/-- The underlying functor of the translation bimodule functor adds `h` to degrees. -/
theorem Pointed.deg_translationBimoduleFunctor_obj (h : G) (x : Pointed b) :
    ((translationBimoduleFunctor b h).toFunctor.obj x).deg = x.deg + h :=
  rfl

/-- For `h ≠ 0` the translation bimodule functor moves every object to a non-isomorphic
one: its underlying functor is not isomorphic to the identity functor. -/
theorem Pointed.not_nonempty_iso_translationBimoduleFunctor_obj {h : G} (hh : h ≠ 0)
    (x : Pointed b) : ¬ Nonempty ((translationBimoduleFunctor b h).toFunctor.obj x ≅ x) := by
  rw [nonempty_iso_iff]
  change ¬ (x.deg + h = x.deg)
  simpa using hh

/-- The lineators of the translation bimodule functor have scalar `1`. -/
theorem Pointed.scalar_δₗ_translationBimoduleFunctor (h : G) (c m : Pointed b) :
    scalar (δₗ (translationBimoduleFunctor b h).toFunctor c m) = 1 :=
  rfl

/-- The right lineators of the translation bimodule functor have scalar `1`. -/
theorem Pointed.scalar_δᵣ_translationBimoduleFunctor (h : G) (m d : Pointed b) :
    scalar (δᵣ (translationBimoduleFunctor b h).toFunctor m d) = 1 :=
  rfl

/-- A natural transformation from `Pointed.plainId` to itself is a bimodule transformation
exactly when all its scalars are equal: the bimodule endomorphisms of the identity functor
with trivial lineators are the scalars. -/
theorem Pointed.isBimoduleTransformation_plainId_iff
    (η : plainId.toFunctor ⟶ plainId.toFunctor) :
    IsBimoduleTransformation (Pointed (trivialBicharacter ℚ ℤ))
        (Pointed (trivialBicharacter ℚ ℤ)) η ↔
      ∀ m, scalar (η.app m) = scalar (η.app ⟨0⟩) := by
  constructor
  · intro h m
    have h₁ := congrArg scalar (h.1 m ⟨0⟩)
    have e : (m ⊙ₗ (⟨0⟩ : Pointed (trivialBicharacter ℚ ℤ))) = m :=
      congrArg Pointed.mk (add_zero m.deg)
    rw [scalar_comp, scalar_comp, scalar_actionHomRight_left] at h₁
    change (1 : ℚ) * _ = _ * (1 : ℚ) at h₁
    rw [one_mul, mul_one, e] at h₁
    exact h₁.symm
  · intro h
    refine ⟨fun c m => hom_ext ?_, fun m d => hom_ext ?_⟩
    · rw [scalar_comp, scalar_comp, scalar_actionHomRight_left, h m, h (c ⊙ₗ m)]
      change (1 : ℚ) * _ = _ * (1 : ℚ)
      rw [one_mul, mul_one]
    · rw [scalar_comp, scalar_comp, scalar_actionHomLeft_right, h m, h (m ⊙ᵣ d)]
      change (1 : ℚ) * _ = _ * (1 : ℚ)
      rw [one_mul, mul_one]

/-- Every bimodule transformation from `Pointed.plainId` to `Pointed.signId` is zero: the
left lineators force its scalars to be constant along translation by `1`, the right
lineators force them to change sign. -/
theorem Pointed.scalar_app_eq_zero_of_isBimoduleTransformation_plainId_signId
    (η : plainId.toFunctor ⟶ signId.toFunctor)
    (h : IsBimoduleTransformation (Pointed (trivialBicharacter ℚ ℤ))
      (Pointed (trivialBicharacter ℚ ℤ)) η) (m : Pointed (trivialBicharacter ℚ ℤ)) :
    scalar (η.app m) = 0 := by
  have h₁ := congrArg scalar (h.1 (⟨1⟩ : Pointed (trivialBicharacter ℚ ℤ)) m)
  have h₂ := congrArg scalar (h.2 m (⟨1⟩ : Pointed (trivialBicharacter ℚ ℤ)))
  have e : ((⟨1⟩ : Pointed (trivialBicharacter ℚ ℤ)) ⊙ₗ m) =
      m ⊙ᵣ (⟨1⟩ : Pointed (trivialBicharacter ℚ ℤ)) :=
    congrArg Pointed.mk (add_comm 1 m.deg)
  rw [scalar_comp, scalar_comp, scalar_actionHomRight_left] at h₁
  rw [scalar_comp, scalar_comp, scalar_actionHomLeft_right] at h₂
  change (1 : ℚ) * _ = _ * (1 : ℚ) at h₁
  change (1 : ℚ) * _ = _ * (((-1 : ℚˣ) ^ (1 : ℤ) : ℚˣ) : ℚ) at h₂
  rw [one_mul, mul_one, e] at h₁
  rw [one_mul, ← h₁] at h₂
  norm_num at h₂
  linarith

/-- The identity functor of the pointed category of the integers over the rationals, with
left lineators the sign character `(-1) ^ c` and right lineators the sign character
`(-1) ^ d`. -/
def Pointed.signSignId : BimoduleFunctor ℚ (Pointed (trivialBicharacter ℚ ℤ))
    (Pointed (trivialBicharacter ℚ ℤ)) (Pointed (trivialBicharacter ℚ ℤ))
    (Pointed (trivialBicharacter ℚ ℤ)) :=
  idBimoduleFunctor (trivialBicharacter ℚ ℤ) (fun c _ => (-1) ^ c) (fun _ d => (-1) ^ d)
    (fun c c' _ => zpow_add (-1 : ℚˣ) c c')
    (fun _ d d' => (zpow_add (-1 : ℚˣ) d d').trans (mul_comm _ _)) (fun _ _ _ => mul_comm _ _)

/-- A bimodule transformation that is not an identity: the natural transformation with
scalars `(-1) ^ m` from `Pointed.plainId` to `Pointed.signSignId`. The lineators of the two
functors differ by the coboundary of `m ↦ (-1) ^ m`. -/
theorem Pointed.isBimoduleTransformation_plainId_signSignId :
    IsBimoduleTransformation (Pointed (trivialBicharacter ℚ ℤ))
      (Pointed (trivialBicharacter ℚ ℤ))
      (show plainId.toFunctor ⟶ signSignId.toFunctor from
        (autOfUnits fun m => (-1 : ℚˣ) ^ m).hom) := by
  have key : ∀ x y : ℤ, ((1 : ℚˣ) : ℚ) * (((-1 : ℚˣ) ^ y : ℚˣ) : ℚ) =
      (((-1 : ℚˣ) ^ (x + y) : ℚˣ) : ℚ) * (((-1 : ℚˣ) ^ x : ℚˣ) : ℚ) := by
    intro x y
    rw [← Units.val_mul, ← Units.val_mul, one_mul, zpow_add, mul_comm ((-1 : ℚˣ) ^ x),
      mul_assoc, ← mul_zpow]
    simp
  refine ⟨fun c m => hom_ext ?_, fun m d => hom_ext ?_⟩
  · exact key c.deg m.deg
  · have := key d.deg m.deg
    rw [add_comm] at this
    exact this

/-- The identity, with all scalars `1`, is not a bimodule transformation from
`Pointed.plainId` to `Pointed.signSignId`. -/
theorem Pointed.not_isBimoduleTransformation_plainId_signSignId
    (η : plainId.toFunctor ⟶ signSignId.toFunctor) (hη : ∀ m, scalar (η.app m) = 1) :
    ¬ IsBimoduleTransformation (Pointed (trivialBicharacter ℚ ℤ))
      (Pointed (trivialBicharacter ℚ ℤ)) η := by
  intro h
  have h₁ := congrArg scalar (h.1 (⟨1⟩ : Pointed (trivialBicharacter ℚ ℤ)) ⟨0⟩)
  rw [scalar_comp, scalar_comp, scalar_actionHomRight_left, hη, hη] at h₁
  change ((1 : ℚˣ) : ℚ) * 1 = 1 * (((-1 : ℚˣ) ^ (1 : ℤ) : ℚˣ) : ℚ) at h₁
  norm_num at h₁

end Pointed

section VectorSpaces

open FiniteModules DualNumber

attribute [local instance] vectLeftAction vectRightAction vectBimoduleCategory
  finite_dualNumber isNoetherianRing_dualNumber

variable (k : Type w) [Field k] {A B : Type w} [Ring A] [Algebra k A] [Module.Finite k A]
  [Ring B] [Algebra k B] [Module.Finite k B]

/-- For finite-dimensional vector spaces acting on finitely generated modules over two
finite-dimensional algebras, the underlying functors of bimodule functors are exactly the
right exact linear functors. -/
theorem BimoduleFunctor.exists_toFunctor_eq_iff (F : FGModuleCat.{w} A ⥤ FGModuleCat.{w} B) :
    (∃ G : BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} A)
      (FGModuleCat.{w} B), G.toFunctor = F) ↔ IsRightExactLinear k F :=
  ⟨fun ⟨G, h⟩ => h ▸ G.isRightExactLinear,
    fun hF => ⟨vectBimoduleFunctor k F hF, vectBimoduleFunctor_toFunctor k F hF⟩⟩

/-- For finite-dimensional vector spaces acting on finitely generated modules over two
finite-dimensional algebras, every natural transformation between bimodule functors is a
bimodule transformation. -/
theorem BimoduleFunctor.isBimoduleTransformation_vect
    (F G : BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} A)
      (FGModuleCat.{w} B)) (η : F.toFunctor ⟶ G.toFunctor) :
    IsBimoduleTransformation (FGModuleCat.{w} k) (FGModuleCat.{w} k) η :=
  isBimoduleTransformation_of_natTrans (isRightExactBilinear_vectLeftAction k A)
    (isRightExactBilinear_vectRightAction k A) F.isRightExactLinear η

/-- Over the dual numbers there is a bimodule functor that does not preserve monomorphisms,
so is neither left exact nor exact. -/
theorem BimoduleFunctor.exists_not_mono_map :
    ∃ (F : BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k)
        (FGModuleCat.{w} (DualNumber k)) (FGModuleCat.{w} (DualNumber k)))
      (X Y : FGModuleCat.{w} (DualNumber k)) (f : X ⟶ Y), Mono f ∧ ¬ Mono (F.toFunctor.map f) := by
  have := fgModuleCat_monoidalLinear_of_commRing k (DualNumber k)
  have h : IsRightExactLinear k (tensorRight (epsObj k)) :=
    ⟨inferInstance, inferInstance, preservesFiniteColimits_tensorRight_fgModuleCat _⟩
  exact ⟨vectBimoduleFunctor k (tensorRight (epsObj k)) h, _, _, epsIncl k, mono_epsIncl k,
    not_mono_epsIncl_whiskerRight k⟩

/-- Taking the submodule killed by `ε` underlies no bimodule functor: it is not right
exact. -/
theorem BimoduleFunctor.not_exists_toFunctor_eq_epsTorsion :
    ¬ ∃ G : BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k)
        (FGModuleCat.{w} (DualNumber k)) (FGModuleCat.{w} (DualNumber k)),
      G.toFunctor = epsTorsion k := by
  rintro ⟨G, hG⟩
  exact not_preservesEpimorphisms_epsTorsion k
    ⟨fun f _ => IsRightExactLinear.epi_map k (hG ▸ G.isRightExactLinear) f⟩

end VectorSpaces

end TensorCat

/-! ### The bimodule functors of `MonoidalCategory.BimoduleFunctor` -/

namespace ComplementaryLemmas.BimoduleFunctorLink

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section General

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] {M N : Type u} [Category.{v} M] [Category.{v} N]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N]

/-- The condition on a bimodule transformation, for the inverse lineators
`c ⊙ₗ F m ⟶ F (c ⊙ₗ m)` and `F m ⊙ᵣ d ⟶ F (m ⊙ᵣ d)`. -/
theorem isBimoduleTransformation_iff {F G : M ⥤ N} [F.LeftLinear C] [F.RightLinear D]
    [G.LeftLinear C] [G.RightLinear D] {η : F ⟶ G} : IsBimoduleTransformation C D η ↔
      (∀ (c : C) (m : M), μₗ F c m ≫ η.app (c ⊙ₗ m) = c ⊴ₗ η.app m ≫ μₗ G c m) ∧
        ∀ (m : M) (d : D), μᵣ F m d ≫ η.app (m ⊙ᵣ d) = η.app m ⊵ᵣ d ≫ μᵣ G m d := by
  refine and_congr (forall₂_congr fun c m => ⟨fun h => ?_, fun h => ?_⟩)
    (forall₂_congr fun m d => ⟨fun h => ?_, fun h => ?_⟩)
  · simpa using (congrArg (μₗ F c m ≫ · ≫ μₗ G c m) h).symm
  · simpa using (congrArg (δₗ F c m ≫ · ≫ δₗ G c m) h).symm
  · simpa using (congrArg (μᵣ F m d ≫ · ≫ μᵣ G m d) h).symm
  · simpa using (congrArg (δᵣ F m d ≫ · ≫ δᵣ G m d) h).symm

end General

section Link

variable {k : Type w} [Field k]
variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleAction C D N]

/-- A bimodule action in the sense of `MonoidalCategory.BimoduleAction` is a bimodule category,
with the same middle associator. -/
@[reducible] def bimoduleCategoryOfAction (C D M : Type u) [Category.{v} C] [MonoidalCategory C]
    [Category.{v} D] [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleAction C D M] : BimoduleCategory C D M where
  middleAssocIso c m d := BimoduleAction.middleAssoc c m d
  middleAssocIso_hom_naturality {c c' m m' d d'} f g h := by
    simp only [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
      MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    rw [BimoduleAction.middleAssoc_naturality_right,
      reassoc_of% (BimoduleAction.middleAssoc_naturality_mid (B := D) c' g d),
      reassoc_of% (BimoduleAction.middleAssoc_naturality_left (B := D) f m d)]
  pentagon_left c c' m d := (BimoduleAction.pentagon_left c c' m d).symm
  pentagon_right c m d d' := BimoduleAction.pentagon_right c m d d'
  triangle_left m d := BimoduleAction.triangle_left m d
  triangle_right c m := BimoduleAction.triangle_right c m

attribute [local instance] bimoduleCategoryOfAction

/-- Bimodule functors are the bimodule functors in the sense of
`MonoidalCategory.BimoduleFunctor` whose underlying functor is right exact linear. -/
def equivSubtype : TensorCat.BimoduleFunctor k C D M N ≃
    {G : MonoidalCategory.BimoduleFunctor C D M N // IsRightExactLinear k G.functor} where
  toFun F := ⟨{
    functor := F.toFunctor
    μ_middleAssoc c m d := by
      have h := F.middle c m d
      rw [← cancel_mono (δₗ F.toFunctor c (m ⊙ᵣ d) ≫ c ⊴ₗ δᵣ F.toFunctor m d),
        ← cancel_epi (δᵣ F.toFunctor (c ⊙ₗ m) d ≫ δₗ F.toFunctor c m ⊵ᵣ d)]
      simp only [Category.assoc]
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc, Functor.LeftLinear.δₗ_comp_μₗ,
        MonoidalRightAction.id_actionHomLeft, Category.id_comp,
        Functor.RightLinear.δᵣ_comp_μᵣ_assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc,
        ← MonoidalLeftAction.actionHomRight_comp, Functor.RightLinear.μᵣ_comp_δᵣ,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id]
      exact h }, F.isRightExactLinear⟩
  invFun G := {
    toFunctor := G.1.functor
    isRightExactLinear := G.2
    middle c m d := by
      have h : μₗ G.1.functor c m ⊵ᵣ d ≫ μᵣ G.1.functor (c ⊙ₗ m) d ≫
          G.1.functor.map (BimoduleCategory.middleAssocIso c m d).hom =
        (BimoduleCategory.middleAssocIso c (G.1.functor.obj m) d).hom ≫
          c ⊴ₗ μᵣ G.1.functor m d ≫ μₗ G.1.functor c (m ⊙ᵣ d) := G.1.μ_middleAssoc c m d
      rw [← cancel_epi (μₗ G.1.functor c m ⊵ᵣ d ≫ μᵣ G.1.functor (c ⊙ₗ m) d),
        ← cancel_mono (c ⊴ₗ μᵣ G.1.functor m d ≫ μₗ G.1.functor c (m ⊙ᵣ d))]
      simp only [Category.assoc]
      rw [reassoc_of% h, Functor.LeftLinear.μₗ_comp_δₗ_assoc,
        ← MonoidalLeftAction.actionHomRight_comp_assoc, Functor.RightLinear.μᵣ_comp_δᵣ,
        MonoidalLeftAction.actionHomRight_id, Category.id_comp,
        Functor.RightLinear.μᵣ_comp_δᵣ_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
        Functor.LeftLinear.μₗ_comp_δₗ, MonoidalRightAction.id_actionHomLeft, Category.id_comp] }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bimodule transformations are the morphisms of `MonoidalCategory.BimoduleFunctor`. -/
theorem isBimoduleTransformation_iff_exists_hom (F G : TensorCat.BimoduleFunctor k C D M N)
    (η : F.toFunctor ⟶ G.toFunctor) : IsBimoduleTransformation C D η ↔
      ∃ θ : (equivSubtype F).1 ⟶ (equivSubtype G).1, θ.natTrans = η :=
  isBimoduleTransformation_iff.trans ⟨fun h => ⟨⟨η, h.1, h.2⟩, rfl⟩, by
    rintro ⟨θ, rfl⟩
    exact ⟨θ.comm_left, θ.comm_right⟩⟩

end Link

end ComplementaryLemmas.BimoduleFunctorLink
