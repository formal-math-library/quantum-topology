import Canon.AlgebraicGeometry.IndScheme.Basic
import Mathlib.AlgebraicGeometry.Sites.Fpqc

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.IndScheme.Basic

/-- The underlying scheme of an affine scheme is affine. -/
instance isAffine_forgetToScheme_obj (T : AffineScheme.{u}) :
    IsAffine (AffineScheme.forgetToScheme.obj T) :=
  isAffine_affineScheme T

/-- Naturality of a map of affine points, along any map of affine schemes. -/
lemma affinePoints_app_comp {U X : Scheme.{u}}
    (η : Scheme.affinePoints.obj U ⟶ Scheme.affinePoints.obj X) {S T : AffineScheme.{u}}
    (w : AffineScheme.forgetToScheme.obj S ⟶ AffineScheme.forgetToScheme.obj T)
    (s : AffineScheme.forgetToScheme.obj T ⟶ U) :
    η.app (op S) (w ≫ s) = w ≫ η.app (op T) s := by
  obtain ⟨q, rfl⟩ := AffineScheme.forgetToScheme.map_surjective w
  simpa using NatTrans.naturality_apply η q.op s

/-- Two maps of schemes agreeing on all affine points are equal. -/
lemma hom_ext_affinePoints {W X : Scheme.{u}} {a b : W ⟶ X}
    (h : ∀ (S : AffineScheme.{u}) (s : AffineScheme.forgetToScheme.obj S ⟶ W), s ≫ a = s ≫ b) :
    a = b :=
  W.affineCover.hom_ext _ _ fun _ => h (AffineScheme.of (Spec _)) _

/-- Maps of affine points are compatible with maps that agree before applying them. -/
lemma affinePoints_compat {U X : Scheme.{u}}
    (η : Scheme.affinePoints.obj U ⟶ Scheme.affinePoints.obj X) {T₁ T₂ : AffineScheme.{u}}
    {P : Scheme.{u}} (p₁ : P ⟶ AffineScheme.forgetToScheme.obj T₁)
    (p₂ : P ⟶ AffineScheme.forgetToScheme.obj T₂) (f₁ : AffineScheme.forgetToScheme.obj T₁ ⟶ U)
    (f₂ : AffineScheme.forgetToScheme.obj T₂ ⟶ U) (h : p₁ ≫ f₁ = p₂ ≫ f₂) :
    p₁ ≫ η.app (op T₁) f₁ = p₂ ≫ η.app (op T₂) f₂ :=
  hom_ext_affinePoints fun S s => by
    rw [← Category.assoc, ← Category.assoc, ← affinePoints_app_comp, ← affinePoints_app_comp,
      Category.assoc, Category.assoc, h]

/-- The gluing step, in the abstract. -/
lemma affinePoints_spec_aux {U X : Scheme.{u}}
    (η : Scheme.affinePoints.obj U ⟶ Scheme.affinePoints.obj X) {S T S' : AffineScheme.{u}}
    {P : Scheme.{u}} (φ : U ⟶ X) (s : AffineScheme.forgetToScheme.obj S' ⟶ P)
    (p₁ : P ⟶ AffineScheme.forgetToScheme.obj S) (p₂ : P ⟶ AffineScheme.forgetToScheme.obj T)
    (t : AffineScheme.forgetToScheme.obj S ⟶ U) (f : AffineScheme.forgetToScheme.obj T ⟶ U)
    (h : p₁ ≫ t = p₂ ≫ f) (hf : f ≫ φ = η.app (op T) f) :
    s ≫ p₁ ≫ t ≫ φ = s ≫ p₁ ≫ η.app (op S) t := by
  rw [reassoc_of% h, hf, ← Category.assoc, ← Category.assoc s p₁, ← affinePoints_app_comp,
    ← affinePoints_app_comp, Category.assoc, Category.assoc, h]

/-- The glued preimage of a map of affine points. -/
noncomputable def affinePointsPreimage {U X : Scheme.{u}}
    (η : Scheme.affinePoints.obj U ⟶ Scheme.affinePoints.obj X) : U ⟶ X :=
  U.affineCover.glueMorphisms
    (fun i => η.app (op (AffineScheme.of (Spec _))) (U.affineCover.f i))
    fun _ _ => affinePoints_compat η _ _ _ _ pullback.condition

lemma ι_affinePointsPreimage {U X : Scheme.{u}}
    (η : Scheme.affinePoints.obj U ⟶ Scheme.affinePoints.obj X) (i : U.affineCover.I₀) :
    U.affineCover.f i ≫ affinePointsPreimage η =
      η.app (op (AffineScheme.of (Spec _))) (U.affineCover.f i) :=
  Scheme.Cover.ι_glueMorphisms _ _ _ _

lemma affinePointsPreimage_spec {U X : Scheme.{u}}
    (η : Scheme.affinePoints.obj U ⟶ Scheme.affinePoints.obj X) (S : AffineScheme.{u})
    (t : AffineScheme.forgetToScheme.obj S ⟶ U) : t ≫ affinePointsPreimage η = η.app (op S) t :=
  Scheme.Cover.hom_ext (U.affineCover.pullback₁ t) _ _ fun i => hom_ext_affinePoints fun _ s =>
    affinePoints_spec_aux η (T := AffineScheme.of (Spec _)) _ s _ _ t (U.affineCover.f i)
      pullback.condition (ι_affinePointsPreimage η i)

instance affinePoints_faithful : Scheme.affinePoints.{u}.Faithful where
  map_injective h := hom_ext_affinePoints fun S s =>
    ConcreteCategory.congr_hom (congr_app h (op S)) s

instance affinePoints_full : Scheme.affinePoints.{u}.Full where
  map_surjective {U X} η :=
    ⟨affinePointsPreimage η, by
      ext S t
      exact affinePointsPreimage_spec η S.unop t⟩

/-- The identity of a prestack is étale and surjective, relative to schemes. -/
lemma etale_surjective_relative_id (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    (@Etale ⊓ @Surjective : MorphismProperty Scheme.{u}).relative Scheme.affinePoints (𝟙 Y) := by
  have : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{u}) :=
    (HasRingHomProperty.instIsZariskiLocalAtTarget.{u} @Etale).toRespects
  have : (@Etale ⊓ @Surjective : MorphismProperty Scheme.{u}).RespectsIso :=
    MorphismProperty.RespectsIso.inf _ _
  refine MorphismProperty.relative.of_exists
    (fun S g => ⟨S, g, 𝟙 S, by simpa using IsPullback.of_id_snd, ?_⟩)
  exact ⟨inferInstance, inferInstance⟩

/-- Restriction of affine points along a map of underlying schemes. -/
lemma affinePoints_obj_map_preimage (X : Scheme.{u}) {S T : AffineScheme.{u}}
    (p : AffineScheme.forgetToScheme.obj S ⟶ AffineScheme.forgetToScheme.obj T)
    (y : AffineScheme.forgetToScheme.obj T ⟶ X) :
    (Scheme.affinePoints.obj X).map (AffineScheme.forgetToScheme.preimage p).op y = p ≫ y := by
  show AffineScheme.forgetToScheme.map (AffineScheme.forgetToScheme.preimage p) ≫ y = p ≫ y
  rw [Functor.map_preimage]

/-- The sheaf law for finite jointly surjective étale families of affines, for the points
of a scheme: representable presheaves are fppf sheaves. -/
lemma isSheafFor_affinePoints (X : Scheme.{u}) ⦃S : AffineScheme.{u}⦄ (J : Type u) [Finite J]
    (T : J → AffineScheme.{u}) (g : ∀ j, T j ⟶ S)
    (etale : ∀ j, Etale (AffineScheme.forgetToScheme.map (g j)))
    (surj : ∀ s : AffineScheme.forgetToScheme.obj S,
      ∃ j, ∃ t, (AffineScheme.forgetToScheme.map (g j)).base t = s) :
    Presieve.IsSheafFor (Scheme.affinePoints.obj X) (Presieve.ofArrows T g) := by
  have hmem : Presieve.ofArrows (fun j => AffineScheme.forgetToScheme.obj (T j))
      (fun j => AffineScheme.forgetToScheme.map (g j)) ∈
      Scheme.fppfPrecoverage (AffineScheme.forgetToScheme.obj S) := by
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun s => (surj s).imp fun j ⟨t, ht⟩ => ⟨t, ht⟩, fun j => ⟨inferInstance, inferInstance⟩⟩
  have hsh := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := Scheme.fppfTopology) (yoneda.obj X)).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck hmem)
  rw [Presieve.isSheafFor_arrows_iff_pullbacks] at hsh
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  obtain ⟨t, ht, hu⟩ := hsh x fun i j => by
    have hc := pullback.condition (f := AffineScheme.forgetToScheme.map (g i))
      (g := AffineScheme.forgetToScheme.map (g j))
    have := hx i j (AffineScheme.of (pullback (AffineScheme.forgetToScheme.map (g i))
        (AffineScheme.forgetToScheme.map (g j))))
      (AffineScheme.forgetToScheme.preimage (pullback.fst (AffineScheme.forgetToScheme.map (g i))
        (AffineScheme.forgetToScheme.map (g j))))
      (AffineScheme.forgetToScheme.preimage (pullback.snd (AffineScheme.forgetToScheme.map (g i))
        (AffineScheme.forgetToScheme.map (g j))))
      (AffineScheme.forgetToScheme.map_injective (by
        rw [Functor.map_comp, Functor.map_comp]
        erw [Functor.map_preimage, Functor.map_preimage]
        exact hc))
    erw [affinePoints_obj_map_preimage, affinePoints_obj_map_preimage] at this
    simp only [yoneda_obj_map]
    exact this
  exact ⟨t, ht, fun t' ht' => hu t' ht'⟩

/-- The points of a scheme form an algebraic space. -/
theorem isAlgebraicSpace_scheme (X : Scheme.{u}) :
    IsAlgebraicSpace (Scheme.affinePoints.obj X) where
  isSheafFor := isSheafFor_affinePoints X
  relativelyRepresentable U g := by
    obtain ⟨g, rfl⟩ := Scheme.affinePoints.map_surjective g
    exact Functor.relativelyRepresentable.map _ g
  exists_atlas := ⟨X, 𝟙 _, etale_surjective_relative_id _⟩

/-- The affine line `𝔸¹_ℤ = Spec ℤ[t]` is an algebraic space (a scheme, BD §7.11.1 Remark). -/
theorem algSpA1 :
    IsAlgebraicSpace (Scheme.affinePoints.obj (Spec (CommRingCat.of (Polynomial ℤ)))) :=
  isAlgebraicSpace_scheme _

end RT.Witnesses.AlgebraicGeometry.IndScheme.Basic
