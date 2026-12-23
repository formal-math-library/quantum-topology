import Canon.Published2.DayConvolution.Braided
import Canon.CategoryTheory.Linear.DayConvolutionExtension
import Canon.Lemmas.CategoryTheory.Linear.GradedLine
import Canon.Lemmas.Links2.DayConvolution.Extension

/-!
# Tests of the braiding of the Day convolution monoidal structure

The Yoneda embedding is a braided monoidal functor. Over the graded lines the braiding of the presheaf
represented by a line of degree one with itself is the multiplication by `q`. Over a small linear braided monoidal category the
braided monoidal structure is the Day convolution extension of the structure of the base.
-/

namespace Published2.DayConvolution.BraidedSanity

open CategoryTheory MonoidalCategory Opposite
open CategoryTheory.Linear (LeftModule DayConvolution yonedaModule IsDayConvolutionExtension
  GradedLine)

universe w v u

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  (d : ∀ F G : LeftModule k C, DayConvolution k F G)

/-- The braiding of the product of two elements. -/
theorem braiding_hom_tmul {F G : LeftModule k C} {X Y : C} (f : F.obj.obj (op X))
    (g : G.obj.obj (op Y)) :
    ap ((braidedCategory d).braiding F G).hom (tmul (d F G) f g) =
      res (d G F).obj (β_ X Y).hom (tmul (d G F) g f) :=
  ap_braiding _ _ _ _

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] in
/-- Over the graded lines with the braiding `q ^ (a * b)`, the braiding of the presheaf represented by a
line of degree one with itself is the multiplication by `q`. -/
theorem braiding_hom_gradedLine {q : kˣ} (d : ∀ F G : LeftModule k (GradedLine q), DayConvolution k F G)
    {A : GradedLine q} (hA : A.deg = 1) :
    ((braidedCategory d).braiding ((yonedaModule k _).obj A) ((yonedaModule k _).obj A)).hom =
      (q : k) • 𝟙 _ := by
  have hq : (β_ A A).hom = (q : k) • 𝟙 (A ⊗ A) := GradedLine.hom_ext (by simp [hA])
  refine hom_ext (d _ _) fun X Y f g => (ap_braiding _ _ f g).trans ?_
  change _ = (q : k) • tmul (d _ _) f g
  conv_lhs => rw [← res_ofHom_id f, ← res_ofHom_id g]
  conv_rhs => rw [← res_ofHom_id f, ← res_ofHom_id g]
  rw [← res_tmul, ← res_tmul, ← res_comp, ← BraidedCategory.braiding_naturality, hq,
    Linear.comp_smul, Category.comp_id, res_smul]

/-- The Yoneda embedding is a braided monoidal functor. -/
theorem nonempty_braided :
    letI := monoidalCategory d
    letI := braidedCategory d
    Nonempty (yonedaModule k C).Braided :=
  letI := monoidalCategory d
  letI := braidedCategory d
  ⟨{ (coreMonoidal d).toMonoidal with braided := fun _ _ => (braiding_yonedaIso _ _).symm }⟩

/-- On a small linear braided monoidal category the structure is the Day convolution extension. -/
theorem isDayConvolutionExtension {k : Type w} [CommRing k] {A : Type w} [SmallCategory A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [BraidedCategory A] (d : ∀ F G : LeftModule k A, DayConvolution k F G) :
    letI := monoidalCategory d
    letI := braidedCategory d
    IsDayConvolutionExtension k A := by
  let := monoidalCategory d
  let := braidedCategory d
  refine ⟨nonempty_braided d, fun F => ⟨preservesColimitsOfShape_tensorLeft d F⟩,
    fun F => ⟨preservesColimitsOfShape_tensorRight d F⟩, fun F G => (d F G).unit,
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (ofHom (k := k) (𝟙 (𝟙_ A)))),
    fun F G => ⟨d F G, Iso.refl _, rfl⟩, fun {F F' G G'} a b X Y => ?_, fun F G H X Y Z => ?_,
    fun F G X Y => ?_, fun H v => ?_, fun F X => ?_, fun F X => ?_⟩
  · exact ModuleCat.hom_ext (TensorProduct.ext' fun f g => ap_map (d F G) (d F' G') a b f g)
  · exact ModuleCat.hom_ext (TensorProduct.ext_threefold fun f g h =>
      ap_associator (d F G) (d _ H) (d G H) (d F _) f g h)
  · exact ModuleCat.hom_ext (TensorProduct.ext' fun f g => ap_braiding (d F G) (d G F) f g)
  · let β : (yonedaModule k A).obj (𝟙_ A) ⟶ H := homOf (fun Y y => res H (toHom y) (v.hom (1 : k)))
      (fun _ _ => by rw [toHom_add, res_add]) (fun _ _ => by rw [toHom_smul, res_smul])
      (fun _ _ => by rw [toHom_res, res_comp])
    refine ⟨β, ModuleCat.hom_ext (LinearMap.ext_ring ?_), fun γ hγ => ap_ext fun Y y => ?_⟩
    · refine (congrArg (ap β) (one_smul k _)).trans ?_
      exact res_id H _
    · change ap γ y = res H (toHom y) (v.hom (1 : k))
      rw [← hγ]
      refine Eq.trans ?_ (congrArg (fun t => res H (toHom y) (ap γ t)) (one_smul k _)).symm
      refine Eq.trans ?_ (ap_res γ (toHom y) (ofHom (𝟙 (𝟙_ A))))
      exact congrArg (ap γ) (res_ofHom_id y).symm
  · refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext fun f => ?_)))
    refine (congrArg (fun t => ap (leftUnitor (d _ F)).hom (tmul (d _ F) t f)) (one_smul k _)).trans
      ((ap_leftUnitor _ _ f).trans ?_)
    rw [toHom_ofHom, id_whiskerRight, Category.id_comp]
    exact (congrArg (res F _) (one_smul k f)).symm
  · refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun f => LinearMap.ext_ring ?_))
    refine (congrArg (fun t => ap (rightUnitor (d F _)).hom (tmul (d F _) f t)) (one_smul k _)).trans
      ((ap_rightUnitor _ f _).trans ?_)
    rw [toHom_ofHom, whiskerLeft_id, Category.id_comp]
    exact (congrArg (res F _) (one_smul k f)).symm

end Published2.DayConvolution.BraidedSanity
