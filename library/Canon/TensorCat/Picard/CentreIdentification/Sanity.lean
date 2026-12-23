/-
Tests for the identification of `π₁` of the Brauer–Picard categorical group with the invertible
objects of the centre.
-/
import Canon.Lemmas.FurtherProofs.TensorCat.CentreUnits
import Canon.Lemmas.TensorCat.Picard.Presentation
import Canon.Lemmas.TensorCat.Picard.UnitAutomorphisms
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.Picard.CentreIdentification
import Canon.TensorCat.VecG.Braided

/-!
# Tests for the identification `π₁(BrPic(C)) = Inv Z(C)`

* Bimodule endofunctors of `C` commute up to isomorphism, so the condition does not depend on
  the equivalence of the unit object with `C`, and determines the isomorphism.
* On objects, the automorphism of `z` is tensoring with `z`.
* For vector spaces graded by the group of order three, the category `BrPic` exists, there is
  such an isomorphism, some object of the centre names an automorphism that is not the identity,
  and composing the isomorphism with inversion gives one that is not such an identification.
* For vector spaces graded by the group of order two, composing with an automorphism that keeps
  the underlying objects can also give one that is not: the half-braidings matter.
-/

noncomputable section

namespace TensorCat.CentreIdentificationSanity

open CategoryTheory MonoidalCategory FinBimodCat groupCohomology

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}

/-- Bimodule endofunctors of `C` commute up to isomorphism, as the centre is braided. -/
theorem endofunctors_commute (H L : regular C ⟶ regular C) : Nonempty (H ≫ L ≅ L ≫ H) := by
  let ev : Skeleton (regular C).endCat ≃* Skeleton (DrinfeldCenter C.carrier) :=
    @Skeleton.mulEquiv _ _ _ _ _ _ (regularEval C).asEquivalence (regularEvalMonoidal C)
  have hc : ∀ a b : Skeleton (DrinfeldCenter C.carrier), a * b = b * a := fun a b =>
    _root_.Quotient.inductionOn₂ a b fun X Y => by
      change toSkeleton X * toSkeleton Y = toSkeleton Y * toSkeleton X
      rw [← Skeleton.toSkeleton_tensorObj, ← Skeleton.toSkeleton_tensorObj]
      exact _root_.Quotient.sound ⟨β_ X Y⟩
  refine endClass_eq_iff.1 (ev.injective ?_)
  rw [endClass_comp, endClass_comp, map_mul, map_mul]
  exact hc _ _

section General

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

variable {P : Type*} [Category P] [MonoidalCategory P] {S : BrauerPicardPresentation k C P}
  {θ θ' : (Skeleton (DrinfeldCenter C.carrier))ˣ ≃* Aut (𝟙_ P)}

/-- Every equivalence of the unit object with `C` can be used. -/
theorem forall_equivalence (h : S.IsCentreIdentification θ)
    (F : (brauerPicardClass k C).toBimod (S.obj (𝟙_ P)) ⟶ regular C)
    (_hF : F.toFunctor.IsEquivalence) (z : DrinfeldCenter C.carrier)
    (z' : (Skeleton (DrinfeldCenter C.carrier))ˣ)
    (hz : (z' : Skeleton (DrinfeldCenter C.carrier)) = toSkeleton z) :
    Nonempty (S.map (θ z').hom ≫ F ≅ F ≫ ((regular C).leftCentreFunctor.obj z).1) := by
  obtain ⟨F₀, hF₀, h₀⟩ := h
  obtain ⟨G₀, ⟨η₀⟩, -⟩ := exists_inverse_of_isEquivalence F₀ hF₀
  obtain ⟨i⟩ := h₀ z z' hz
  let H : regular C ⟶ regular C := G₀ ≫ F
  let L : regular C ⟶ regular C := ((regular C).leftCentreFunctor.obj z).1
  obtain ⟨c⟩ := endofunctors_commute L H
  let e : F₀ ≫ H ≅ F := (Bicategory.associator F₀ G₀ F).symm ≪≫
    Bicategory.whiskerRightIso η₀ F ≪≫ Bicategory.leftUnitor F
  exact ⟨Bicategory.whiskerLeftIso _ e.symm ≪≫ (Bicategory.associator _ F₀ H).symm ≪≫
    Bicategory.whiskerRightIso i H ≪≫ Bicategory.associator F₀ L H ≪≫
    Bicategory.whiskerLeftIso F₀ c ≪≫ (Bicategory.associator F₀ H L).symm ≪≫
    Bicategory.whiskerRightIso e L⟩

/-- The isomorphism is determined by the condition. -/
theorem unique (h : S.IsCentreIdentification θ) (h' : S.IsCentreIdentification θ') : θ = θ' := by
  obtain ⟨F, hF, hθ⟩ := h
  refine MulEquiv.ext fun z' => Iso.ext (S.map_injective ?_)
  obtain ⟨z, hz⟩ := _root_.Quotient.exists_rep (z' : Skeleton (DrinfeldCenter C.carrier))
  obtain ⟨i⟩ := hθ z z' hz.symm
  obtain ⟨i'⟩ := forall_equivalence h' F hF z z' hz.symm
  obtain ⟨G, ⟨η⟩, -⟩ := exists_inverse_of_isEquivalence F hF
  exact ⟨(Bicategory.rightUnitor _).symm ≪≫ Bicategory.whiskerLeftIso _ η.symm ≪≫
    (Bicategory.associator _ F G).symm ≪≫ Bicategory.whiskerRightIso (i ≪≫ i'.symm) G ≪≫
    Bicategory.associator _ F G ≪≫ Bicategory.whiskerLeftIso _ η ≪≫ Bicategory.rightUnitor _⟩

/-- On objects the automorphism of `z` is tensoring with `z`, through every equivalence. -/
theorem obj_map (h : S.IsCentreIdentification θ)
    (F : (brauerPicardClass k C).toBimod (S.obj (𝟙_ P)) ⟶ regular C)
    (hF : F.toFunctor.IsEquivalence) (z : DrinfeldCenter C.carrier)
    (z' : (Skeleton (DrinfeldCenter C.carrier))ˣ)
    (hz : (z' : Skeleton (DrinfeldCenter C.carrier)) = toSkeleton z)
    (x : ((brauerPicardClass k C).toBimod (S.obj (𝟙_ P))).carrier) :
    Nonempty ((show C.carrier from F.toFunctor.obj ((S.map (θ z').hom).toFunctor.obj x)) ≅
      (DrinfeldCenter.forget C.carrier).obj z ⊗ (show C.carrier from F.toFunctor.obj x)) :=
  (forall_equivalence h F hF z z' hz).map fun e => (toFunctorIso e).app x

/-- An identification exists in every presentation. -/
theorem exists_identification (S : BrauerPicardPresentation k C P) :
    ∃ θ, S.IsCentreIdentification θ :=
  S.exists_isCentreIdentification

end General

section Cyclic

/-- The group of order three. -/
abbrev C3 : Type := Multiplicative (ZMod 3)

/-- The trivial cocycle, as that of an abelian cocycle. -/
abbrev ω₀ : groupCohomology.mulCocycles₃ C3 ℚˣ :=
  mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ C3 ℚˣ)

/-- Rational vector spaces graded by the group of order three. -/
abbrev vec3 : FinTensorCat.{0, 0, 1} ℚ :=
  FinTensorCat.vecG ℚ ω₀

/-- The degree one object with the braiding as half-braiding. -/
def gen : DrinfeldCenter vec3.carrier :=
  (Center.ofBraided (VecG ℚ ω₀)).obj (VecG.single ℚ ω₀ (Multiplicative.ofAdd 1))

/-- Its class is a unit, and the class is neither one nor its own inverse. -/
theorem exists_unit_gen : ∃ z' : (Skeleton (DrinfeldCenter vec3.carrier))ˣ,
    (z' : Skeleton (DrinfeldCenter vec3.carrier)) = toSkeleton gen ∧ z' ≠ 1 ∧ z' * z' ≠ 1 := by
  let F := Center.ofBraided (VecG ℚ ω₀)
  let s : C3 → Skeleton (DrinfeldCenter vec3.carrier) := fun g =>
    toSkeleton (F.obj (VecG.single ℚ ω₀ g) : DrinfeldCenter vec3.carrier)
  have hmul : ∀ g h, s g * s h = s (g * h) := fun g h =>
    (Skeleton.toSkeleton_tensorObj _ _).symm.trans (_root_.Quotient.sound
      ⟨(Functor.Monoidal.μIso F _ _ ≪≫
        F.mapIso (VecG.nonempty_single_tensor_single_iso g h).some :)⟩)
  have hone : s 1 = 1 := _root_.Quotient.sound
    ⟨(F.mapIso (VecG.nonempty_unit_iso_single (k := ℚ) (ω := ω₀)).some.symm ≪≫
      (Functor.Monoidal.εIso F).symm :)⟩
  let f : C3 →* Skeleton (DrinfeldCenter vec3.carrier) :=
    { toFun := s, map_one' := hone, map_mul' := fun g h => (hmul g h).symm }
  have hinj : Function.Injective f := fun g h e =>
    VecG.single_iso_iff.1 ⟨((DrinfeldCenter.forget vec3.carrier).mapIso
      (_root_.Quotient.exact e).some :)⟩
  refine ⟨Units.map f (toUnits (Multiplicative.ofAdd 1 : C3)), rfl, fun h => ?_, fun h => ?_⟩
  · exact absurd (hinj ((congrArg Units.val h).trans (map_one f).symm)) (by decide)
  · exact absurd (hinj ((map_mul f _ _).trans ((congrArg Units.val h).trans (map_one f).symm)))
      (by decide)

/-- **An example**: `BrPic` of the graded vector spaces with its identification; the generator
names an automorphism other than the identity, and composing with inversion is no
identification. -/
theorem vec3_example :
    ∃ (P : Type 2) (_ : Category.{2} P) (_ : MonoidalCategory P)
      (S : BrauerPicardPresentation ℚ vec3 P)
      (θ : (Skeleton (DrinfeldCenter vec3.carrier))ˣ ≃* Aut (𝟙_ P)),
      S.IsCentreIdentification θ ∧ (∃ z', θ z' ≠ 1) ∧
        ∀ θ' : (Skeleton (DrinfeldCenter vec3.carrier))ˣ ≃* Aut (𝟙_ P),
          (∀ z', θ' z' = θ z'⁻¹) → ¬ S.IsCentreIdentification θ' := by
  obtain ⟨P, _, _, -, ⟨S⟩⟩ := exists_brauerPicardPresentation vec3
  obtain ⟨θ, hθ⟩ := S.exists_isCentreIdentification
  obtain ⟨z', -, h1, h2⟩ := exists_unit_gen
  refine ⟨P, inferInstance, inferInstance, S, θ, hθ, ⟨z', ?_⟩, fun θ' hθ' h => h2 ?_⟩
  · exact fun h => h1 (θ.injective (h.trans (map_one θ).symm))
  · have e := (hθ' z').symm.trans (DFunLike.congr_fun (unique h hθ) z')
    rw [← eq_inv_iff_mul_eq_one]
    exact (θ.injective e).symm

end Cyclic

section HalfBraiding

/-- The group of order two. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- Complex vector spaces graded by the group of order two. -/
abbrev vec2 : FinTensorCat.{0, 0, 1} ℂ :=
  FinTensorCat.vecG ℂ (1 : mulCocycles₃ C2 ℂˣ)

/-- The half-braidings matter, not only the underlying objects: composing an identification with
an automorphism `α` of the group of invertible objects of the centre can give one that is no such
identification, although `z` and `α z` always have isomorphic underlying objects. -/
theorem vec2_example :
    ∃ (P : Type 2) (_ : Category.{2} P) (_ : MonoidalCategory P)
      (S : BrauerPicardPresentation ℂ vec2 P)
      (θ : (Skeleton (DrinfeldCenter vec2.carrier))ˣ ≃* Aut (𝟙_ P))
      (α : (Skeleton (DrinfeldCenter vec2.carrier))ˣ ≃*
        (Skeleton (DrinfeldCenter vec2.carrier))ˣ),
      S.IsCentreIdentification θ ∧
        (∀ (z w : DrinfeldCenter vec2.carrier) (z' : (Skeleton (DrinfeldCenter vec2.carrier))ˣ),
          (z' : Skeleton (DrinfeldCenter vec2.carrier)) = toSkeleton z →
            (α z' : Skeleton (DrinfeldCenter vec2.carrier)) = toSkeleton w →
              Nonempty ((DrinfeldCenter.forget _).obj z ≅ (DrinfeldCenter.forget _).obj w)) ∧
        ¬ S.IsCentreIdentification (α.trans θ) := by
  obtain ⟨P, _, _, -, ⟨S⟩⟩ := exists_brauerPicardPresentation vec2
  obtain ⟨θ, hθ⟩ := S.exists_isCentreIdentification
  obtain ⟨φ, hφ⟩ := FurtherProofs.exists_pairing_ne_one
  obtain ⟨α, hα, h⟩ :=
    FurtherProofs.exists_mulEquiv_units_skeleton_centre (k := ℂ) (A := C2) (by simp) φ hφ
  refine ⟨P, inferInstance, inferInstance, S, θ, α, hθ, h, fun h' => hα ?_⟩
  exact MulEquiv.ext fun z' => θ.injective (DFunLike.congr_fun (unique h' hθ) z')

end HalfBraiding

end TensorCat.CentreIdentificationSanity

end
