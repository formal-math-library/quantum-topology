/-
Tests for the idempotent completion of a linear monoidal category.
-/
import Canon.TensorCat.IdempotentCompletion
import Canon.TensorCat.Ribbon
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Canon.Lemmas.TensorCat.PointedLinear
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Order.Field.Rat

/-!
# Tests: the idempotent completion

* The braiding and the induced twist are cut down by the idempotents.
* The completion of a symmetric category is symmetric, and on identity idempotents the braiding
  is that of `C`; in the pointed category of `ℤ/3` over `ℤ/7` it is the scalar `2`.
* The evaluation of `(X, p)` applies `p` first.
* The loop of `(X, p)` is the trace of `p`: for the projection of `ℚ²` to a line it is `1`.  A
  ribbon structure of `C` induces one of the completion.
* The braiding with a proper idempotent cuts down before it exchanges.
* The inclusion of `C` keeps the duality maps.
* The mate of a morphism of the completion is the mate in `C`; an induced automorphism is
  functorial in `θ` and is the one extending `θ`, and it scales the image of a projection.
-/

noncomputable section

namespace TensorCat.IdempotentCompletionTest

open CategoryTheory MonoidalCategory Idempotents

universe w v u

variable {k : Type w} [Field k] (C : LinearMonoidalCat.{w, v, u} k)

/-- The underlying morphism. -/
abbrev und {P Q : idempotentCompletion C} (f : P ⟶ Q) :
    (P : Karoubi C).X ⟶ (Q : Karoubi C).X :=
  Karoubi.Hom.f (f : (P : Karoubi C) ⟶ Q)

variable {C}

/-- The braiding is that of `C` cut down by the idempotents. -/
theorem braiding_und [BraidedCategory C] (P Q : idempotentCompletion C) :
    und C (β_ P Q).hom =
      ((P : Karoubi C).p ⊗ₘ (Q : Karoubi C).p) ≫ (β_ (P : Karoubi C).X (Q : Karoubi C).X).hom :=
  rfl

/-- The dual of `(X, p)` is the dual of `X` with the mate of `p`. -/
theorem rightDual_mk [RightRigidCategory C] (X : C) (p : X ⟶ X) (hp : p ≫ p = p) :
    ((idempotentCompletion.mk X p hp)ᘁ : idempotentCompletion C) =
      idempotentCompletion.mk (Xᘁ : C) (rightAdjointMate p)
        (Karoubi.rightAdjointMate_idem hp) :=
  rfl

/-- The duality maps are those of `C` cut down by the idempotents. -/
theorem coevaluation_mk [RightRigidCategory C] (X : C) (p : X ⟶ X) (hp : p ≫ p = p) :
    und C (η_ (idempotentCompletion.mk X p hp) ((idempotentCompletion.mk X p hp)ᘁ)) =
      η_ X (Xᘁ : C) ≫ (p ⊗ₘ rightAdjointMate p) :=
  rfl

/-- The evaluation of `(X, p)` applies `p` and then evaluates in `C`. -/
theorem evaluation_mk [RightRigidCategory C] (X : C) (p : X ⟶ X) (hp : p ≫ p = p) :
    und C (ε_ (idempotentCompletion.mk X p hp) ((idempotentCompletion.mk X p hp)ᘁ)) =
      (Xᘁ : C) ◁ p ≫ ε_ X (Xᘁ : C) :=
  Karoubi.mate_tensorHom_comp_evaluation' hp

/-- The induced automorphism at `(X, p)` is `θ_X` composed with `p`, on either side. -/
theorem karoubiTwist_mk (θ : 𝟭 C ≅ 𝟭 C) (X : C) (p : X ⟶ X) (hp : p ≫ p = p) :
    und C ((karoubiTwist θ).hom.app (idempotentCompletion.mk X p hp)) = θ.hom.app X ≫ p ∧
      und C ((karoubiTwist θ).inv.app (idempotentCompletion.mk X p hp)) = p ≫ θ.inv.app X :=
  ⟨θ.hom.naturality p, rfl⟩

/-- The completion of a symmetric category is symmetric. -/
theorem braiding_symmetry [SymmetricCategory C] (P Q : idempotentCompletion C) :
    (β_ P Q).hom ≫ (β_ Q P).hom = 𝟙 (P ⊗ Q) :=
  (Karoubi.symmetricCategory (C := C)).symmetry P Q

/-- On objects with the identity as idempotent the braiding is that of `C`. -/
theorem braiding_id [BraidedCategory C] (X Y : C) :
    und C (β_ (idempotentCompletion.mk X (𝟙 X) (Category.id_comp _))
      (idempotentCompletion.mk Y (𝟙 Y) (Category.id_comp _))).hom = (β_ X Y).hom := by
  rw [braiding_und]
  change (𝟙 X ⊗ₘ 𝟙 Y) ≫ (β_ X Y).hom = _
  rw [id_tensorHom_id, Category.id_comp]

/-- The evaluation of `(X, p)` followed after its coevaluation and a braiding is the trace of `p`:
the loop of the completed category. -/
theorem loop_mk [BraidedCategory C] [RightRigidCategory C] (X : C) (p : X ⟶ X)
    (hp : p ≫ p = p) :
    und C (η_ (idempotentCompletion.mk X p hp) ((idempotentCompletion.mk X p hp)ᘁ) ≫
        (β_ (idempotentCompletion.mk X p hp) ((idempotentCompletion.mk X p hp)ᘁ)).hom ≫
        ε_ (idempotentCompletion.mk X p hp) ((idempotentCompletion.mk X p hp)ᘁ)) =
      η_ X (Xᘁ : C) ≫ p ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := by
  change (η_ X (Xᘁ : C) ≫ (p ⊗ₘ pᘁ)) ≫ ((p ⊗ₘ pᘁ) ≫ (β_ X (Xᘁ : C)).hom) ≫
    (pᘁ ⊗ₘ p) ≫ ε_ X (Xᘁ : C) = _
  simp only [Category.assoc, ← BraidedCategory.braiding_naturality_assoc,
    tensorHom_comp_tensorHom_assoc, hp, Karoubi.rightAdjointMate_idem hp]
  rw [← Category.assoc, Karoubi.coevaluation_comp_tensorHom_mate' hp, Category.assoc]

/-- The mate is determined by its relation with the coevaluation. -/
theorem eq_rightAdjointMate {D : Type u} [Category.{v} D] [MonoidalCategory D] {X Y : D}
    [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) (g : (Yᘁ : D) ⟶ (Xᘁ : D))
    (h : η_ X (Xᘁ : D) ≫ f ▷ (Xᘁ : D) = η_ Y (Yᘁ : D) ≫ Y ◁ g) :
    g = fᘁ := by
  symm
  calc fᘁ = 𝟙 _ ⊗≫ (Yᘁ : D) ◁ (η_ X (Xᘁ : D) ≫ f ▷ (Xᘁ : D)) ⊗≫
        ε_ Y (Yᘁ : D) ▷ (Xᘁ : D) ⊗≫ 𝟙 _ := by
          rw [rightAdjointMate]; monoidal
    _ = 𝟙 _ ⊗≫ (Yᘁ : D) ◁ η_ Y (Yᘁ : D) ⊗≫
        (((Yᘁ : D) ⊗ Y) ◁ g ≫ ε_ Y (Yᘁ : D) ▷ (Xᘁ : D)) ⊗≫ 𝟙 _ := by
          rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ ((Yᘁ : D) ◁ η_ Y (Yᘁ : D) ⊗≫ ε_ Y (Yᘁ : D) ▷ (Yᘁ : D)) ⊗≫ g := by
          rw [whisker_exchange]; monoidal
    _ = g := by
          rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- A ribbon structure of `C` induces a ribbon structure of the completion. -/
theorem isRibbon_karoubiTwist [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsRibbon θ) : IsRibbon (karoubiTwist θ) := by
  refine ⟨fun P Q => Karoubi.Hom.ext ?_, fun P => ?_⟩
  · obtain ⟨X, p, hp⟩ := (P : Karoubi C)
    obtain ⟨Y, q, hq⟩ := (Q : Karoubi C)
    change (p ⊗ₘ q) ≫ θ.hom.app (X ⊗ Y) =
      ((p ⊗ₘ q) ≫ (β_ X Y).hom) ≫ ((q ⊗ₘ p) ≫ (β_ Y X).hom) ≫
        ((p ≫ θ.hom.app X) ⊗ₘ (q ≫ θ.hom.app Y))
    have hT : θ.hom.app (X ⊗ Y) =
        (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) := h.1 X Y
    rw [← tensorHom_comp_tensorHom]
    simp only [Category.assoc, ← BraidedCategory.braiding_naturality_assoc,
      tensorHom_comp_tensorHom_assoc, hp, hq]
    rw [hT]
  · refine (eq_rightAdjointMate _ _ (Karoubi.Hom.ext ?_)).symm
    obtain ⟨X, p, hp⟩ := (P : Karoubi C)
    change (η_ X (Xᘁ : C) ≫ (p ⊗ₘ pᘁ)) ≫ ((p ≫ θ.hom.app X) ⊗ₘ pᘁ) =
      (η_ X (Xᘁ : C) ≫ (p ⊗ₘ pᘁ)) ≫ (p ⊗ₘ (pᘁ ≫ θ.hom.app (Xᘁ : C)))
    have hq := (Karoubi.rightAdjointMate_idem hp : rightAdjointMate p ≫ rightAdjointMate p = rightAdjointMate p)
    have n₁ : p ≫ θ.hom.app X = θ.hom.app X ≫ p := θ.hom.naturality p
    have n₂ : pᘁ ≫ θ.hom.app (Xᘁ : C) = θ.hom.app (Xᘁ : C) ≫ pᘁ := θ.hom.naturality (pᘁ)
    have hθ : (θ.hom.app X)ᘁ = θ.hom.app (Xᘁ : C) := h.2 X
    rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      reassoc_of% hp, reassoc_of% hq, hp, hq, n₁, n₂, ← hθ]
    calc η_ X (Xᘁ : C) ≫ ((θ.hom.app X ≫ p) ⊗ₘ pᘁ)
        = (η_ X (Xᘁ : C) ≫ (p ⊗ₘ pᘁ)) ≫ θ.hom.app X ▷ (Xᘁ : C) := by
          rw [← n₁, Category.assoc, tensorHom_comp_whiskerRight]
      _ = η_ X (Xᘁ : C) ≫ θ.hom.app X ▷ (Xᘁ : C) ≫ X ◁ pᘁ := by
          rw [Karoubi.coevaluation_comp_tensorHom_mate hp, Category.assoc, whisker_exchange]; rfl
      _ = η_ X (Xᘁ : C) ≫ X ◁ ((θ.hom.app X)ᘁ ≫ pᘁ) := by
          rw [← coevaluation_comp_rightAdjointMate_assoc, whiskerLeft_comp]; rfl
      _ = η_ X (Xᘁ : C) ≫ (p ⊗ₘ ((θ.hom.app X)ᘁ ≫ pᘁ)) := by
          rw [hθ, ← n₂, whiskerLeft_comp, ← Category.assoc,
            ← Karoubi.coevaluation_comp_tensorHom_mate hp, Category.assoc,
            tensorHom_comp_whiskerLeft]

/-- The object `(X, 1)` of the completion given by an object `X` of `C`. -/
abbrev included (X : C) : idempotentCompletion C :=
  idempotentCompletion.mk X (𝟙 X) (Category.id_comp _)

/-- The duality maps of an included object are those of `C`, and its dual is the included
dual. -/
theorem inclusion_rightDual [RightRigidCategory C] (X : C) :
    ((included X)ᘁ : idempotentCompletion C) = included (Xᘁ : C) ∧
      und C (η_ (included X) ((included X)ᘁ)) = η_ X (Xᘁ : C) ∧
      und C (ε_ (included X) ((included X)ᘁ)) = ε_ X (Xᘁ : C) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (rightDual_mk X (𝟙 X) (Category.id_comp _)).trans ?_
    simp only [rightAdjointMate_id]
  · change η_ X (Xᘁ : C) ≫ (𝟙 X ⊗ₘ rightAdjointMate (𝟙 X)) = _
    simp
  · change (rightAdjointMate (𝟙 X) ⊗ₘ 𝟙 X) ≫ ε_ X (Xᘁ : C) = _
    simp

/-- The mate of a morphism of the completion is its mate in `C`. -/
theorem rightAdjointMate_und [RightRigidCategory C] {P Q : idempotentCompletion C}
    (f : P ⟶ Q) : und C (fᘁ : (Qᘁ : idempotentCompletion C) ⟶ Pᘁ) = (und C f)ᘁ := by
  let P' : Karoubi C := P
  let Q' : Karoubi C := Q
  let g : P'.X ⟶ Q'.X := und C f
  have h₁ : P'.p ≫ g = g := Karoubi.p_comp (f : Karoubi.Hom P' Q')
  have h₂ : g ≫ Q'.p = g := Karoubi.comp_p (f : Karoubi.Hom P' Q')
  have hP : P'.p ≫ P'.p = P'.p := P'.idem
  have hQ : Q'.p ≫ Q'.p = Q'.p := Q'.idem
  have hmate : (Q'.p)ᘁ ≫ gᘁ ≫ (P'.p)ᘁ = gᘁ := by
    rw [← comp_rightAdjointMate, h₁, ← comp_rightAdjointMate, h₂]
  have hQg : (Q'.p)ᘁ ≫ gᘁ = gᘁ := by rw [← comp_rightAdjointMate, h₂]
  let F : (Qᘁ : idempotentCompletion C) ⟶ Pᘁ :=
    (⟨gᘁ, hmate⟩ : Karoubi.Hom (Karoubi.rightDualObj Q') (Karoubi.rightDualObj P'))
  suffices h : F = rightAdjointMate f from (congrArg (und C) h).symm
  refine eq_rightAdjointMate f F (Karoubi.Hom.ext ?_)
  change (η_ P'.X (P'.Xᘁ : C) ≫ (P'.p ⊗ₘ (P'.p)ᘁ)) ≫ (g ⊗ₘ (P'.p)ᘁ) =
    (η_ Q'.X (Q'.Xᘁ : C) ≫ (Q'.p ⊗ₘ (Q'.p)ᘁ)) ≫ (Q'.p ⊗ₘ gᘁ)
  rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₁,
    hQ, Karoubi.rightAdjointMate_idem hP, hQg, tensorHom_def, tensorHom_def,
    ← coevaluation_comp_rightAdjointMate_assoc g, ← coevaluation_comp_rightAdjointMate_assoc Q'.p,
    ← whiskerLeft_comp, ← whiskerLeft_comp, ← comp_rightAdjointMate, h₁, hQg]

/-- The induced automorphism depends functorially on `θ`. -/
theorem karoubiTwist_refl_trans (θ θ' : 𝟭 C ≅ 𝟭 C) :
    karoubiTwist (Iso.refl (𝟭 C)) = Iso.refl (𝟭 (idempotentCompletion C)) ∧
      karoubiTwist (θ ≪≫ θ') = karoubiTwist θ ≪≫ karoubiTwist θ' := by
  refine ⟨Iso.ext (NatTrans.ext (funext fun P => Karoubi.Hom.ext ?_)),
    Iso.ext (NatTrans.ext (funext fun P => Karoubi.Hom.ext ?_))⟩
  · obtain ⟨X, p, hp⟩ := (P : Karoubi C)
    change p ≫ 𝟙 X = p
    simp
  · obtain ⟨X, p, hp⟩ := (P : Karoubi C)
    change p ≫ θ.hom.app X ≫ θ'.hom.app X = (p ≫ θ.hom.app X) ≫ p ≫ θ'.hom.app X
    have h : p ≫ θ.hom.app X = θ.hom.app X ≫ p := θ.hom.naturality p
    rw [Category.assoc, ← reassoc_of% h, reassoc_of% hp]

/-- The induced automorphism is the one that extends `θ` from the included objects. -/
theorem karoubiTwist_unique (θ : 𝟭 C ≅ 𝟭 C)
    (φ : 𝟭 (idempotentCompletion C) ≅ 𝟭 (idempotentCompletion C))
    (h : ∀ X : C, und C (φ.hom.app (included X)) = θ.hom.app X) : φ = karoubiTwist θ := by
  refine Iso.ext (NatTrans.ext (funext fun P => Karoubi.Hom.ext ?_))
  obtain ⟨X, p, hp⟩ := (P : Karoubi C)
  let r : included X ⟶ ((⟨X, p, hp⟩ : Karoubi C) : idempotentCompletion C) :=
    (⟨p, show 𝟙 X ≫ p ≫ p = p by rw [Category.id_comp, hp]⟩ : Karoubi.Hom _ _)
  let Q : idempotentCompletion C := (⟨X, p, hp⟩ : Karoubi C)
  have n : p ≫ und C (φ.hom.app Q) = und C (φ.hom.app (included X)) ≫ p :=
    congrArg (und C) (φ.hom.naturality r)
  have c : p ≫ und C (φ.hom.app Q) = und C (φ.hom.app Q) :=
    Karoubi.p_comp (φ.hom.app ((⟨X, p, hp⟩ : Karoubi C) : idempotentCompletion C) :
      Karoubi.Hom _ _)
  rw [c, h] at n
  exact n.trans (θ.hom.naturality p).symm

attribute [local instance] Pointed.fact_prime_seven

instance : MonoidalPreadditive (Pointed Pointed.bicharThree) where
  whiskerLeft_zero := Pointed.hom_ext (by simp)
  zero_whiskerRight := Pointed.hom_ext (by simp)
  whiskerLeft_add _ _ := Pointed.hom_ext (by simp)
  add_whiskerRight _ _ := Pointed.hom_ext (by simp)

instance : MonoidalLinear (ZMod 7) (Pointed Pointed.bicharThree) where
  whiskerLeft_smul _ _ _ _ _ := Pointed.hom_ext (by simp)
  smul_whiskerRight _ _ _ _ _ := Pointed.hom_ext (by simp)

/-- The pointed category of `ℤ/3` with braiding `2 ^ (x y)` over `ℤ/7`. -/
abbrev pointedThree : LinearMonoidalCat.{0, 0, 0} (ZMod 7) where
  carrier := Pointed Pointed.bicharThree

/-- In the completion of that category the braiding of the generator with itself is the scalar
`2`, and is not its own inverse. -/
theorem pointed_braiding :
    let P : idempotentCompletion pointedThree :=
      idempotentCompletion.mk (⟨1⟩ : Pointed Pointed.bicharThree) (𝟙 _) (Category.id_comp _)
    Pointed.scalar (und pointedThree (β_ P P).hom) = 2 ∧
      (β_ P P).hom ≫ (β_ P P).hom ≠ 𝟙 _ := by
  intro P
  refine ⟨by decide, fun e => ?_⟩
  have e' := congrArg (fun f => Pointed.scalar (und pointedThree f)) e
  revert e'
  decide

/-- Finite-dimensional vector spaces over `ℚ`. -/
abbrev fgVect : LinearMonoidalCat.{0, 0, 1} ℚ where
  carrier := FGModuleCat.{0} ℚ

/-- The projection of `ℚ²` to its first line. -/
def projection : (FGModuleCat.of ℚ (ℚ × ℚ) : fgVect) ⟶ FGModuleCat.of ℚ (ℚ × ℚ) :=
  FGModuleCat.ofHom ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ))

/-- The loop of the image of the projection of `ℚ²` to a line is `1`, its rank. -/
theorem fgVect_loop_projection :
    let P : idempotentCompletion fgVect :=
      idempotentCompletion.mk (FGModuleCat.of ℚ (ℚ × ℚ)) projection rfl
    (und fgVect (η_ P (Pᘁ) ≫ (β_ P (Pᘁ)).hom ≫ ε_ P (Pᘁ))) (1 : ℚ) = (1 : ℚ) := by
  intro P
  have e := loop_mk (C := fgVect) (FGModuleCat.of ℚ (ℚ × ℚ)) projection rfl
  refine (congrArg (fun f : (𝟙_ (FGModuleCat.{0} ℚ)) ⟶ 𝟙_ (FGModuleCat.{0} ℚ) => f (1 : ℚ)) e).trans ?_
  change contractLeft ℚ (ℚ × ℚ)
    (TensorProduct.comm ℚ (ℚ × ℚ) (Module.Dual ℚ (ℚ × ℚ))
      (((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)).rTensor (Module.Dual ℚ (ℚ × ℚ))
        (coevaluation ℚ (ℚ × ℚ) 1))) = 1
  rw [coevaluation_apply_one]
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.comm_tmul, contractLeft_apply]
  have h := LinearMap.trace_eq_matrix_trace ℚ (Module.Basis.ofVectorSpace ℚ (ℚ × ℚ))
    ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ))
  rw [LinearMap.trace_comp_comm' (LinearMap.fst ℚ ℚ ℚ) (LinearMap.inl ℚ ℚ ℚ),
    LinearMap.fst_comp_inl, LinearMap.trace_id, Module.finrank_self, Nat.cast_one] at h
  simpa [Matrix.trace, LinearMap.toMatrix_apply, Module.Basis.coord_apply] using h.symm

/-- The evaluation of that image pairs a functional `f` with a vector `v` to `f` of the first
coordinate of `v`: to `1` on `(fst, (1, 0))` and to `0` on `(snd, (0, 1))`. -/
theorem fgVect_evaluation_projection :
    let P : idempotentCompletion fgVect :=
      idempotentCompletion.mk (FGModuleCat.of ℚ (ℚ × ℚ)) projection rfl
    (und fgVect (ε_ P (Pᘁ))) (LinearMap.fst ℚ ℚ ℚ ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)) = (1 : ℚ) ∧
      (und fgVect (ε_ P (Pᘁ))) (LinearMap.snd ℚ ℚ ℚ ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)) = (0 : ℚ) := by
  intro P
  have e := evaluation_mk (C := fgVect) (FGModuleCat.of ℚ (ℚ × ℚ)) projection rfl
  have h : ∀ (f : Module.Dual ℚ (ℚ × ℚ)) (v : ℚ × ℚ),
      (und fgVect (ε_ P (Pᘁ))) (f ⊗ₜ[ℚ] v) = f (v.1, 0) := fun f v =>
    congrArg (fun g => g (f ⊗ₜ[ℚ] v)) e
  exact ⟨h _ _, h _ _⟩

/-- The braiding of that image with the line first cuts down by the projection and then exchanges
the factors: it sends `(1, 1) ⊗ 1` to `1 ⊗ (1, 0)`. -/
theorem fgVect_braiding_projection :
    let P : idempotentCompletion fgVect :=
      idempotentCompletion.mk (FGModuleCat.of ℚ (ℚ × ℚ)) projection rfl
    (und fgVect (β_ P (𝟙_ (idempotentCompletion fgVect))).hom) (((1, 1) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ)) =
      ((1 : ℚ) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ)) :=
  rfl

/-- Multiplication by `2` on every finite-dimensional space over `ℚ`. -/
def double : 𝟭 fgVect ≅ 𝟭 fgVect :=
  NatIso.ofComponents
    (fun X => { hom := (2 : ℚ) • 𝟙 X, inv := (1 / 2 : ℚ) • 𝟙 X,
                hom_inv_id := by simp [smul_smul], inv_hom_id := by simp [smul_smul] })
    (fun f => by simp)

/-- The doubling induced on the image of the projection sends `(1, 1)` to `(2, 0)`, and its
inverse sends it to `(1/2, 0)`. -/
theorem fgVect_twist_projection :
    let P : idempotentCompletion fgVect :=
      idempotentCompletion.mk (FGModuleCat.of ℚ (ℚ × ℚ)) projection rfl
    (und fgVect ((karoubiTwist double).hom.app P)) ((1, 1) : ℚ × ℚ) = ((2, 0) : ℚ × ℚ) ∧
      (und fgVect ((karoubiTwist double).inv.app P)) ((1, 1) : ℚ × ℚ) =
        ((1 / 2, 0) : ℚ × ℚ) := by
  intro P
  change (2 : ℚ) • ((1, 0) : ℚ × ℚ) = (2, 0) ∧ (1 / 2 : ℚ) • ((1, 0) : ℚ × ℚ) = (1 / 2, 0)
  simp

end TensorCat.IdempotentCompletionTest

end
