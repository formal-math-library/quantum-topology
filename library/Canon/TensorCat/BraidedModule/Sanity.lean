/-
Tests for braided module categories.
-/
import Canon.Lemmas.TensorCat.BraidedPairing
import Canon.TensorCat.BraidedModule
import Canon.Lemmas.Pivotal.FullTwist
import Canon.Lemmas.TensorCat.BraidLineAction
import Canon.CategoryTheory.Monoidal.Braided.ModuleCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

namespace TensorCat.BraidedModuleSanity

open CategoryTheory MonoidalCategory MonoidalRightAction

universe v₁ v₂ u₁ u₂

section General

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction A M]

/-- The automorphism of `(m ⊙ᵣ x) ⊙ᵣ 𝟙` is the identity. -/
theorem aut_action_unit (B : BraidedModuleCategory A M) (m : M) (x : A) :
    (B.aut (m ⊙ᵣ x) (𝟙_ A)).hom = 𝟙 _ :=
  B.aut_action_tensorUnit m x

/-- The automorphism of `m ⊙ᵣ 𝟙` is the identity. -/
theorem aut_unit (B : BraidedModuleCategory A M) (m : M) : B.aut m (𝟙_ A) = Iso.refl _ :=
  B.aut_tensorUnit m

/-- The automorphism of `m ⊙ᵣ (x ⊗ y)` in terms of those of `m ⊙ᵣ x` and `m ⊙ᵣ y`:
`E_{m, x ⊗ y} = E_{m,x} ∘ σ_{x,y}⁻¹ ∘ E_{m,y} ∘ σ_{x,y}`. -/
theorem aut_tensor_eq (B : BraidedModuleCategory A M) (m : M) (x y : A) :
    (B.aut m (x ⊗ y)).hom =
      m ⊴ᵣ (β_ x y).hom ≫ (αᵣ m y x).hom ≫ (B.aut m y).hom ⊵ᵣ x ≫ (αᵣ m y x).inv ≫
        m ⊴ᵣ (β_ x y).inv ≫ (αᵣ m x y).hom ≫ (B.aut m x).hom ⊵ᵣ y ≫ (αᵣ m x y).inv :=
  B.aut_tensor_eq_conj m x y

/-- The automorphisms of a braided module category structure form a natural automorphism of
the action bifunctor. -/
theorem exists_natIso_curriedAction (B : BraidedModuleCategory A M) :
    ∃ e : curriedAction A M ≅ curriedAction A M,
      ∀ (m : M) (x : A), (e.hom.app x).app m = (B.aut m x).hom :=
  ⟨NatIso.ofComponents
      (fun x => NatIso.ofComponents (fun m => B.aut m x) fun f => by
        have h := B.aut_naturality f (𝟙 x)
        rw [actionHom_id] at h
        exact h)
      (fun g => by
        ext m
        have h := B.aut_naturality (𝟙 m) g
        rw [id_actionHom] at h
        exact h),
    fun _ _ => rfl⟩

/-- When the double braidings of `A` act trivially on `M`, the identities are a braided module
category structure on `M`. -/
def identity (h : ∀ (m : M) (x y : A), m ⊴ᵣ ((β_ x y).hom ≫ (β_ y x).hom) = 𝟙 (m ⊙ᵣ (x ⊗ y))) :
    BraidedModuleCategory A M where
  aut m x := Iso.refl _
  aut_naturality f g := by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  aut_action m x y := by
    have h' : m ⊴ᵣ (β_ y x).inv ≫ m ⊴ᵣ (β_ x y).inv = 𝟙 _ :=
      calc m ⊴ᵣ (β_ y x).inv ≫ m ⊴ᵣ (β_ x y).inv
          = m ⊴ᵣ ((β_ x y).hom ≫ (β_ y x).hom) ≫ m ⊴ᵣ (β_ y x).inv ≫ m ⊴ᵣ (β_ x y).inv := by
            rw [h, Category.id_comp]
        _ = 𝟙 _ := by
            simp only [← actionHomRight_comp, Category.assoc, Iso.hom_inv_id_assoc,
              Iso.hom_inv_id, actionHomRight_id]
    simp only [Iso.refl_hom, id_actionHomLeft, Category.id_comp, Iso.hom_inv_id_assoc,
      reassoc_of% h', Iso.inv_hom_id]
  aut_tensor m x y := by
    simp only [Iso.refl_hom, id_actionHomLeft, Category.id_comp, Iso.hom_inv_id]
    rw [Category.comp_id, ← actionHomRight_comp, h]

/-- If the identities are a braided module category structure on `M`, the double braidings of
`A` act trivially on `M`. -/
theorem actionHomRight_braiding_braiding_of_aut_eq_refl (B : BraidedModuleCategory A M)
    (h : ∀ (m : M) (x : A), B.aut m x = Iso.refl _) (m : M) (x y : A) :
    m ⊴ᵣ ((β_ x y).hom ≫ (β_ y x).hom) = 𝟙 (m ⊙ᵣ (x ⊗ y)) := by
  have h1 := B.aut_tensor m x y
  simp only [h, Iso.refl_hom, id_actionHomLeft, Category.id_comp, Iso.hom_inv_id] at h1
  rw [Category.comp_id] at h1
  rw [actionHomRight_comp, ← h1]

end General

section Regular

variable (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]

/-- The regular braided module category: `A` acts on itself on the right by the tensor product,
and `E_{m,x}` is the inverse of the double braiding `σ_{x,m} ∘ σ_{m,x}` of `m ⊗ x`. -/
def regular : BraidedModuleCategory A A where
  aut m x := (β_ m x ≪≫ β_ x m).symm
  aut_naturality f g := by
    simp
  aut_action m x y := by
    simp
  aut_tensor m x y := by
    have key : Pivotal.monodromy m (x ⊗ y) ≫ m ◁ Pivotal.monodromy x y ≫ (α_ m x y).inv =
        (α_ m x y).inv ≫ Pivotal.monodromy (m ⊗ x) y ≫ Pivotal.monodromy m x ▷ y := by
      rw [← Pivotal.monodromy_tensor_assoc, Iso.inv_hom_id_assoc]
    have comm : Pivotal.monodromy m x ▷ y ≫ (β_ (m ⊗ x) y ≪≫ β_ y (m ⊗ x)).inv =
        (β_ (m ⊗ x) y ≪≫ β_ y (m ⊗ x)).inv ≫ Pivotal.monodromy m x ▷ y := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (Pivotal.monodromy_naturality_left (Pivotal.monodromy m x) y).symm
    refine Iso.inv_ext ?_
    calc (β_ m (x ⊗ y) ≪≫ β_ (x ⊗ y) m).hom ≫ m ⊴ᵣ (β_ x y).hom ≫ m ⊴ᵣ (β_ y x).hom ≫
            (αᵣ m x y).hom ≫ ((β_ (m ⊙ᵣ x) y ≪≫ β_ y (m ⊙ᵣ x)).symm).hom ≫
              ((β_ m x ≪≫ β_ x m).symm).hom ⊵ᵣ y ≫ (αᵣ m x y).inv
        = (Pivotal.monodromy m (x ⊗ y) ≫ m ◁ Pivotal.monodromy x y ≫ (α_ m x y).inv) ≫
            (β_ (m ⊗ x) y ≪≫ β_ y (m ⊗ x)).inv ≫ (β_ m x ≪≫ β_ x m).inv ▷ y ≫
              (α_ m x y).hom := by
          simp [Pivotal.monodromy]
      _ = 𝟙 _ := by
          rw [key]
          simp only [Category.assoc]
          rw [reassoc_of% comm]
          simp [Pivotal.monodromy]

/-- The automorphisms of the regular braided module category. -/
theorem regular_aut_hom (m x : A) :
    ((regular A).aut m x).hom = (β_ x m).inv ≫ (β_ m x).inv :=
  rfl

/-- Composed with the double braiding, the automorphisms of the regular braided module category
are the identity. -/
theorem monodromy_comp_regular_aut_hom (m x : A) :
    Pivotal.monodromy m x ≫ ((regular A).aut m x).hom = 𝟙 (m ⊗ x) :=
  (β_ m x ≪≫ β_ x m).hom_inv_id

end Regular

section Symmetric

variable (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A] [SymmetricCategory A]

/-- Over a symmetric monoidal category the regular braided module category has identity
automorphisms. -/
theorem regular_aut_of_symmetric (m x : A) : (regular A).aut m x = Iso.refl (m ⊗ x) := by
  ext
  rw [regular_aut_hom, Iso.refl_hom, Iso.inv_comp_eq, Category.comp_id]
  exact Iso.inv_ext (SymmetricCategory.symmetry m x)

/-- Vector spaces over `ℚ` acting on themselves: the regular braided module category has
identity automorphisms. -/
theorem regular_moduleCat_aut (m x : ModuleCat.{0} ℚ) :
    (regular (ModuleCat.{0} ℚ)).aut m x = Iso.refl (m ⊗ x) :=
  regular_aut_of_symmetric _ m x

/-- Over a symmetric monoidal category the identities are a braided module category structure
on every right module category. -/
theorem exists_aut_eq_refl_of_symmetric (M : Type u₂) [Category.{v₂} M]
    [MonoidalRightAction A M] :
    ∃ B : BraidedModuleCategory A M, ∀ (m : M) (x : A), B.aut m x = Iso.refl (m ⊙ᵣ x) :=
  ⟨identity fun m x y => by rw [SymmetricCategory.symmetry, actionHomRight_id], fun _ _ => rfl⟩

end Symmetric

section BraidLine

open CategoryTheory.EnrichedSanity CategoryTheory.EnrichedSanity.BraidLine

/-- In the regular braided module category of the braided line, the automorphism of `m ⊗ x` is
labelled `-2 m x`. -/
theorem braidLine_lab_regular (m x : BraidLine) :
    lab ((regular BraidLine).aut m x).hom = -(2 * m.val * x.val) := by
  rw [regular_aut_hom, lab_comp_of_eq _ _ rfl]
  show -(x.val * m.val) + -(m.val * x.val) = _
  ring

/-- The braided line acting on itself has a braided module category structure whose
automorphism of `m ⊗ x` is labelled `-2 m x`. -/
theorem exists_braidLine_lab_aut :
    ∃ B : BraidedModuleCategory BraidLine BraidLine,
      ∀ m x : BraidLine, lab (B.aut m x).hom = -(2 * m.val * x.val) :=
  ⟨regular BraidLine, braidLine_lab_regular⟩

/-- Labels of a braided module category structure on the braided line acting on itself are
additive in the acting object. -/
theorem braidLine_lab_aut_tensor (B : BraidedModuleCategory BraidLine BraidLine)
    (m x y : BraidLine) :
    lab (B.aut m (x ⊗ y)).hom = lab (B.aut m x).hom + lab (B.aut m y).hom := by
  rw [aut_tensor_eq]
  simp only [lab_comp, lab_actionHomRight, lab_actionHomLeft, lab_actionAssocIso_hom,
    lab_actionAssocIso_inv, lab_braiding_hom, lab_braiding_inv, val_actionObj, tensorObj_val,
    if_true]
  simp only [add_assoc, add_comm, add_left_comm, if_true]
  ring

/-- Labels of a braided module category structure on the braided line acting on itself, on an
object acted on. -/
theorem braidLine_lab_aut_action (B : BraidedModuleCategory BraidLine BraidLine)
    (m x y : BraidLine) :
    lab (B.aut (m ⊙ᵣ x) y).hom = lab (B.aut m y).hom - 2 * x.val * y.val := by
  rw [B.aut_action]
  simp only [lab_comp, lab_actionHomRight, lab_actionHomLeft, lab_actionAssocIso_hom,
    lab_actionAssocIso_inv, lab_braiding_inv, val_actionObj, tensorObj_val, if_true]
  simp only [add_assoc, add_comm, add_left_comm, if_true]
  ring

/-- The braided module category structures on the braided line acting on itself: the
automorphism of `m ⊗ x` is labelled `(c - 2 m) x`, where `c` is the label of the automorphism of
`0 ⊗ 1`. -/
theorem braidLine_lab_aut (B : BraidedModuleCategory BraidLine BraidLine) (m x : BraidLine) :
    lab (B.aut m x).hom = (lab (B.aut ⟨0⟩ ⟨1⟩).hom - 2 * m.val) * x.val := by
  let f : ℤ →+ ℤ := AddMonoidHom.mk' (fun b => lab (B.aut m ⟨b⟩).hom)
    fun b c => braidLine_lab_aut_tensor B m ⟨b⟩ ⟨c⟩
  have h1 : lab (B.aut m x).hom = x.val * lab (B.aut m ⟨1⟩).hom := by
    have hx : f x.val = x.val * f 1 := by simpa using map_zsmul f x.val 1
    exact hx
  have h2 : lab (B.aut m ⟨1⟩).hom = lab (B.aut ⟨0⟩ ⟨1⟩).hom - 2 * m.val := by
    have := braidLine_lab_aut_action B ⟨0⟩ m ⟨1⟩
    have hm : (⟨0⟩ : BraidLine) ⊙ᵣ m = m := BraidLine.ext (zero_add _)
    rw [hm] at this
    rw [this]
    ring
  rw [h1, h2]
  ring

/-- The identities are not a braided module category structure on the braided line acting on
itself. -/
theorem braidLine_not_aut_eq_refl :
    ¬ ∃ B : BraidedModuleCategory BraidLine BraidLine,
      ∀ m x : BraidLine, B.aut m x = Iso.refl (m ⊙ᵣ x) := by
  rintro ⟨B, hB⟩
  have h := braidLine_lab_aut B ⟨1⟩ ⟨1⟩
  rw [hB ⟨1⟩ ⟨1⟩, hB ⟨0⟩ ⟨1⟩] at h
  exact absurd h (by decide)

/-- For every integer `c`, the automorphisms of `m ⊗ x` labelled `(c - 2 m) x` are a braided
module category structure on the braided line acting on itself. -/
def braidLineOfLabel (c : ℤ) : BraidedModuleCategory BraidLine BraidLine where
  aut m x := autOfLabel (m ⊙ᵣ x) ((c - 2 * m.val) * x.val)
  aut_naturality {m m' x x'} f g := by
    refine hom_ext ?_
    simp only [lab_comp, lab_actionHom, lab_autOfLabel_hom, val_actionObj]
    have hf := lab_le f
    have hg := lab_le g
    split_ifs with h1
    · have hx : x.val = x'.val := by omega
      have hm : m.val = m'.val := by omega
      rw [hx, hm]
      ring
    · rfl
  aut_action m x y := by
    refine hom_ext ?_
    simp only [lab_comp, lab_actionHomRight, lab_actionHomLeft, lab_actionAssocIso_hom,
      lab_actionAssocIso_inv, lab_braiding_inv, lab_autOfLabel_hom, val_actionObj,
      tensorObj_val, if_true]
    simp only [add_assoc, add_comm, add_left_comm, if_true]
    ring
  aut_tensor m x y := by
    refine hom_ext ?_
    simp only [lab_comp, lab_actionHomRight, lab_actionHomLeft, lab_actionAssocIso_hom,
      lab_actionAssocIso_inv, lab_braiding_hom, lab_autOfLabel_hom, val_actionObj,
      tensorObj_val, if_true]
    simp only [add_assoc, add_comm, add_left_comm, if_true]
    ring

/-- Every integer `c` is the label of the automorphism of `0 ⊗ 1` in a braided module category
structure on the braided line acting on itself; by `braidLine_lab_aut` it determines the
structure. -/
theorem braidLineOfLabel_lab_aut (c : ℤ) (m x : BraidLine) :
    lab ((braidLineOfLabel c).aut m x).hom = (c - 2 * m.val) * x.val :=
  rfl

/-- No braided module category structure on the braided line acting on itself has its
automorphisms of `m ⊗ x` labelled `x (x - 1)`. -/
theorem braidLine_not_exists_lab_aut_mul_pred :
    ¬ ∃ B : BraidedModuleCategory BraidLine BraidLine,
      ∀ m x : BraidLine, lab (B.aut m x).hom = x.val * (x.val - 1) := by
  rintro ⟨B, hB⟩
  have h := braidLine_lab_aut B ⟨0⟩ ⟨2⟩
  rw [hB, hB] at h
  exact absurd h (by decide)

end BraidLine

section Presentable

universe w v u

variable {k : Type w} [CommRing k] (A : Pr.{w, v, u} k) [MonoidalCategory A]
  [Pr.IsTensorCategory k A] [BraidedCategory A] (M : Pr.{w, v, u} k) [MonoidalRightAction A M]
  [Pr.IsRightModuleCategory k A M]

/-- For a tensor category `A` and a right `A`-module category `M` in the presentable setting,
the braided module category structures on `M` are the families of automorphisms `E m x` of
`m ⊙ᵣ x` that are natural in `m`, natural in `x`, and satisfy the two equations of the source,
with the same automorphisms. -/
def equivSeparatelyNatural :
    {E : ∀ (m : M) (x : A), m ⊙ᵣ x ≅ m ⊙ᵣ x //
      (∀ {m m' : M} (f : m ⟶ m') (x : A), f ⊵ᵣ x ≫ (E m' x).hom = (E m x).hom ≫ f ⊵ᵣ x) ∧
      (∀ (m : M) {x x' : A} (g : x ⟶ x'), m ⊴ᵣ g ≫ (E m x').hom = (E m x).hom ≫ m ⊴ᵣ g) ∧
      (∀ (m : M) (x y : A), (E (m ⊙ᵣ x) y).hom = (αᵣ m x y).inv ≫ m ⊴ᵣ (β_ y x).inv ≫
        (αᵣ m y x).hom ≫ (E m y).hom ⊵ᵣ x ≫ (αᵣ m y x).inv ≫ m ⊴ᵣ (β_ x y).inv ≫
          (αᵣ m x y).hom) ∧
      ∀ (m : M) (x y : A), (E m (x ⊗ y)).hom = m ⊴ᵣ ((β_ x y).hom ≫ (β_ y x).hom) ≫
        (αᵣ m x y).hom ≫ (E (m ⊙ᵣ x) y).hom ≫ (E m x).hom ⊵ᵣ y ≫ (αᵣ m x y).inv} ≃
      BraidedModuleCategory A M where
  toFun B :=
    { aut := B.1
      aut_naturality := fun f g => by
        rw [actionHom_def, Category.assoc, B.2.2.1, ← Category.assoc, B.2.1, Category.assoc]
      aut_action := B.2.2.2.1
      aut_tensor := fun m x y => by rw [B.2.2.2.2, actionHomRight_comp, Category.assoc] }
  invFun B :=
    ⟨B.aut, fun f x => by
        have h := B.aut_naturality f (𝟙 x)
        rwa [actionHom_id] at h,
      fun m _ _ g => by
        have h := B.aut_naturality (𝟙 m) g
        rwa [id_actionHom] at h,
      B.aut_action,
      fun m x y => by rw [B.aut_tensor, actionHomRight_comp, Category.assoc]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem equivSeparatelyNatural_aut
    (B : {E : ∀ (m : M) (x : A), m ⊙ᵣ x ≅ m ⊙ᵣ x //
      (∀ {m m' : M} (f : m ⟶ m') (x : A), f ⊵ᵣ x ≫ (E m' x).hom = (E m x).hom ≫ f ⊵ᵣ x) ∧
      (∀ (m : M) {x x' : A} (g : x ⟶ x'), m ⊴ᵣ g ≫ (E m x').hom = (E m x).hom ≫ m ⊴ᵣ g) ∧
      (∀ (m : M) (x y : A), (E (m ⊙ᵣ x) y).hom = (αᵣ m x y).inv ≫ m ⊴ᵣ (β_ y x).inv ≫
        (αᵣ m y x).hom ≫ (E m y).hom ⊵ᵣ x ≫ (αᵣ m y x).inv ≫ m ⊴ᵣ (β_ x y).inv ≫
          (αᵣ m x y).hom) ∧
      ∀ (m : M) (x y : A), (E m (x ⊗ y)).hom = m ⊴ᵣ ((β_ x y).hom ≫ (β_ y x).hom) ≫
        (αᵣ m x y).hom ≫ (E (m ⊙ᵣ x) y).hom ≫ (E m x).hom ⊵ᵣ y ≫ (αᵣ m x y).inv})
    (m : M) (x : A) :
    (equivSeparatelyNatural A M B).aut m x = B.1 m x :=
  rfl

end Presentable

end TensorCat.BraidedModuleSanity
