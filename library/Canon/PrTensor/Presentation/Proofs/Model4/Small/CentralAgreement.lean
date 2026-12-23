import Canon.PrTensor.Presentation.Proofs.Model4.Small.DenseAgreement
import Canon.PrTensor.Central
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Multifusion
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing

/-!
# Central functors on compact dense subcategories

Over multifusion categories a central functor carries pairs of compact objects to compact
objects, and a transformation of functors of pairs is monoidal as soon as it is so on compact
dense subcategories.

## Main results

* `BraidedDualizability.BrTensModel.Small.isFinitelyPresentable_centralValue`
* `BraidedDualizability.BrTensModel.Small.natTrans_ext₂`, `tensor_of_generators`
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal

universe u u₁ u₂ u₃

namespace BraidedDualizability.BrTensModel.Small

attribute [local instance] Cardinal.fact_isRegular_aleph0

open PrTensor

section Compact

variable {k : Type u} [Field k]

/-- The objects with a left dual and a right dual include the compact objects of a multifusion
category. -/
theorem nonempty_hasLeftDual (C : TensCat k) (hC : IsPrMultifusion k C.carrier) (x : C.carrier)
    (hx : IsFinitelyPresentable.{u} x) : Nonempty (HasLeftDual x) := by
  obtain ⟨hA, hI⟩ := Closure.exists_isIndMultifusionCategory C hC
  let := hA.abelian
  exact (hI.hasDuals_of_compact x hx).1

/-- The central functor of a multifusion central algebra carries pairs of compact objects of
multifusion categories to compact objects. -/
theorem isFinitelyPresentable_centralValue {A B : BrTensCat k} (C : CentralAlg A B)
    (hC : IsPrMultifusion k C.carrier) (hA : IsPrMultifusion k A.carrier)
    (hB : IsPrMultifusion k B.bop.carrier) (p : A.carrier × B.bop.carrier)
    (h₁ : IsFinitelyPresentable.{u} p.1) (h₂ : IsFinitelyPresentable.{u} p.2) :
    IsFinitelyPresentable.{u} (C.functor.obj p).1 := by
  let F : A.carrier × B.bop.carrier ⥤ C.carrier := C.functor ⋙ Center.forget C.carrier
  obtain ⟨l₁⟩ := nonempty_hasLeftDual A.toTensCat hA p.1 h₁
  let : HasLeftDual p.1 := l₁
  obtain ⟨l₂⟩ := nonempty_hasLeftDual B.bop.toTensCat hB p.2 h₂
  let : HasLeftDual p.2 := l₂
  let x : A.carrier := HasLeftDual.leftDual p.1
  let y : B.bop.carrier := HasLeftDual.leftDual p.2
  let : ExactPairing (C := A.carrier × B.bop.carrier) (x, y) p :=
    Canon.prodExactPairing x p.1 y p.2
  let : HasLeftDual (F.obj p) :=
    { leftDual := F.obj (x, y)
      exact := Canon.mapExactPairing F _ _ }
  have := isMonoidal_compacts C.toTensCat hC
  have : IsFinitelyPresentable.{u} (𝟙_ C.carrier) :=
    ObjectProperty.prop_unit (isCardinalPresentable C.carrier Cardinal.aleph0.{u})
  have := Closure.isFinitelyPresentable_tensor
    (fun X ↦ C.toTensCat.isPrTensor.preservesColimits_tensorLeft X) (F.obj p) (𝟙_ C.carrier)
  exact isCardinalPresentable_of_iso (ρ_ (F.obj p)) _

end Compact

variable {ℬ₁ ℬ₂ : Type u} [SmallCategory ℬ₁] [SmallCategory ℬ₂]
  {M₁ : Type u₁} [Category.{u} M₁] {M₂ : Type u₂} [Category.{u} M₂]
  {L : Type u₃} [Category.{u} L] {j₁ : ℬ₁ ⥤ M₁} {j₂ : ℬ₂ ⥤ M₂}

/-- Transformations of functors of pairs, the first preserving colimits in each variable, agree
if they agree on compact dense subcategories. -/
theorem natTrans_ext₂ (hj₁ : IsCompactDense j₁) (hj₂ : IsCompactDense j₂)
    {F F' : M₁ × M₂ ⥤ L}
    (h₂ : ∀ x, PreservesColimitsOfSize.{u, u} ((Functor.curry.obj F).obj x))
    (h₁ : ∀ y, PreservesColimitsOfSize.{u, u} ((Functor.curry.obj F).flip.obj y))
    {α β : F ⟶ F'} (h : ∀ a b, α.app (j₁.obj a, j₂.obj b) = β.app (j₁.obj a, j₂.obj b))
    (p : M₁ × M₂) : α.app p = β.app p :=
  family_ext₂ hj₁ hj₂ (Functor.curry.obj F) (Functor.curry.obj F') h₂ h₁
    (fun x y ↦ α.app (x, y)) (fun x y ↦ β.app (x, y)) (fun g y ↦ α.naturality (Prod.mkHom g (𝟙 y)))
    (fun x _ _ g ↦ α.naturality (Prod.mkHom (𝟙 x) g))
    (fun g y ↦ β.naturality (Prod.mkHom g (𝟙 y)))
    (fun x _ _ g ↦ β.naturality (Prod.mkHom (𝟙 x) g)) h p.1 p.2

variable [MonoidalCategory M₁] [MonoidalCategory M₂] [MonoidalCategory L]

/-- A transformation of monoidal functors of pairs respects tensor products if it does so on
compact dense subcategories. -/
theorem tensor_of_generators (hj₁ : IsCompactDense j₁) (hj₂ : IsCompactDense j₂)
    (hL : ∀ l : L, PreservesColimitsOfSize.{u, u} (tensorLeft l))
    (hR : ∀ l : L, PreservesColimitsOfSize.{u, u} (tensorRight l))
    {F F' : M₁ × M₂ ⥤ L} [F.LaxMonoidal] [F'.LaxMonoidal]
    (h₂ : ∀ x, PreservesColimitsOfSize.{u, u} ((Functor.curry.obj F).obj x))
    (h₁ : ∀ y, PreservesColimitsOfSize.{u, u} ((Functor.curry.obj F).flip.obj y))
    (τ : F ⟶ F')
    (h : ∀ a b a' b', μ F (j₁.obj a, j₂.obj b) (j₁.obj a', j₂.obj b') ≫ τ.app (_ ⊗ _) =
      (τ.app (j₁.obj a, j₂.obj b) ⊗ₘ τ.app (j₁.obj a', j₂.obj b')) ≫ μ F' _ _)
    (p q : M₁ × M₂) : μ F p q ≫ τ.app (p ⊗ q) = (τ.app p ⊗ₘ τ.app q) ≫ μ F' p q := by
  let α (q : M₁ × M₂) : F ⋙ tensorRight (F.obj q) ⟶ tensorRight q ⋙ F' :=
    { app := fun p ↦ μ F p q ≫ τ.app (p ⊗ q)
      naturality := fun p p' f ↦ by
        change F.map f ▷ F.obj q ≫ μ F p' q ≫ τ.app (p' ⊗ q) =
          (μ F p q ≫ τ.app (p ⊗ q)) ≫ F'.map (f ▷ q)
        rw [μ_natural_left_assoc, τ.naturality, Category.assoc] }
  let β (q : M₁ × M₂) : F ⋙ tensorRight (F.obj q) ⟶ tensorRight q ⋙ F' :=
    { app := fun p ↦ (τ.app p ⊗ₘ τ.app q) ≫ μ F' p q
      naturality := fun p p' f ↦ by
        change F.map f ▷ F.obj q ≫ (τ.app p' ⊗ₘ τ.app q) ≫ μ F' p' q =
          ((τ.app p ⊗ₘ τ.app q) ≫ μ F' p q) ≫ F'.map (f ▷ q)
        rw [Category.assoc, ← μ_natural_left, ← tensorHom_id,
          tensorHom_comp_tensorHom_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          τ.naturality, Category.id_comp, Category.comp_id] }
  have hgen (a' : ℬ₁) (b' : ℬ₂) (p : M₁ × M₂) :
      (α (j₁.obj a', j₂.obj b')).app p = (β (j₁.obj a', j₂.obj b')).app p := by
    refine natTrans_ext₂ hj₁ hj₂ (fun x ↦ ?_) (fun y ↦ ?_) (fun a b ↦ h a b a' b') p
    · have := h₂ x
      have := hR (F.obj (j₁.obj a', j₂.obj b'))
      exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
        ((Functor.curry.obj F).obj x ⋙ tensorRight (F.obj (j₁.obj a', j₂.obj b'))))
    · have := h₁ y
      have := hR (F.obj (j₁.obj a', j₂.obj b'))
      exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
        ((Functor.curry.obj F).flip.obj y ⋙ tensorRight (F.obj (j₁.obj a', j₂.obj b'))))
  let γ : F ⋙ tensorLeft (F.obj p) ⟶ tensorLeft p ⋙ F' :=
    { app := fun q ↦ μ F p q ≫ τ.app (p ⊗ q)
      naturality := fun q q' f ↦ by
        change F.obj p ◁ F.map f ≫ μ F p q' ≫ τ.app (p ⊗ q') =
          (μ F p q ≫ τ.app (p ⊗ q)) ≫ F'.map (p ◁ f)
        rw [μ_natural_right_assoc, τ.naturality, Category.assoc] }
  let δ : F ⋙ tensorLeft (F.obj p) ⟶ tensorLeft p ⋙ F' :=
    { app := fun q ↦ (τ.app p ⊗ₘ τ.app q) ≫ μ F' p q
      naturality := fun q q' f ↦ by
        change F.obj p ◁ F.map f ≫ (τ.app p ⊗ₘ τ.app q') ≫ μ F' p q' =
          ((τ.app p ⊗ₘ τ.app q) ≫ μ F' p q) ≫ F'.map (p ◁ f)
        rw [Category.assoc, ← μ_natural_right, ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          τ.naturality, Category.id_comp, Category.comp_id] }
  refine natTrans_ext₂ hj₁ hj₂ (α := γ) (β := δ) (fun x ↦ ?_) (fun y ↦ ?_)
    (fun a b ↦ hgen a b p) q
  · have := h₂ x
    have := hL (F.obj p)
    exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
      ((Functor.curry.obj F).obj x ⋙ tensorLeft (F.obj p)))
  · have := h₁ y
    have := hL (F.obj p)
    exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
      ((Functor.curry.obj F).flip.obj y ⋙ tensorLeft (F.obj p)))

end BraidedDualizability.BrTensModel.Small
