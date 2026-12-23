import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Davydov-Yetter cohomology of a tensor functor

For a monoidal functor `F : C ⥤ D` into a `k`-linear monoidal category, the Davydov-Yetter
complex has in degree `n` the natural endomorphisms of the functor
`(X₁, …, Xₙ) ↦ F X₁ ⊗ ⋯ ⊗ F Xₙ` and the differential
`d f = id ⊗ f - f₁₂ + f₂₃ - ⋯ + (-1)ⁿ⁺¹ f ⊗ id`, in which the `i`-th middle term evaluates `f`
on the tuple with `Xᵢ` and `Xᵢ₊₁` tensored together.  Its cohomology is the Davydov-Yetter
cohomology of `C` with respect to `F`; for the identity functor it is the Davydov-Yetter
cohomology of `C`.

## Main definitions

* `TensorCat.DavydovYetterCohomology k F n`: the cohomology in degree `n`.
* `TensorCat.DavydovYetterCohomology.differential k F n`: the differential.
* `TensorCat.DavydovYetterCohomology.cochains k F n`: the natural families, the cochains.
-/

universe w v u v' u'

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace DavydovYetterCohomology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

section

variable (F : C ⥤ D)

/-- The product `F X₁ ⊗ (F X₂ ⊗ ⋯ (F Xₙ ⊗ 𝟙))` of the images of a tuple of objects, bracketed
to the right and ending in the unit object: the value at `X` of the functor `Tₙ ∘ F ^ n`. -/
def tensorObj : (n : ℕ) → (Fin n → C) → D
  | 0, _ => 𝟙_ D
  | n + 1, X => F.obj (X 0) ⊗ tensorObj n fun i => X i.succ

/-- The action of the functor `Tₙ ∘ F ^ n` on a tuple of morphisms: the product of their
images. -/
def tensorMap : (n : ℕ) → {X Y : Fin n → C} → (∀ i, X i ⟶ Y i) →
    (tensorObj F n X ⟶ tensorObj F n Y)
  | 0, _, _, _ => 𝟙 _
  | n + 1, _, _, φ => F.map (φ 0) ⊗ₘ tensorMap n fun i => φ i.succ

/-- A family of endomorphisms of the products `F X₁ ⊗ ⋯ ⊗ F Xₙ`, one for each tuple of
objects. -/
abbrev Family (n : ℕ) : Type _ := ∀ X : Fin n → C, tensorObj F n X ⟶ tensorObj F n X

/-- The tuple `(A, X₁, …, Xₙ)`. -/
def consTuple {n : ℕ} (A : C) (X : Fin n → C) : Fin (n + 1) → C
  | ⟨0, _⟩ => A
  | ⟨i + 1, h⟩ => X ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- The tuple `(X₁ ⊗ X₂, X₃, …, Xₙ₊₂)`, in which the first two objects are tensored together. -/
def headMergeTuple {n : ℕ} (X : Fin (n + 1 + 1) → C) : Fin (n + 1) → C :=
  consTuple (X 0 ⊗ X (Fin.succ 0)) fun j => X j.succ.succ

/-- The tuple `(X₁, …, Xᵢ ⊗ Xᵢ₊₁, …, Xₙ₊₂)`, in which the two neighbours at the places `i` and
`i + 1`, counted from `0`, are tensored together. -/
def mergeTuple : (n : ℕ) → Fin (n + 1) → (Fin (n + 1 + 1) → C) → Fin (n + 1) → C
  | 0, ⟨0, _⟩, X => headMergeTuple X
  | 0, ⟨i + 1, h⟩, _ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 1 i))
  | _ + 1, ⟨0, _⟩, X => headMergeTuple X
  | n + 1, ⟨i + 1, h⟩, X =>
    consTuple (X 0) (mergeTuple n ⟨i, Nat.lt_of_succ_lt_succ h⟩ fun j => X j.succ)

end

section Linear

variable (k : Type w) [CommRing k] [Preadditive D] [Linear k D] (F : C ⥤ D)

/-- The cochains of degree `n`: the families that are natural in the tuple, that is, the
endomorphisms of the functor `Tₙ ∘ F ^ n`. -/
def cochains (n : ℕ) : Submodule k (Family F n) where
  carrier := {f | ∀ ⦃X Y : Fin n → C⦄ (φ : ∀ i, X i ⟶ Y i),
    f X ≫ tensorMap F n φ = tensorMap F n φ ≫ f Y}
  add_mem' hf hg X Y φ := by
    simp only [Pi.add_apply, Preadditive.add_comp, Preadditive.comp_add, hf φ, hg φ]
  zero_mem' X Y φ := by simp only [Pi.zero_apply, Limits.zero_comp, Limits.comp_zero]
  smul_mem' c f hf X Y φ := by
    simp only [Pi.smul_apply, Linear.smul_comp, Linear.comp_smul, hf φ]

variable [MonoidalPreadditive D] [MonoidalLinear k D]

/-- The first term of the differential: `f ↦ id ⊗ f`, whose value at `(X₁, …, Xₙ₊₁)` is the
identity of `F X₁` tensored with the value of `f` at `(X₂, …, Xₙ₊₁)`. -/
def consFace (n : ℕ) : Family F n →ₗ[k] Family F (n + 1) where
  toFun f X := F.obj (X 0) ◁ f fun i => X i.succ
  map_add' f g := by
    funext X
    exact MonoidalPreadditive.whiskerLeft_add _ _
  map_smul' c f := by
    funext X
    exact MonoidalLinear.whiskerLeft_smul _ _ _

variable [F.Monoidal]

/-- The identification of `F X₁ ⊗ (F X₂ ⊗ ⋯)` with `F (X₁ ⊗ X₂) ⊗ ⋯`: the associativity
constraint followed by the tensor structure `F X₁ ⊗ F X₂ ≅ F (X₁ ⊗ X₂)` of the functor. -/
def headMergeIso {n : ℕ} (X : Fin (n + 1 + 1) → C) :
    tensorObj F (n + 1 + 1) X ≅ tensorObj F (n + 1) (headMergeTuple X) :=
  (α_ (F.obj (X 0)) (F.obj (X (Fin.succ 0))) (tensorObj F n fun j => X j.succ.succ)).symm ≪≫
    whiskerRightIso (Functor.Monoidal.μIso F (X 0) (X (Fin.succ 0))) _

/-- The identification of `F X₁ ⊗ ⋯ ⊗ F Xₙ₊₂` with the product for the tuple in which `Xᵢ` and
`Xᵢ₊₁` are tensored together: the associativity constraint followed by the tensor structure
`F Xᵢ ⊗ F Xᵢ₊₁ ≅ F (Xᵢ ⊗ Xᵢ₊₁)` of the functor, behind the first `i` factors. -/
def mergeIso : (n : ℕ) → (i : Fin (n + 1)) → (X : Fin (n + 1 + 1) → C) →
    (tensorObj F (n + 1 + 1) X ≅ tensorObj F (n + 1) (mergeTuple n i X))
  | 0, ⟨0, _⟩, X => headMergeIso F X
  | 0, ⟨i + 1, h⟩, _ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 1 i))
  | _ + 1, ⟨0, _⟩, X => headMergeIso F X
  | n + 1, ⟨i + 1, h⟩, X =>
    whiskerLeftIso (F.obj (X 0)) (mergeIso n ⟨i, Nat.lt_of_succ_lt_succ h⟩ fun j => X j.succ)

/-- The middle terms of the differential: `f ↦ f_{…, i i+1, …}`, whose value at a tuple is the
value of `f` at the tuple with the neighbours at the places `i` and `i + 1` tensored together,
carried back along `mergeIso`. -/
def mergeFace (n : ℕ) (i : Fin (n + 1)) : Family F (n + 1) →ₗ[k] Family F (n + 1 + 1) where
  toFun f X := (mergeIso F n i X).hom ≫ f (mergeTuple n i X) ≫ (mergeIso F n i X).inv
  map_add' f g := by
    funext X
    simp only [Pi.add_apply, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    funext X
    simp only [Pi.smul_apply, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]

/-- The identification of `F X₁ ⊗ ⋯ ⊗ F Xₙ₊₁` with the product for `(X₁, …, Xₙ)` tensored on
the right with `F Xₙ₊₁`, by the associativity and unit constraints. -/
def snocIso : (n : ℕ) → (X : Fin (n + 1) → C) →
    (tensorObj F (n + 1) X ≅ tensorObj F n (fun i => X i.castSucc) ⊗ F.obj (X (Fin.last n)))
  | 0, X => ρ_ (F.obj (X 0)) ≪≫ (λ_ (F.obj (X 0))).symm
  | n + 1, X => whiskerLeftIso (F.obj (X 0)) (snocIso n fun i => X i.succ) ≪≫ (α_ _ _ _).symm

/-- The last term of the differential: `f ↦ f ⊗ id`, whose value at `(X₁, …, Xₙ₊₁)` is the
value of `f` at `(X₁, …, Xₙ)` tensored with the identity of `F Xₙ₊₁`, carried back along
`snocIso`. -/
def snocFace (n : ℕ) : Family F n →ₗ[k] Family F (n + 1) where
  toFun f X := (snocIso F n X).hom ≫ (f fun i => X i.castSucc) ▷ F.obj (X (Fin.last n)) ≫
    (snocIso F n X).inv
  map_add' f g := by
    funext X
    simp only [Pi.add_apply, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
      Preadditive.comp_add]
  map_smul' c f := by
    funext X
    simp only [Pi.smul_apply, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, RingHom.id_apply]

/-- The Davydov-Yetter differential
`d f = id ⊗ f - f₁₂ + f₂₃ - ⋯ + (-1)ⁿ f_{n n+1} + (-1)ⁿ⁺¹ f ⊗ id` from degree `n` to degree
`n + 1`: the term that tensors the `i`-th and `(i + 1)`-st objects, counted from `1`, has the
sign `(-1)ⁱ`. -/
def differential : (n : ℕ) → Family F n →ₗ[k] Family F (n + 1)
  | 0 => consFace k F 0 - snocFace k F 0
  | n + 1 => consFace k F (n + 1) + ∑ i : Fin (n + 1), (-1 : k) ^ (i.val + 1) • mergeFace k F n i
      + (-1 : k) ^ (n + 1 + 1) • snocFace k F (n + 1)

/-- The cocycles of degree `n`: the cochains that the differential sends to zero. -/
def cocycles (n : ℕ) : Submodule k (Family F n) where
  carrier := {f | f ∈ cochains k F n ∧ differential k F n f = 0}
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, by rw [map_add, hf.2, hg.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, map_zero _⟩
  smul_mem' c f hf := ⟨Submodule.smul_mem _ c hf.1, by rw [map_smul, hf.2, smul_zero]⟩

/-- The coboundaries of degree `n`: the differentials of the cochains of degree `n - 1`, and
zero alone in degree `0`. -/
def coboundaries : (n : ℕ) → Submodule k (Family F n)
  | 0 => ⊥
  | n + 1 => (cochains k F n).map (differential k F n)

end Linear

end DavydovYetterCohomology

open DavydovYetterCohomology in
/-- The Davydov-Yetter cohomology `Hⁿ_F(C)` of a monoidal category `C` with respect to a
monoidal functor `F : C ⥤ D` into a `k`-linear monoidal category `D`: the cohomology in degree
`n` of the complex whose cochains of degree `m` are the natural endomorphisms of the functor
`(X₁, …, Xₘ) ↦ F X₁ ⊗ ⋯ ⊗ F Xₘ` on the `m`-th power of `C` (for `m = 0` the endomorphisms of
the unit object of `D`), with the differential
`d f = id ⊗ f - f₁₂ + f₂₃ - ⋯ + (-1)ᵐ f_{m m+1} + (-1)ᵐ⁺¹ f ⊗ id`, where `f_{i i+1}` is the
value of `f` on the tuple with `Xᵢ ⊗ Xᵢ₊₁` in the place of `Xᵢ, Xᵢ₊₁`, carried back along
`F Xᵢ ⊗ F Xᵢ₊₁ ≅ F (Xᵢ ⊗ Xᵢ₊₁)`.  It is the module of cocycles modulo the coboundaries among
them.  For `F` the identity functor of `C` it is the Davydov-Yetter cohomology `Hⁿ(C)` of `C`.

Convention: the product of a tuple is bracketed to the right and ends in the unit, so that of `(X)` is `F X ⊗ 𝟙`, identified with `F X` by the unit constraint. Wider than the source: `k` a commutative ring, `C` monoidal, `D` `k`-linear monoidal, not multitensor over a field.

See more: egno-tensor-categories p.200
See more: egno-tensor-categories p.201; egno-tensor-categories p.200 ; egno-tensor-categories p.201 -/
def DavydovYetterCohomology {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (k : Type w) [CommRing k]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (F : C ⥤ D) [F.Monoidal] (n : ℕ) : Type (max u v') :=
  cocycles k F n ⧸ (coboundaries k F n).comap (cocycles k F n).subtype

namespace DavydovYetterCohomology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (k : Type w) [CommRing k]
  [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  (F : C ⥤ D) [F.Monoidal] (n : ℕ)

instance : AddCommGroup (DavydovYetterCohomology k F n) :=
  inferInstanceAs (AddCommGroup
    (cocycles k F n ⧸ (coboundaries k F n).comap (cocycles k F n).subtype))

instance : Module k (DavydovYetterCohomology k F n) :=
  inferInstanceAs (Module k
    (cocycles k F n ⧸ (coboundaries k F n).comap (cocycles k F n).subtype))

/-- The cohomology class of a cocycle. -/
def mk : cocycles k F n →ₗ[k] DavydovYetterCohomology k F n :=
  ((coboundaries k F n).comap (cocycles k F n).subtype).mkQ

end DavydovYetterCohomology

end TensorCat
