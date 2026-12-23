/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Category/ModuleCat/Basic.lean
  Copyright (c) 2019 Robert A. Spencer. Authors: Robert A. Spencer, Markus Himmel
-/
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic.Sanity
import Mathlib.LinearAlgebra.Dimension.Constructions

universe w v₁ u₁

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.Multi.Basic

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.Limits

section Preadditive

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {A B : Mon C}

/-- Whiskering is additive, so it commutes with negation. -/
theorem whiskerLeft_neg (X : C) {Y Z : C} (g : Y ⟶ Z) : X ◁ (-g) = -(X ◁ g) := by
  simpa using (tensorLeft X).map_neg (f := g)

/-- Whiskering is additive, so it commutes with negation. -/
theorem neg_whiskerRight {Y Z : C} (g : Y ⟶ Z) (X : C) : (-g) ▷ X = -(g ▷ X) :=
  (tensorRight X).map_neg (f := g)

/-- The maps `M.X ⟶ N.X` intertwining both actions form an additive subgroup of
`Hom_C(M.X, N.X)`: composition and whiskering are additive. -/
def homAddSubgroup (M N : Bimod A B) : AddSubgroup (M.X ⟶ N.X) where
  carrier := {g | M.actLeft ≫ g = A.X ◁ g ≫ N.actLeft ∧ M.actRight ≫ g = g ▷ B.X ≫ N.actRight}
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · rw [Limits.comp_zero, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp]
    · rw [Limits.comp_zero, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
  add_mem' := by
    rintro f g ⟨hf₁, hf₂⟩ ⟨hg₁, hg₂⟩
    refine ⟨?_, ?_⟩
    · rw [Preadditive.comp_add, hf₁, hg₁, MonoidalPreadditive.whiskerLeft_add,
        Preadditive.add_comp]
    · rw [Preadditive.comp_add, hf₂, hg₂, MonoidalPreadditive.add_whiskerRight,
        Preadditive.add_comp]
  neg_mem' := by
    rintro f ⟨hf₁, hf₂⟩
    refine ⟨?_, ?_⟩
    · rw [Preadditive.comp_neg, hf₁, whiskerLeft_neg, Preadditive.neg_comp]
    · rw [Preadditive.comp_neg, hf₂, neg_whiskerRight, Preadditive.neg_comp]

/-- The underlying map of a bimodule morphism intertwines both actions. -/
theorem hom_mem {M N : Bimod A B} (f : M ⟶ N) : f.hom ∈ homAddSubgroup M N :=
  ⟨f.left_act_hom, f.right_act_hom⟩

/-- A bimodule morphism from an intertwining map. -/
def ofMem (M N : Bimod A B) (g : M.X ⟶ N.X) (h : g ∈ homAddSubgroup M N) : M ⟶ N :=
  Bimod.Hom.mk g h.1 h.2

instance instZeroHom (M N : Bimod A B) : Zero (M ⟶ N) :=
  ⟨ofMem M N 0 (zero_mem _)⟩

instance instAddHom (M N : Bimod A B) : Add (M ⟶ N) :=
  ⟨fun f g => ofMem M N (f.hom + g.hom) (add_mem (hom_mem f) (hom_mem g))⟩

instance instNegHom (M N : Bimod A B) : Neg (M ⟶ N) :=
  ⟨fun f => ofMem M N (-f.hom) (neg_mem (hom_mem f))⟩

instance instSubHom (M N : Bimod A B) : Sub (M ⟶ N) :=
  ⟨fun f g => ofMem M N (f.hom - g.hom) (sub_mem (hom_mem f) (hom_mem g))⟩

instance instSMulNatHom (M N : Bimod A B) : SMul ℕ (M ⟶ N) :=
  ⟨fun n f => ofMem M N (n • f.hom) (nsmul_mem (hom_mem f) n)⟩

instance instSMulIntHom (M N : Bimod A B) : SMul ℤ (M ⟶ N) :=
  ⟨fun n f => ofMem M N (n • f.hom) (zsmul_mem (hom_mem f) n)⟩

variable {M N : Bimod A B}

@[simp] theorem hom_zero : (0 : M ⟶ N).hom = 0 := rfl
@[simp] theorem hom_add (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := rfl
@[simp] theorem hom_neg (f : M ⟶ N) : (-f).hom = -f.hom := rfl
@[simp] theorem hom_sub (f g : M ⟶ N) : (f - g).hom = f.hom - g.hom := rfl
@[simp] theorem hom_nsmul (n : ℕ) (f : M ⟶ N) : (n • f).hom = n • f.hom := rfl
@[simp] theorem hom_zsmul (n : ℤ) (f : M ⟶ N) : (n • f).hom = n • f.hom := rfl

omit [Preadditive C] [MonoidalPreadditive C] in
/-- `f ↦ f.hom` is injective on bimodule morphisms. -/
theorem hom_injective (M N : Bimod A B) : Function.Injective fun f : M ⟶ N => f.hom :=
  fun f g h => Bimod.hom_ext f g h

instance instAddCommGroupHom (M N : Bimod A B) : AddCommGroup (M ⟶ N) :=
  (hom_injective M N).addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- `Bimod A B` is preadditive when `C` is preadditive and monoidally preadditive. -/
instance instPreadditiveBimod : Preadditive (Bimod A B) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ f f' g := Bimod.hom_ext _ _ (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := Bimod.hom_ext _ _ (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

/-- `Bimod.forget` is additive (it is `f ↦ f.hom`). -/
instance instAdditiveForget : (Bimod.forget A (B := B)).Additive where
  map_add := rfl

end Preadditive

section Linear

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]
  {A B : Mon C}

/-- Intertwining maps are closed under scalars: composition and whiskering are linear. -/
theorem smul_mem_homAddSubgroup {M N : Bimod A B} (r : k) {g : M.X ⟶ N.X}
    (h : g ∈ homAddSubgroup M N) : r • g ∈ homAddSubgroup M N := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨?_, ?_⟩
  · rw [Linear.comp_smul, h₁, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  · rw [Linear.comp_smul, h₂, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

instance instSMulHom (M N : Bimod A B) : SMul k (M ⟶ N) :=
  ⟨fun r f => ofMem M N (r • f.hom) (smul_mem_homAddSubgroup k r (hom_mem f))⟩

@[simp] theorem hom_smul {M N : Bimod A B} (r : k) (f : M ⟶ N) : (r • f).hom = r • f.hom :=
  rfl

/-- `f ↦ f.hom` as an additive map. -/
def homAddMonoidHom (M N : Bimod A B) : (M ⟶ N) →+ (M.X ⟶ N.X) where
  toFun f := f.hom
  map_zero' := rfl
  map_add' _ _ := rfl

instance instModuleHom (M N : Bimod A B) : Module k (M ⟶ N) :=
  Function.Injective.module k (homAddMonoidHom M N) (hom_injective M N) fun _ _ => rfl

/-- `Bimod A B` is `k`-linear when `C` is `k`-linear and monoidally `k`-linear. -/
instance instLinearBimod : Linear k (Bimod A B) where
  homModule := instModuleHom k
  smul_comp _ _ _ r f g := Bimod.hom_ext _ _ (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := Bimod.hom_ext _ _ (Linear.comp_smul _ _ _ f.hom r g.hom)

/-- `Bimod.forget` is `k`-linear (it is `f ↦ f.hom`). -/
instance instLinearForget : (Bimod.forget A (B := B)).Linear k where
  map_smul _ _ := rfl

end Linear

section Bimodules

variable (k : Type w) [Field k] (R : Type w) [Ring R] [Algebra k R]

/-- The monoid object of `Vec_k` carried by the `k`-algebra `R`: the object of Mathlib's
bicategory of bimodules whose endomorphism category is `AlgCat.Bimodules k R`. -/
noncomputable abbrev monObj : Mon (ModuleCat.{w} k) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k R)

noncomputable instance instPreadditiveBimodules : Preadditive (AlgCat.Bimodules k R) :=
  inferInstanceAs (Preadditive (Bimod (monObj k R) (monObj k R)))

noncomputable instance instLinearBimodules : Linear k (AlgCat.Bimodules k R) :=
  inferInstanceAs (Linear k (Bimod (monObj k R) (monObj k R)))

variable [FiniteDimensional k R] [IsSemisimpleRing R]

/-- The identity of `R-bimod` as a fiber functor `R-bimod ⥤ R-bimod` (ENO §2.5, p. 8: the
forgetful functor of `Rep(A)` to `R-bimod` for a weak Hopf algebra `A` with base `R`, here
`A = R`): monoidal, faithful, exact, additive and `k`-linear on underlying vector spaces. -/
noncomputable def idFiberFunctor : BimodFiberFunctor k (AlgCat.Bimodules k R) R where
  toFunctor := 𝟭 _
  additive := { map_add := rfl }
  linear := { map_smul := fun _ _ => rfl }

end Bimodules

/-- The identity fiber functor of `(ℚ × ℚ)-bimod`. `R = ℚ × ℚ` is a finite-dimensional
semisimple `ℚ`-algebra with two non-isomorphic simple modules (`finrank ℚ R = 2`, `finrank_QQ`),
so `R-bimod` is ENO's standard multi-fusion category of finite-dimensional bimodules over a
finite-dimensional semisimple algebra, with unit `𝟙 = M₁₁ ⊕ M₂₂` (p. 4), and its identity is the
tautological fiber functor of §2.5 (pp. 7–8). -/
noncomputable def idFiberFunctorQQ :
    BimodFiberFunctor ℚ (AlgCat.Bimodules ℚ (ℚ × ℚ)) (ℚ × ℚ) :=
  idFiberFunctor ℚ (ℚ × ℚ)

noncomputable def idFiberFunctorQ : BimodFiberFunctor ℚ (AlgCat.Bimodules ℚ ℚ) ℚ :=
  idFiberFunctor ℚ ℚ

/-- The underlying functor is the identity (so it reflects isomorphisms and is not a
constant functor). -/
theorem idFiberFunctorQQ_toFunctor : idFiberFunctorQQ.toFunctor = 𝟭 _ := rfl

/-- The base `ℚ × ℚ` has dimension `2` — two unit summands `𝟙 = M₁₁ ⊕ M₂₂`. -/
theorem finrank_QQ : Module.finrank ℚ (ℚ × ℚ) = 2 := by
  simp only [Module.finrank_prod, Module.finrank_self]

/-- The degenerate base `ℚ` has a single unit summand. -/
theorem finrank_Q : Module.finrank ℚ ℚ = 1 := by
  simp only [Module.finrank_self]

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.Multi.Basic
