import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.GradedMulAction
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.TensorProduct.Basic

open CategoryTheory Limits TensorProduct DirectSum

namespace LinearMap

variable {A Ω : Type*} [CommRing A] {M N : Ω → Type*} [∀ ω, AddCommGroup (M ω)]
  [∀ ω, Module A (M ω)] [∀ ω, AddCommGroup (N ω)] [∀ ω, Module A (N ω)]

def gradedHomComponent (H : AddSubgroup (∀ ω, M ω →ₗ[A] N ω)) (𝓜 : ∀ ω, ℤ → AddSubgroup (M ω))
    (𝓝 : ∀ ω, ℤ → AddSubgroup (N ω)) (r : ℤ) : AddSubgroup (∀ ω, M ω →ₗ[A] N ω) :=
  H ⊓
    { carrier := {φ | ∀ ω i, ∀ x ∈ 𝓜 ω i, φ ω x ∈ 𝓝 ω (i + r)}
      add_mem' := fun hφ hψ ω i _ hx => (𝓝 ω (i + r)).add_mem (hφ ω i _ hx) (hψ ω i _ hx)
      zero_mem' := fun ω i _ _ => (𝓝 ω (i + r)).zero_mem
      neg_mem' := fun hφ ω i _ hx => (𝓝 ω (i + r)).neg_mem (hφ ω i _ hx) }

abbrev GradedHom (H : AddSubgroup (∀ ω, M ω →ₗ[A] N ω)) (𝓜 : ∀ ω, ℤ → AddSubgroup (M ω))
    (𝓝 : ∀ ω, ℤ → AddSubgroup (N ω)) : Type _ :=
  ⨁ r, gradedHomComponent H 𝓜 𝓝 r

instance gradedHomComponent.gradedMonoid (H : Subring (∀ ω, M ω →ₗ[A] M ω))
    (𝓜 : ∀ ω, ℤ → AddSubgroup (M ω)) :
    SetLike.GradedMonoid (gradedHomComponent H.toAddSubgroup 𝓜 𝓜) where
  one_mem := ⟨H.one_mem, fun ω i x hx => by rw [add_zero]; exact hx⟩
  mul_mem r s φ ψ hφ hψ := by
    refine ⟨H.mul_mem hφ.1 hψ.1, fun ω i x hx => ?_⟩
    have key : ∀ {n m : ℤ}, n = m → φ ω (ψ ω x) ∈ 𝓜 ω n → φ ω (ψ ω x) ∈ 𝓜 ω m :=
      fun h hn => h ▸ hn
    exact key (by omega) (hφ.2 ω _ _ (hψ.2 ω i x hx))

instance gradedHomComponent.gradedSMul (𝒜 : ℤ → AddSubgroup A)
    (H : Submodule A (∀ ω, M ω →ₗ[A] N ω)) (𝓜 : ∀ ω, ℤ → AddSubgroup (M ω))
    (𝓝 : ∀ ω, ℤ → AddSubgroup (N ω)) [∀ ω, SetLike.GradedSMul 𝒜 (𝓝 ω)] :
    SetLike.GradedSMul 𝒜 (gradedHomComponent H.toAddSubgroup 𝓜 𝓝) where
  smul_mem j r a φ ha hφ := by
    refine ⟨H.smul_mem a hφ.1, fun ω i x hx => ?_⟩
    have key : ∀ {n m : ℤ}, n = m → a • φ ω x ∈ 𝓝 ω n → a • φ ω x ∈ 𝓝 ω m :=
      fun h hn => h ▸ hn
    exact key (by simp only [vadd_eq_add]; omega)
      (SetLike.GradedSMul.smul_mem ha (hφ.2 ω i x hx))

end LinearMap

namespace CategoryTheory.Linear

variable (S Z : Type*) [CommRing S] [CommRing Z] [Algebra S Z]
  {C : Type*} [Category C] [Preadditive C] [Linear S C]

abbrev homBaseChange (X Y : C) : Type _ := Z ⊗[S] (X ⟶ Y)

def homBaseChangeGrading {X Y : C} (𝓗 : ℤ → AddSubgroup (X ⟶ Y)) (r : ℤ) :
    Submodule Z (homBaseChange S Z X Y) :=
  Submodule.span Z ((fun f => (1 : Z) ⊗ₜ[S] f) '' 𝓗 r)

noncomputable def homBaseChangeComp (X Y W : C) :
    homBaseChange S Z X Y →ₗ[Z] homBaseChange S Z Y W →ₗ[Z] homBaseChange S Z X W :=
  ((LinearMap.baseChangeHom S Z (Y ⟶ W) (X ⟶ W)) ∘ₗ Linear.comp X Y W).liftBaseChange Z

noncomputable abbrev biproductEndBaseChange [HasFiniteBiproducts C] {X : Type*} [Finite X]
    (Q : X → C) : Type _ :=
  Z ⊗[S] End (⨁ Q)

end CategoryTheory.Linear

namespace AffineWeylGroup

variable (W : Type*) {X : Type*} [AddCommGroup X] [SMul W X]

def cosetRepSet (L : AddSubgroup X) (reps : X ⧸ L → X)
    (hreps : ∀ c, QuotientAddGroup.mk (reps c) = c) (p : ℤ) (Xp : Set X) (ν₀ : X) : Set W :=
  {v | ∃ c : X ⧸ L, ∃ μ ∈ Xp, v • ν₀ = p • reps c + μ}

end AffineWeylGroup

namespace CategoryTheory.Linear

open AffineWeylGroup

variable (W : Type*) {X : Type*} [AddCommGroup X] [SMul W X]

noncomputable abbrev cosetSum {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    (Q : W → C) (L : AddSubgroup X) (reps : X ⧸ L → X)
    (hreps : ∀ c, QuotientAddGroup.mk (reps c) = c) (p : ℤ) (Xp : Set X) (ν₀ : X)
    [Finite (cosetRepSet W L reps hreps p Xp ν₀)] : C :=
  ⨁ fun v : cosetRepSet W L reps hreps p Xp ν₀ => Q v

noncomputable abbrev eSharp (S Z : Type*) [CommRing S] [CommRing Z] [Algebra S Z]
    {C : Type*} [Category C] [Preadditive C] [Linear S C] [HasFiniteBiproducts C]
    (Q : W → C) (L : AddSubgroup X) (reps : X ⧸ L → X)
    (hreps : ∀ c, QuotientAddGroup.mk (reps c) = c) (p : ℤ) (Xp : Set X) (ν₀ : X)
    [Finite (cosetRepSet W L reps hreps p Xp ν₀)] : Type _ :=
  biproductEndBaseChange S Z fun v : cosetRepSet W L reps hreps p Xp ν₀ => Q v

end CategoryTheory.Linear

namespace AffineWeylGroup

structure LinkageEnumeration (W : Type*) {X : Type*} [SMul W X] (sl : X → X → Prop)
    (bar : X → X) (ν₀ : X) where
  r : ℕ
  w : Fin r → W
  injective : Function.Injective w
  mem_range_iff (v : W) : v ∈ Set.range w ↔
    sl ν₀ (v • ν₀) ∧ sl (v • ν₀) (bar (v • ν₀)) ∧ sl (bar (v • ν₀)) (bar ν₀)
  lt_of_linked (i j : Fin r) : sl (w i • ν₀) (w j • ν₀) → sl (w j • ν₀) (bar (w j • ν₀)) →
    sl (bar (w j • ν₀)) (bar (w i • ν₀)) → i ≠ j → j < i

namespace LinkageEnumeration

variable {W X : Type*} [SMul W X] {sl : X → X → Prop} {bar : X → X} {ν₀ : X}
  (e : LinkageEnumeration W sl bar ν₀) (S Z : Type*) [CommRing S] [CommRing Z] [Algebra S Z]
  {C : Type*} [Category C] [Preadditive C] [Linear S C] (Q : W → C)

abbrev homBaseChange (i j : Fin e.r) : Type _ := Linear.homBaseChange S Z (Q (e.w i)) (Q (e.w j))

noncomputable abbrev biproduct [HasFiniteBiproducts C] (I : Finset (Fin e.r)) : C :=
  ⨁ fun i : I => Q (e.w i)

noncomputable abbrev endBaseChange [HasFiniteBiproducts C] (I : Finset (Fin e.r)) : Type _ :=
  Linear.biproductEndBaseChange S Z fun i : I => Q (e.w i)

end LinkageEnumeration

end AffineWeylGroup
