/-
Tests for the notion of `Canon.TensorCat.JordanHolderSeries`.
-/
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Canon.Lemmas.TensorCat.JordanHolderSeries
import Canon.Lemmas.TensorCat.LengthFunction
import Canon.Lemmas.TensorCat.ModuleValues
import Canon.Lemmas.TensorCat.Vec
import Canon.TensorCat.JordanHolderSeries
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for Jordan–Hölder series

* An object has a Jordan–Hölder series exactly when it has finite length
  (`TensorCat.HasFiniteLength`), and in a category of modules exactly when the module has finite
  length in Mathlib's sense; the length of the series is then the length of the module.
* The Jordan–Hölder theorem: two series of one object have the same length, and the same sum of
  the values on their quotients of any function that is constant on isomorphism classes of simple
  objects.
* The subobjects of a series increase strictly. The objects with a series of length zero are the
  zero objects, those with a series of length one the simple objects.
* Examples: the series `0 ⊂ k ⊂ k ⊕ k` of the plane over a field `k`, of length two with both
  quotients `k`, in the category of all vector spaces and in that of the finite-dimensional ones;
  the cyclic group of order four has a series. Non-examples: the group of integers has no series;
  the chain `0 ⊂ k ⊕ k` is not a series.
* The series are those of `CategoryTheory.JordanHolderSeries`.
-/

namespace TensorCat.JordanHolderSeries

open CategoryTheory CategoryTheory.Limits

universe w v u

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- Property. An object has a Jordan–Hölder series exactly when it has finite length. -/
theorem nonempty_iff_hasFiniteLength (X : C) :
    Nonempty (TensorCat.JordanHolderSeries X) ↔ HasFiniteLength X :=
  nonempty_jordanHolderSeries_iff_hasFiniteLength X

/-- Property (the Jordan–Hölder theorem). Two Jordan–Hölder series of an object have the same
length. -/
theorem length_unique (s t : TensorCat.JordanHolderSeries X) : s.length = t.length :=
  s.length_eq t

/-- Property (the Jordan–Hölder theorem). Let `φ` be a function on objects, with values in a
commutative monoid, that takes the same value on isomorphic simple objects. The sum of the values
of `φ` on the quotients `Xᵢ₊₁ / Xᵢ` is the same for any two Jordan–Hölder series of an object.
For `φ` the indicator of the isomorphism class of a simple object the sum is the number of times
this simple object occurs among the quotients. -/
theorem sum_unique {A : Type w} [AddCommMonoid A] (φ : C → A)
    (hφ : ∀ S T : C, Simple S → Simple T → Nonempty (S ≅ T) → φ S = φ T)
    (s t : TensorCat.JordanHolderSeries X) :
    ∑ i : Fin s.length, φ (cokernel (Subobject.ofLE _ _ (s.le_succ i))) =
      ∑ i : Fin t.length, φ (cokernel (Subobject.ofLE _ _ (t.le_succ i))) :=
  s.sum_eq φ hφ t

/-- Property. The subobjects of a Jordan–Hölder series increase strictly: each inclusion
`Xᵢ ⊂ Xᵢ₊₁` is proper. -/
theorem sub_strictMono (s : TensorCat.JordanHolderSeries X) : StrictMono s.sub :=
  Fin.strictMono_iff_lt_succ.2 s.sub_lt_succ

/-- Property. The objects with a Jordan–Hölder series of length zero are the zero objects. -/
theorem exists_length_eq_zero_iff (X : C) :
    (∃ s : TensorCat.JordanHolderSeries X, s.length = 0) ↔ IsZero X :=
  exists_jordanHolderSeries_length_eq_zero_iff X

/-- Property. The objects with a Jordan–Hölder series of length one are the simple objects. -/
theorem exists_length_eq_one_iff (X : C) :
    (∃ s : TensorCat.JordanHolderSeries X, s.length = 1) ↔ Simple X :=
  exists_jordanHolderSeries_length_eq_one_iff X

/-- Example. An object `X` with a simple subobject `S`, given by a monomorphism `i : S ⟶ X`,
whose quotient `X / S` is simple has the series `0 ⊂ S ⊂ X`: it has length two, its middle term
is `S`, and each of its two quotients is isomorphic to `S` or to `X / S`. -/
theorem exists_series_of_extension {S : C} (i : S ⟶ X) [Mono i] [Simple S]
    [Simple (cokernel i)] :
    ∃ s : TensorCat.JordanHolderSeries X, s.length = 2 ∧ s.sub 1 = Subobject.mk i ∧
      ∀ j : Fin s.length,
        Nonempty (cokernel (Subobject.ofLE _ _ (s.le_succ j)) ≅ S) ∨
          Nonempty (cokernel (Subobject.ofLE _ _ (s.le_succ j)) ≅ cokernel i) :=
  ⟨ofExtension i, rfl, rfl, ofExtension_factor i⟩

/-- Link. The Jordan–Hölder series of this file are those of `CategoryTheory.JordanHolderSeries`,
with the same subobjects. -/
def equivRelSeries (X : C) :
    TensorCat.JordanHolderSeries X ≃ CategoryTheory.JordanHolderSeries X where
  toFun s :=
    { length := s.length
      toFun := s.sub
      step := fun i => ⟨s.le_succ i, s.simple_cokernel i⟩
      head_eq_bot := s.sub_zero
      last_eq_top := s.sub_last }
  invFun t :=
    { length := t.length
      sub := t.toFun
      sub_zero := t.head_eq_bot
      sub_last := t.last_eq_top
      le_succ := fun i => (t.step i).1
      simple_cokernel := fun i => (t.step i).2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Link. The quotients of a series are the factors of the corresponding series of
`CategoryTheory.JordanHolderSeries`. -/
theorem equivRelSeries_factor (s : TensorCat.JordanHolderSeries X) (i : Fin s.length) :
    (equivRelSeries X s).factor i = cokernel (Subobject.ofLE _ _ (s.le_succ i)) :=
  rfl

end Abelian

section Modules

variable {R : Type u} [Ring R]

/-- Property. In the category of modules over a ring, a module has a Jordan–Hölder series
exactly when it has finite length in Mathlib's sense. -/
theorem nonempty_moduleCat_iff (M : ModuleCat.{v} R) :
    Nonempty (TensorCat.JordanHolderSeries M) ↔ IsFiniteLength R M := by
  rw [nonempty_jordanHolderSeries_iff_hasFiniteLength]
  constructor
  · intro h
    induction h with
    | zero X hX => exact moduleCat_isFiniteLength_of_isZero hX
    | step i p w hi hp _ hZ ih =>
      exact moduleCat_isFiniteLength_of_simple_cokernel i p w hi hp ih hZ
  · intro h
    exact moduleCat_induction_of_isFiniteLength HasFiniteLength.zero HasFiniteLength.step h

/-- Value. The length of a Jordan–Hölder series of a module is Mathlib's length of the
module. -/
theorem moduleCat_length_eq (M : ModuleCat.{v} R) (s : TensorCat.JordanHolderSeries M) :
    Module.length R M = s.length :=
  s.moduleCat_length

/-- Value. The Jordan–Hölder series of a vector space of finite dimension `n` have length
`n`. -/
theorem length_eq_finrank (k : Type u) [Field k] (V : ModuleCat.{v} k) [Module.Finite k V]
    (s : TensorCat.JordanHolderSeries V) : s.length = Module.finrank k V := by
  have h := s.moduleCat_length
  rw [Module.length_eq_finrank] at h
  exact_mod_cast h.symm

/-- Example. The cyclic group of order four has a Jordan–Hölder series; it is not a direct sum
of simple groups. -/
theorem nonempty_zmod_four : Nonempty (TensorCat.JordanHolderSeries (ModuleCat.of ℤ (ZMod 4))) :=
  (nonempty_moduleCat_iff _).2 isFiniteLength_zmod_four

/-- Non-example. The abelian group of integers has no Jordan–Hölder series. -/
theorem isEmpty_int : IsEmpty (TensorCat.JordanHolderSeries (ModuleCat.of ℤ ℤ)) :=
  not_nonempty_iff.1 fun h => not_isFiniteLength_int ((nonempty_moduleCat_iff _).1 h)

end Modules

section Plane

variable (k : Type u) [Field k]

/-- The inclusion of the first axis in the plane is a monomorphism. -/
instance mono_inl : Mono (ModuleCat.ofHom (LinearMap.inl k k k)) :=
  (ModuleCat.mono_iff_injective _).2 LinearMap.inl_injective

/-- The quotient of the plane by its first axis is the line. -/
noncomputable def cokernelInlIso :
    cokernel (ModuleCat.ofHom (LinearMap.inl k k k)) ≅ ModuleCat.of k k :=
  ModuleCat.cokernelIsoRangeQuotient _ ≪≫
    (((LinearMap.range (LinearMap.inl k k k)).quotEquivOfEq _ (LinearMap.range_inl k k k)).trans
      ((LinearMap.snd k k k).quotKerEquivOfSurjective LinearMap.snd_surjective)).toModuleIso

/-- The line is a simple vector space. -/
instance simple_line : Simple (ModuleCat.of k k) :=
  simple_of_finrank_eq_one (k := k) (Module.finrank_self k)

/-- The quotient of the plane by its first axis is a simple vector space. -/
instance simple_cokernel_inl : Simple (cokernel (ModuleCat.ofHom (LinearMap.inl k k k))) :=
  Simple.of_iso (cokernelInlIso k)

/-- Example. The plane `k ⊕ k` over a field `k` has the Jordan–Hölder series `0 ⊂ k ⊂ k ⊕ k`,
whose middle term is the first axis: it has length two and both of its quotients are
isomorphic to `k`. -/
theorem exists_series_plane :
    ∃ s : TensorCat.JordanHolderSeries (ModuleCat.of k (k × k)), s.length = 2 ∧
      s.sub 1 = Subobject.mk (ModuleCat.ofHom (LinearMap.inl k k k)) ∧
      ∀ j : Fin s.length,
        Nonempty (cokernel (Subobject.ofLE _ _ (s.le_succ j)) ≅ ModuleCat.of k k) := by
  obtain ⟨s, h2, h1, hf⟩ := exists_series_of_extension (ModuleCat.ofHom (LinearMap.inl k k k))
  refine ⟨s, h2, h1, fun j => ?_⟩
  rcases hf j with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact ⟨e⟩
  · exact ⟨e ≪≫ cokernelInlIso k⟩

/-- Non-example. The chain `0 ⊂ k ⊕ k` is not a Jordan–Hölder series of the plane: the plane has
no series of length one. -/
theorem not_exists_length_eq_one_plane :
    ¬ ∃ s : TensorCat.JordanHolderSeries (ModuleCat.of k (k × k)), s.length = 1 := by
  rintro ⟨s, hs⟩
  have h := length_eq_finrank k (ModuleCat.of k (k × k)) s
  rw [hs] at h
  have h2 : Module.finrank k (k × k) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have h3 : Module.finrank k (ModuleCat.of k (k × k)) = 2 := h2
  omega

end Plane

section FinitePlane

variable (k : Type u) [Field k]

/-- The inclusion of the first axis in the plane, in the category of finite-dimensional vector
spaces, is a monomorphism. -/
instance mono_inl_fgModuleCat : Mono (FGModuleCat.ofHom (LinearMap.inl k k k)) :=
  (fgModuleCat_mono_iff_injective _).2 LinearMap.inl_injective

/-- The line is a simple finite-dimensional vector space. -/
instance simple_line_fgModuleCat : Simple (FGModuleCat.of k k) :=
  fgModuleCat_simple_field

/-- The quotient of the plane by its first axis is a simple finite-dimensional vector space: it
has dimension one. -/
instance simple_cokernel_inl_fgModuleCat :
    Simple (cokernel (FGModuleCat.ofHom (LinearMap.inl k k k))) := by
  have hS : (ShortComplex.mk (FGModuleCat.ofHom (LinearMap.inl k k k)) (cokernel.π _)
      (cokernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  have h := fgModuleCat_finrank_of_shortExact hS
  have h1 : Module.finrank k (FGModuleCat.of k (k × k)) = 2 := by
    change Module.finrank k (k × k) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  have h2 : Module.finrank k (FGModuleCat.of k k) = 1 := Module.finrank_self k
  refine fgModuleCat_simple_of_finrank_eq_one ?_
  dsimp only at h
  omega

/-- Example. In the category of finite-dimensional vector spaces over a field `k` the plane
`k ⊕ k` has the Jordan–Hölder series `0 ⊂ k ⊂ k ⊕ k`, whose middle term is the first axis: it
has length two and both of its quotients are isomorphic to `k`. -/
theorem exists_series_plane_fgModuleCat :
    ∃ s : TensorCat.JordanHolderSeries (FGModuleCat.of k (k × k)), s.length = 2 ∧
      s.sub 1 = Subobject.mk (FGModuleCat.ofHom (LinearMap.inl k k k)) ∧
      ∀ j : Fin s.length,
        Nonempty (cokernel (Subobject.ofLE _ _ (s.le_succ j)) ≅ FGModuleCat.of k k) :=
  ⟨ofExtension (FGModuleCat.ofHom (LinearMap.inl k k k)), rfl, rfl, fun j =>
    haveI := (ofExtension (FGModuleCat.ofHom (LinearMap.inl k k k))).simple_cokernel j
    fgModuleCat_simple_iso _⟩

end FinitePlane

/-! ### Tests on the vector spaces over the rational numbers -/

/-- Property. A rational vector space with a Jordan–Hölder series of length zero is zero. -/
theorem isZero_of_length_eq_zero_rat :
    ∀ (X : ModuleCat.{0} ℚ) (s : TensorCat.JordanHolderSeries X), s.length = 0 → IsZero X :=
  fun X s hs => (exists_jordanHolderSeries_length_eq_zero_iff X).1 ⟨s, hs⟩

/-- Property. A rational vector space with a Jordan–Hölder series of length one is simple. -/
theorem simple_of_length_eq_one_rat :
    ∀ (X : ModuleCat.{0} ℚ) (s : TensorCat.JordanHolderSeries X), s.length = 1 → Simple X :=
  fun X s hs => (exists_jordanHolderSeries_length_eq_one_iff X).1 ⟨s, hs⟩

/-- Property. A rational vector space with a Jordan–Hölder series of length two is not
simple. -/
theorem not_simple_of_length_eq_two_rat :
    ∀ (X : ModuleCat.{0} ℚ) (s : TensorCat.JordanHolderSeries X), s.length = 2 → ¬ Simple X :=
  fun X s hs hX => by
    have h : s.length = 1 := s.length_eq (@ofSimple _ _ _ X hX)
    omega

end TensorCat.JordanHolderSeries
