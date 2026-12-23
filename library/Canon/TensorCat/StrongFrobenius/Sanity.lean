/-
Tests for the strong Frobenius property.
-/
import Canon.TensorCat.StrongFrobenius
import Canon.CategoryTheory.Monoidal.Fusion.Integral
import Canon.Lemmas.TensorCat.StrongFrobenius.Fibre
import Canon.Lemmas.TensorCat.StrongFrobenius.Pointed
import Canon.Lemmas.TensorCat.StrongFrobenius.Unique
import Canon.Lemmas.TensorCat.FusionCoeffValues
import Canon.Lemmas.TensorCat.ModuleCategoryInstances
import Canon.Lemmas.TensorCat.SemisimpleHom
import Canon.Lemmas.TensorCat.VecG.Pointed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for the strong Frobenius property

* Indecomposable module categories: the regular module category of a fusion category is
  indecomposable, the zero module category is not; a semisimple module category over a
  multitensor category is indecomposable exactly when it is not zero and any two simple
  objects `m`, `n` have a non-zero morphism `n ⟶ X ⊙ₗ m`; so it is indecomposable when all its
  simple objects are isomorphic, and it is not when two simple objects are not connected. For
  abelian module categories this is the condition `MonoidalLeftAction.IsIndecomposable`.
* Normalised Frobenius–Perron dimensions: on the regular module category the dimension of
  objects is one, and the only one; its double, its negative and a constant are not; there is
  none when there are infinitely many classes of simple objects; on an indecomposable module
  category there is at most one; over a pointed fusion category of rank `N` all `r` simple
  objects of an indecomposable module category have dimension `√(N / r)`.
* The strong Frobenius property: it is the integrality of the quotients for the module
  categories that are not zero and whose simple objects are connected by the action; pointed
  fusion categories have it, among them vector spaces and the graded vector spaces `Vec_G^ω`;
  it gives the Frobenius property, that `FPdim(C) / FPdim(X)` is an algebraic integer for
  simple objects `X` of `C`, which is divisibility when the dimensions are integers; a fusion
  category of dimension `5` with a simple object of dimension `2` would not have it.
* Vector spaces as a module category over the graded vector spaces of a finite group `G`,
  through the forgetful functor: it is indecomposable, the normalised dimension of a vector
  space is its dimension times `√|G|`, and the quotient for the simple object is `√|G|`; for
  `G = ℤ/2` this is `√2`, an algebraic integer that is not an integer.
* The two examples with their data, `hasStrongFrobeniusProperty_vec_complex_data` and
  `hasStrongFrobeniusProperty_vecG_two_complex_data`: the property, a module category that the
  definition ranges over, and the normalised dimension function on it.
-/

namespace TensorCat

namespace StrongFrobeniusSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open TensorCat.FrobeniusPerron

universe w v₁ u₁ v₂ u₂

attribute [local instance] fgModuleCat_isFusion

/-! ### Indecomposable module categories -/

section Indecomposable

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Example. The regular module category of a fusion category is indecomposable. -/
theorem isIndecomposableAction_regular [IsFusion k C] : IsIndecomposableAction C C :=
  TensorCat.isIndecomposableAction_regular k C

/-- Example. Finite-dimensional vector spaces, acting on themselves, are indecomposable. -/
theorem isIndecomposableAction_fgModuleCat (k : Type w) [Field k] :
    IsIndecomposableAction (FGModuleCat.{w} k) (FGModuleCat.{w} k) :=
  TensorCat.isIndecomposableAction_regular k _

omit [Preadditive C] in
/-- Non-example. The zero module category is not indecomposable: all its objects are zero. -/
theorem not_isIndecomposableAction_zeroCat :
    ¬ IsIndecomposableAction C ZeroCat.{v₂, u₂} := fun h => by
  obtain ⟨m, hm⟩ := h.1
  exact hm (ZeroCat.isZero m)

variable {C} {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [IsMultitensor k C] [IsModuleCategory k C M] [IsSemisimple M]

include k in
/-- Characterisation. A semisimple module category over a multitensor category is
indecomposable exactly when it has an object that is not zero and any two simple objects
`m`, `n` are connected by the action: some `X ⊙ₗ m` receives a non-zero morphism from `n`. -/
theorem isIndecomposableAction_iff_exists_hom_ne_zero :
    IsIndecomposableAction C M ↔ (∃ m : M, ¬ IsZero m) ∧
      ∀ m n : M, Simple m → Simple n → ∃ (X : C) (f : n ⟶ X ⊙ₗ m), f ≠ 0 :=
  TensorCat.isIndecomposableAction_iff_exists_hom_ne_zero k

include k in
/-- Property. In an indecomposable semisimple module category every simple object `n` occurs
in `X ⊙ₗ m` for some object `X`, for each simple object `m`. -/
theorem exists_hom_ne_zero (h : IsIndecomposableAction C M) (m n : M) [Simple m] [Simple n] :
    ∃ (X : C) (f : n ⟶ X ⊙ₗ m), f ≠ 0 :=
  h.exists_hom_ne_zero k m n

include k in
/-- Non-example, conditionally. A semisimple module category with two simple objects `m`, `n`
such that no `X ⊙ₗ m` receives a non-zero morphism from `n` is not indecomposable. -/
theorem not_isIndecomposableAction_of_forall_hom_eq_zero (m n : M) [Simple m] [Simple n]
    (h0 : ∀ (X : C) (f : n ⟶ X ⊙ₗ m), f = 0) : ¬ IsIndecomposableAction C M := fun h => by
  obtain ⟨X, f, hf⟩ := h.exists_hom_ne_zero k m n
  exact hf (h0 X f)

include k in
/-- Example. A semisimple module category that is not zero and all of whose simple objects
are isomorphic is indecomposable. -/
theorem isIndecomposableAction_of_forall_simple_iso (h0 : ∃ m : M, ¬ IsZero m)
    (hiso : ∀ m n : M, Simple m → Simple n → Nonempty (n ≅ m)) : IsIndecomposableAction C M := by
  refine (TensorCat.isIndecomposableAction_iff_exists_hom_ne_zero k).2 ⟨h0, fun m n _ hn => ?_⟩
  obtain ⟨e⟩ := hiso m n inferInstance hn
  refine ⟨𝟙_ C, e.hom ≫ (λₗ[C] m).inv, fun hf => ?_⟩
  exact Simple.not_isZero n (isZero_of_iso_hom_eq_zero (e ≪≫ (λₗ[C] m).symm) hf).1

end Indecomposable

section Link

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C] {M : Type u₂} [Category.{v₂} M] [Abelian M]
  [Linear k M] [MonoidalLeftAction C M] [IsModuleCategory k C M] [IsSemisimple M]

include k in
/-- Link. For a semisimple module category over a multitensor category, being indecomposable
is the condition `MonoidalLeftAction.IsIndecomposable`: there is a simple object, and any two
simple objects `m`, `n` have a non-zero morphism `X ⊙ₗ m ⟶ n` for some object `X`. -/
theorem isIndecomposableAction_iff_isIndecomposable :
    IsIndecomposableAction C M ↔
      CategoryTheory.MonoidalCategory.MonoidalLeftAction.IsIndecomposable C M := by
  rw [TensorCat.isIndecomposableAction_iff_exists_hom_ne_zero k]
  have := IsLocallyFinite.hasKernels k M
  have hsymm : ∀ {A B : M} {f : A ⟶ B}, f ≠ 0 → ∃ g : B ⟶ A, g ≠ 0 := fun hf =>
    IsSemisimpleObject.exists_ne_zero_symm (exists_bicone_simple k _) (exists_bicone_simple k _)
      hf
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    obtain ⟨s, hs, -⟩ := (IsSemisimple.isSemisimpleObject x).exists_simple_retract hx
    refine ⟨⟨s, hs⟩, fun m n hm hn => ?_⟩
    obtain ⟨X, f, hf⟩ := h m n hm hn
    obtain ⟨g, hg⟩ := hsymm hf
    exact ⟨X, g, hg⟩
  · rintro ⟨⟨s, hs⟩, h⟩
    refine ⟨⟨s, Simple.not_isZero s⟩, fun m n hm hn => ?_⟩
    obtain ⟨X, f, hf⟩ := h m n hm hn
    obtain ⟨g, hg⟩ := hsymm hf
    exact ⟨X, g, hg⟩

end Link

/-! ### Normalised Frobenius–Perron dimensions -/

section Dimension

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- Example. On the regular module category of a fusion category the Frobenius–Perron
dimension of objects is a normalised Frobenius–Perron dimension. -/
theorem isNormalizedFPdim_regular : IsNormalizedFPdim k C C (FPdim : C → ℝ) :=
  TensorCat.isNormalizedFPdim_regular k C

variable {k C}

/-- Value. On the regular module category the normalised Frobenius–Perron dimension is the
Frobenius–Perron dimension of objects, and no other function. -/
theorem eq_FPdim_of_isNormalizedFPdim_regular {d : C → ℝ} (h : IsNormalizedFPdim k C C d)
    (X : C) : d X = FPdim X :=
  h.eq_FPdim_regular X

/-- Value. On the regular module category the unit object has normalised dimension `1`. -/
theorem eq_one_of_isNormalizedFPdim_regular {d : C → ℝ} (h : IsNormalizedFPdim k C C d) :
    d (𝟙_ C) = 1 := by
  rw [h.eq_FPdim_regular, FPdim_unit k]

variable (k C)

/-- Non-example. Twice the Frobenius–Perron dimension is not normalised: the squares of its
values at the simple objects add up to `4 * FPdim(C)`. -/
theorem not_isNormalizedFPdim_two_mul_FPdim :
    ¬ IsNormalizedFPdim k C C fun X => 2 * FPdim X := fun h => by
  have h1 := h.eq_FPdim_regular (𝟙_ C)
  rw [FPdim_unit k] at h1
  norm_num at h1

/-- Non-example. The negative of the Frobenius–Perron dimension satisfies additivity, the
action rule and the normalisation, but is not positive on simple objects. -/
theorem not_isNormalizedFPdim_neg_FPdim : ¬ IsNormalizedFPdim k C C fun X => -FPdim X :=
  fun h => by
    have h1 := h.pos (𝟙_ C) (IsFusion.simple_unit k C)
    rw [FPdim_unit k] at h1
    norm_num at h1

/-- Non-example. A constant function is not a normalised Frobenius–Perron dimension: it does
not vanish at a zero object. -/
theorem not_isNormalizedFPdim_const_one : ¬ IsNormalizedFPdim k C C fun _ => 1 := fun h => by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have h1 := h.of_isZero (isZero_zero C)
  norm_num at h1

variable {k C} {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [IsModuleCategory k C M] [IsSemisimple M]

omit [Linear k M] [IsModuleCategory k C M] [IsSemisimple M] in
/-- Property. A normalised Frobenius–Perron dimension has the same value at isomorphic objects
and vanishes at zero objects. -/
theorem eq_of_iso_and_of_isZero {d : M → ℝ} (h : IsNormalizedFPdim k C M d) :
    (∀ m n : M, Nonempty (m ≅ n) → d n = d m) ∧ ∀ m : M, IsZero m → d m = 0 :=
  ⟨fun _ _ ⟨e⟩ => h.eq_of_iso e, fun _ hm => h.of_isZero hm⟩

omit [Linear k M] [IsModuleCategory k C M] [IsSemisimple M] in
/-- Property. A normalised Frobenius–Perron dimension is additive on binary direct sums. -/
theorem add_binaryBicone {d : M → ℝ} (h : IsNormalizedFPdim k C M d) {p q : M}
    (b : BinaryBicone p q) (hb : b.IsBilimit) : d b.pt = d p + d q :=
  h.add_binaryBicone b hb

/-- Property. A normalised Frobenius–Perron dimension is not negative, and the dimension of a
simple object is at most that of any object to which it has a non-zero morphism. -/
theorem nonneg_and_le_of_hom_ne_zero {d : M → ℝ} (h : IsNormalizedFPdim k C M d) :
    (∀ m : M, 0 ≤ d m) ∧ ∀ (s y : M) [Simple s] (f : s ⟶ y), f ≠ 0 → d s ≤ d y :=
  ⟨fun m => h.nonneg k m, fun _ _ _ f hf => h.le_of_hom_ne_zero k f hf⟩

omit [Linear k M] [IsModuleCategory k C M] [IsSemisimple M] in
/-- Non-example. On a module category with infinitely many classes of simple objects no
function is a normalised Frobenius–Perron dimension: the squares of its values would have the
sum `0`, and `FPdim(C)` is positive. -/
theorem not_isNormalizedFPdim_of_infinite [Infinite (SimpleClass M)] (d : M → ℝ) :
    ¬ IsNormalizedFPdim k C M d := fun h => by
  have hsupp : (Function.support fun a : SimpleClass M => d a.out ^ 2) = Set.univ :=
    Set.eq_univ_of_forall fun a => (pow_pos (h.pos a.out inferInstance) 2).ne'
  have h0 : ∑ᶠ a : SimpleClass M, d a.out ^ 2 = 0 :=
    finsum_of_infinite_support (by rw [hsupp]; exact Set.infinite_univ)
  exact (FPdimCat_pos k C).ne' (by rw [← h.sum_sq, h0])

variable [Finite (SimpleClass M)]

/-- Uniqueness. On an indecomposable semisimple module category with finitely many classes
of simple objects there is at most one normalised Frobenius–Perron dimension. -/
theorem isNormalizedFPdim_unique (hM : IsIndecomposableAction C M) {d d' : M → ℝ}
    (h : IsNormalizedFPdim k C M d) (h' : IsNormalizedFPdim k C M d') : d = d' :=
  funext fun m => h.eq_of_isIndecomposableAction hM h' m

/-- Value. Over a pointed fusion category with `N` classes of simple objects, the simple
objects of an indecomposable module category with `r` classes of simple objects all have
normalised dimension `√(N / r)`: `r * (d m) ^ 2 = N`. -/
theorem card_mul_sq_eq_rank (hC : IsPointed C) (hM : IsIndecomposableAction C M) {d : M → ℝ}
    (h : IsNormalizedFPdim k C M d) (m : M) [Simple m] :
    (Nat.card (SimpleClass M) : ℝ) * d m ^ 2 = rank C := by
  classical
  have := Fintype.ofFinite (SimpleClass M)
  rw [← (isPointed_iff_FPdimCat_eq_rank k).1 hC, ← h.sum_sq_eq, Nat.card_eq_fintype_card]
  have hconst : ∀ a ∈ (Finset.univ : Finset (SimpleClass M)), d a.out ^ 2 = d m ^ 2 :=
    fun a _ => by rw [h.eq_of_simple_of_isPointed hC hM a.out m]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Dimension

/-! ### The strong Frobenius property -/

section Strong

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- Example. Every pointed fusion category has the strong Frobenius property. -/
theorem hasStrongFrobeniusProperty_of_isPointed (hC : IsPointed C) :
    HasStrongFrobeniusProperty.{w, v₁, u₁} k C :=
  TensorCat.hasStrongFrobeniusProperty_of_isPointed k C hC

/-- Example. Finite-dimensional vector spaces over an algebraically closed field have the
strong Frobenius property. -/
theorem hasStrongFrobeniusProperty_fgModuleCat (k : Type w) [Field k] [IsAlgClosed k] :
    HasStrongFrobeniusProperty.{w, w, w + 1} k (FGModuleCat.{w} k) :=
  TensorCat.hasStrongFrobeniusProperty_of_isPointed k _
    ((isPointed_iff_FPdimCat_eq_rank k).2 (by
      rw [FPdimCat_fgModuleCat, rank_fgModuleCat, Nat.cast_one]))

/-- Example. The graded vector spaces `Vec_G^ω` of a finite group `G` with a 3-cocycle `ω`
have the strong Frobenius property. -/
theorem hasStrongFrobeniusProperty_vecG (k : Type w) [Field k] [IsAlgClosed k] {G : Type v₁}
    [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    HasStrongFrobeniusProperty.{w} k (VecG k ω) :=
  TensorCat.hasStrongFrobeniusProperty_of_isPointed k _ (VecG.isPointed k ω)

variable {C}

/-- Characterisation. In the definition, the indecomposable module categories are those that
are not zero and in which any two simple objects `m`, `n` are connected by the action, some
`X ⊙ₗ m` receiving a non-zero morphism from `n`: the strong Frobenius property is the
integrality of the quotients for these module categories. -/
theorem hasStrongFrobeniusProperty_iff_forall_connected :
    HasStrongFrobeniusProperty.{w, v₁, u₁} k C ↔
      ∀ (M : Type u₁) [Category.{v₁} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
        [IsModuleCategory k C M] [IsSemisimple M] [Finite (SimpleClass M)],
        (∃ m : M, ¬ IsZero m) →
        (∀ m n : M, Simple m → Simple n → ∃ (X : C) (f : n ⟶ X ⊙ₗ m), f ≠ 0) →
        ∀ d : M → ℝ, IsNormalizedFPdim k C M d →
          ∀ m : M, Simple m → _root_.IsIntegral ℤ (FPdimCat k C / d m) := by
  constructor
  · intro h M _ _ _ _ _ _ _ h0 hconn d hd m hm
    exact h M ((TensorCat.isIndecomposableAction_iff_exists_hom_ne_zero k).2 ⟨h0, hconn⟩) d hd
      m hm
  · intro h M _ _ _ _ _ _ _ hM d hd m hm
    obtain ⟨h0, hconn⟩ := (TensorCat.isIndecomposableAction_iff_exists_hom_ne_zero k).1 hM
    exact h M h0 hconn d hd m hm

/-- Example, with the values of the definition. A pointed fusion category with `N` classes of
simple objects has the strong Frobenius property, and in the definition every simple object
of an indecomposable module category with `r` classes of simple objects has normalised
dimension `√(N / r)`: `r * (d m) ^ 2 = N`, so that the quotient is `√(N * r)`. -/
theorem hasStrongFrobeniusProperty_and_card_mul_sq_of_isPointed (hC : IsPointed C) :
    HasStrongFrobeniusProperty.{w, v₁, u₁} k C ∧
      ∀ (M : Type u₁) [Category.{v₁} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
        [IsModuleCategory k C M] [IsSemisimple M] [Finite (SimpleClass M)],
        IsIndecomposableAction C M → ∀ d : M → ℝ, IsNormalizedFPdim k C M d →
          ∀ m : M, Simple m → (Nat.card (SimpleClass M) : ℝ) * d m ^ 2 = rank C :=
  ⟨TensorCat.hasStrongFrobeniusProperty_of_isPointed k C hC,
    fun M _ _ _ _ _ _ _ hM d hd m hm => by
      have := hm
      exact card_mul_sq_eq_rank hC hM hd m⟩

/-- Property (the module category `M = C`). The strong Frobenius property gives the Frobenius
property: for every simple object `X` of `C` the quotient `FPdim(C) / FPdim(X)` is an
algebraic integer. -/
theorem isIntegral_FPdimCat_div_FPdim (h : HasStrongFrobeniusProperty.{w, v₁, u₁} k C)
    (X : C) (hX : Simple X) : _root_.IsIntegral ℤ (FPdimCat k C / FPdim X) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  exact h C (TensorCat.isIndecomposableAction_regular k C) FPdim
    (TensorCat.isNormalizedFPdim_regular k C) X hX

/-- Property. In the definition the function `d` is determined by the module category: two
normalised Frobenius–Perron dimensions on an indecomposable module category are equal. So, for
a fusion category with the strong Frobenius property, a simple object `m` of an indecomposable
module category has one quotient `FPdim(C) / FPdim(m)`, and it is an algebraic integer. -/
theorem eq_and_isIntegral_of_hasStrongFrobeniusProperty
    (h : HasStrongFrobeniusProperty.{w, v₁, u₁} k C) {M : Type u₁} [Category.{v₁} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [IsModuleCategory k C M]
    [IsSemisimple M] [Finite (SimpleClass M)] (hM : IsIndecomposableAction C M) {d d' : M → ℝ}
    (hd : IsNormalizedFPdim k C M d) (hd' : IsNormalizedFPdim k C M d') (m : M) (hm : Simple m) :
    d m = d' m ∧ _root_.IsIntegral ℤ (FPdimCat k C / d m) :=
  ⟨hd.eq_of_isIndecomposableAction hM hd' m, h M hM d hd m hm⟩

/-- Property. When the dimensions are integers the strong Frobenius property gives
divisibility: if `FPdim(C) = n` and a simple object has `FPdim(X) = d ≠ 0`, then `d ∣ n`. -/
theorem dvd_of_hasStrongFrobeniusProperty (h : HasStrongFrobeniusProperty.{w, v₁, u₁} k C)
    {n d : ℤ} (hn : FPdimCat k C = n) (X : C) (hX : Simple X) (hd : FPdim X = d) (hd0 : d ≠ 0) :
    d ∣ n := by
  have h1 := isIntegral_FPdimCat_div_FPdim k h X hX
  rw [hn, hd] at h1
  exact dvd_of_isIntegral_intCast_div hd0 h1

/-- Non-instance, conditionally. A fusion category of Frobenius–Perron dimension `5` with a
simple object of dimension `2` does not have the strong Frobenius property, since `5 / 2` is
not an algebraic integer. -/
theorem not_hasStrongFrobeniusProperty_of_five_of_two (h5 : FPdimCat k C = 5) (X : C)
    (hX : Simple X) (h2 : FPdim X = 2) : ¬ HasStrongFrobeniusProperty.{w, v₁, u₁} k C :=
  fun h => by
    have := dvd_of_hasStrongFrobeniusProperty k h (n := 5) (d := 2) (by simpa using h5) X hX
      (by simpa using h2) (by norm_num)
    omega

end Strong

/-! ### Vector spaces as a module category over graded vector spaces -/

section Fibre

variable (k : Type w) [Field k] [IsAlgClosed k] (G : Type v₁) [Group G] [Finite G]

attribute [local instance] VecG.forgetAction VecG.isModuleCategory_forgetAction
  fgModuleCat_isSemisimple

omit [IsAlgClosed k] [Finite G] in
/-- Example. Finite-dimensional vector spaces, with the graded vector spaces of a group acting
through the forgetful functor, are an indecomposable module category: there is one class of
simple objects. -/
theorem isIndecomposableAction_forgetAction :
    IsIndecomposableAction (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
      (FGModuleCat.{w} k) :=
  ⟨⟨𝟙_ _, Simple.not_isZero _⟩, fun P Q hP hQ hdec hPQ hQP =>
    isZero_or_isZero_of_exists_hom_ne_zero (VecG.exists_hom_ne_zero_forgetAction k G) P Q hP hQ
      hdec hPQ hQP⟩

/-- Example. On vector spaces as a module category over the graded vector spaces of a finite
group `G`, the dimension times `√|G|` is a normalised Frobenius–Perron dimension: the only
simple object, a line, has dimension `√|G|`, whose square is `FPdim(Vec_G) = |G|`. -/
theorem isNormalizedFPdim_forgetAction :
    IsNormalizedFPdim k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{w} k)
      fun V => √(Nat.card G) * Module.finrank k V :=
  ⟨fun m hm => mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 Nat.card_pos))
      (finrank_pos_of_simple_fgModuleCat k m hm),
    fun _ _ b hb => mul_finrank_bicone_fgModuleCat k _ b hb,
    fun X m => VecG.mul_finrank_forgetAction k G _ X m, by
      rw [finsum_simpleClass_fgModuleCat_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        VecG.FPdimCat_eq]⟩

/-- Value. On vector spaces as a module category over the graded vector spaces of a finite
group `G`, the normalised Frobenius–Perron dimension of a vector space is its dimension times
`√|G|`, and no other function is one. -/
theorem eq_sqrt_mul_finrank_of_isNormalizedFPdim_forgetAction (d : FGModuleCat.{w} k → ℝ)
    (h : IsNormalizedFPdim k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
      (FGModuleCat.{w} k) d) (V : FGModuleCat.{w} k) :
    d V = √(Nat.card G) * Module.finrank k V := by
  have hfin : Finite (SimpleClass (FGModuleCat.{w} k)) :=
    Nat.finite_of_card_ne_zero (by rw [← rank, rank_fgModuleCat]; exact one_ne_zero)
  exact h.eq_of_isIndecomposableAction (isIndecomposableAction_forgetAction k G)
    (isNormalizedFPdim_forgetAction k G) V

/-- Value. For vector spaces as a module category over the graded vector spaces of a finite
group `G`, the quotient of `FPdim(Vec_G) = |G|` by the normalised dimension `√|G|` of the
simple object is `√|G|`. -/
theorem FPdimCat_div_unit_forgetAction (d : FGModuleCat.{w} k → ℝ)
    (h : IsNormalizedFPdim k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
      (FGModuleCat.{w} k) d) :
    FPdimCat k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) / d (𝟙_ (FGModuleCat.{w} k)) =
      √(Nat.card G) := by
  have := fgModuleCat_simple_unit k
  rw [eq_sqrt_mul_finrank_of_isNormalizedFPdim_forgetAction k G d h, VecG.FPdimCat_eq,
    fgModuleCat_finrank_eq_one_of_simple (𝟙_ (FGModuleCat.{w} k)), Nat.cast_one, mul_one]
  exact Real.div_sqrt

end Fibre

/-! ### Complex vector spaces and `ℤ/2`-graded complex vector spaces -/

section Complex

/-- Example. Finite-dimensional complex vector spaces, acting on themselves, are an
indecomposable module category. -/
theorem isIndecomposableAction_vec_complex :
    IsIndecomposableAction (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) :=
  TensorCat.isIndecomposableAction_regular ℂ _

/-- Non-example. The zero module category over complex vector spaces is not indecomposable. -/
theorem not_isIndecomposableAction_zeroCat_complex :
    ¬ IsIndecomposableAction (FGModuleCat.{0} ℂ) ZeroCat.{0, 0} :=
  not_isIndecomposableAction_zeroCat _

/-- Example. On complex vector spaces acting on themselves, the Frobenius–Perron dimension of
objects is a normalised Frobenius–Perron dimension. -/
theorem isNormalizedFPdim_vec_complex :
    IsNormalizedFPdim ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) FPdim :=
  TensorCat.isNormalizedFPdim_regular ℂ _

/-- Value. On complex vector spaces acting on themselves, the normalised Frobenius–Perron
dimension of a vector space is its dimension. -/
theorem eq_finrank_of_isNormalizedFPdim_vec_complex (d : FGModuleCat.{0} ℂ → ℝ)
    (h : IsNormalizedFPdim ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) d) (V : FGModuleCat.{0} ℂ) :
    d V = Module.finrank ℂ V := by
  rw [h.eq_FPdim_regular, FPdim_fgModuleCat]

/-- Example. Finite-dimensional complex vector spaces have the strong Frobenius property. -/
theorem hasStrongFrobeniusProperty_vec_complex :
    HasStrongFrobeniusProperty.{0, 0, 1} ℂ (FGModuleCat.{0} ℂ) :=
  hasStrongFrobeniusProperty_fgModuleCat ℂ

/-- Example. The `ℤ/2`-graded complex vector spaces have the strong Frobenius property. -/
theorem hasStrongFrobeniusProperty_vecG_two_complex :
    HasStrongFrobeniusProperty.{0, 0, 1} ℂ
      (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) :=
  hasStrongFrobeniusProperty_vecG ℂ 1

/-- Value. For the `ℤ/2`-graded complex vector spaces acting on themselves, the quotient of
the dimension `2` of the category by the normalised dimension `1` of the unit object is `2`. -/
theorem FPdimCat_div_unit_vecG_two_complex
    (d : VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) → ℝ)
    (h : IsNormalizedFPdim ℂ
      (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) d) :
    FPdimCat ℂ (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) /
      d (𝟙_ (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) = 2 := by
  rw [h.eq_FPdim_regular, FPdim_unit ℂ, VecG.FPdimCat_eq, Nat.card_eq_fintype_card]
  norm_num [Fintype.card_multiplicative, ZMod.card]

/-- Example, with the data that the definition uses for it. Complex vector spaces have the
strong Frobenius property. One of the module categories that the definition ranges over is
the regular one: it is indecomposable, while the zero module category is not; the
Frobenius–Perron dimension of objects is a normalised Frobenius–Perron dimension on it, and
every normalised Frobenius–Perron dimension takes a vector space to its dimension. -/
theorem hasStrongFrobeniusProperty_vec_complex_data :
    HasStrongFrobeniusProperty.{0, 0, 1} ℂ (FGModuleCat.{0} ℂ) ∧
      IsIndecomposableAction (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) ∧
      ¬ IsIndecomposableAction (FGModuleCat.{0} ℂ) ZeroCat.{0, 0} ∧
      IsNormalizedFPdim ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) FPdim ∧
      ∀ d : FGModuleCat.{0} ℂ → ℝ,
        IsNormalizedFPdim ℂ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) d →
          ∀ V : FGModuleCat.{0} ℂ, d V = Module.finrank ℂ V :=
  ⟨hasStrongFrobeniusProperty_vec_complex, isIndecomposableAction_vec_complex,
    not_isIndecomposableAction_zeroCat_complex, isNormalizedFPdim_vec_complex,
    eq_finrank_of_isNormalizedFPdim_vec_complex⟩

section Fibre

attribute [local instance] VecG.forgetAction

/-- Example. On complex vector spaces as a module category over the `ℤ/2`-graded complex vector
spaces, the dimension times `√2` is a normalised Frobenius–Perron dimension. -/
theorem isNormalizedFPdim_forgetAction_two_complex :
    IsNormalizedFPdim ℂ (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (FGModuleCat.{0} ℂ) fun V => √2 * Module.finrank ℂ V := by
  have h := isNormalizedFPdim_forgetAction ℂ (Multiplicative (ZMod 2))
  have h2 : ((Nat.card (Multiplicative (ZMod 2)) : ℕ) : ℝ) = 2 := by
    rw [Nat.card_eq_fintype_card]
    norm_num [Fintype.card_multiplicative, ZMod.card]
  rwa [h2] at h

/-- Value. For complex vector spaces as a module category over the `ℤ/2`-graded complex vector
spaces, the quotient of the dimension `2` of the acting category by the normalised dimension
`√2` of the line is `√2`: an algebraic integer that is not an integer. -/
theorem FPdimCat_div_unit_forgetAction_two_complex (d : FGModuleCat.{0} ℂ → ℝ)
    (h : IsNormalizedFPdim ℂ
      (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      (FGModuleCat.{0} ℂ) d) :
    FPdimCat ℂ (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) /
      d (𝟙_ (FGModuleCat.{0} ℂ)) = √2 ∧ ¬ ∃ n : ℤ, √2 = n := by
  refine ⟨?_, fun ⟨n, hn⟩ => ?_⟩
  · rw [FPdimCat_div_unit_forgetAction ℂ (Multiplicative (ZMod 2)) d h, Nat.card_eq_fintype_card]
    norm_num [Fintype.card_multiplicative, ZMod.card]
  · exact irrational_sqrt_two.ne_int n hn

/-- Example, with the data that the definition uses for it. The `ℤ/2`-graded complex vector
spaces have the strong Frobenius property. One of the module categories that the definition
ranges over is that of complex vector spaces, with the action through the forgetful functor:
it is indecomposable, the dimension times `√2` is a normalised Frobenius–Perron dimension on
it, and for every normalised Frobenius–Perron dimension the quotient of the definition is
`2 / √2 = √2` at the line. -/
theorem hasStrongFrobeniusProperty_vecG_two_complex_data :
    HasStrongFrobeniusProperty.{0, 0, 1} ℂ
        (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) ∧
      IsIndecomposableAction
        (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
        (FGModuleCat.{0} ℂ) ∧
      IsNormalizedFPdim ℂ
        (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
        (FGModuleCat.{0} ℂ) (fun V => √2 * Module.finrank ℂ V) ∧
      ∀ d : FGModuleCat.{0} ℂ → ℝ, IsNormalizedFPdim ℂ
          (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
          (FGModuleCat.{0} ℂ) d →
        FPdimCat ℂ (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) /
          d (𝟙_ (FGModuleCat.{0} ℂ)) = √2 :=
  ⟨hasStrongFrobeniusProperty_vecG_two_complex,
    isIndecomposableAction_forgetAction ℂ (Multiplicative (ZMod 2)),
    isNormalizedFPdim_forgetAction_two_complex,
    fun d h => (FPdimCat_div_unit_forgetAction_two_complex d h).1⟩

end Fibre

end Complex

end StrongFrobeniusSanity

end TensorCat
