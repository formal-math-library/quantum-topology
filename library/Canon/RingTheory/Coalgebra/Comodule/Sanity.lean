import Canon.RingTheory.Coalgebra.Comodule
import Canon.Comodule.Basic
import Canon.Lemmas.Hopf.Sweedler
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for comodules over a coalgebra

For `LeftComodule` and `RightComodule`:

* the coaction of a comodule is injective, and a comodule over the ground semiring itself has
  the coaction `m ↦ 1 ⊗ m`, respectively `m ↦ m ⊗ 1`;
* given coassociativity, a linear map `M → M ⊗ C` (or `M → C ⊗ M`) is counital as soon as it
  is injective;
* on the ground semiring `R` as a module, `r ↦ r ⊗ c` (or `r ↦ c ⊗ r`) is a coaction exactly
  when `c` is group-like; for a group-like `g` and any module, `m ↦ m ⊗ g` is a coaction;
* the group algebra `ℚ[ℤ/2]` is a left and a right comodule over itself with `g ↦ g ⊗ g`, and
  `ℚ × ℚ` is a right comodule over it with `m ↦ m ⊗ t`, `t` the generator;
* over `ℚ[ℤ/2]`, neither `r ↦ r ⊗ 0`, which is not counital, nor `r ↦ r ⊗ (1 + t)/2`, which is
  counital and not coassociative, is a coaction on `ℚ`;
* one module can carry several coactions: `m ↦ m ⊗ t` and `m ↦ m ⊗ 1` differ on `ℚ × ℚ`;
* over a field, the right comodule structures on a vector space are the comodules `Comod` with
  that underlying space;
* the matrix elements of the regular comodule of `ℚ[ℤ/2]`;
* in the regular left comodule of Sweedler's algebra `x` coacts to `x ⊗ g + 1 ⊗ x`, the first
  factor being the coefficient.
-/

namespace ComoduleSanity

open Coalgebra TensorProduct

section General

variable {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M]

/-- The coaction of a left comodule is injective: the counit recovers the vector. -/
theorem leftComodule_coact_injective (P : LeftComodule R C M) : Function.Injective P.coact :=
  Function.LeftInverse.injective (g := TensorProduct.lid R M ∘ₗ (counit (R := R) (A := C)).rTensor M)
    fun m => LinearMap.congr_fun P.counit_coact m

/-- The coaction of a right comodule is injective: the counit recovers the vector. -/
theorem rightComodule_coact_injective (P : RightComodule R C M) : Function.Injective P.coact :=
  Function.LeftInverse.injective (g := TensorProduct.rid R M ∘ₗ (counit (R := R) (A := C)).lTensor M)
    fun m => LinearMap.congr_fun P.coact_counit m

/-- A left comodule over the ground semiring, a coalgebra over itself, has the coaction
`m ↦ 1 ⊗ m`. -/
theorem leftComodule_ground_coact (P : LeftComodule R R M) (m : M) :
    P.coact m = (1 : R) ⊗ₜ[R] m := by
  have h := LinearMap.congr_fun P.counit_coact m
  have h2 : (counit (R := R) (A := R)).rTensor M = LinearMap.id := by
    ext x
    simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h2, LinearMap.id_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe] at h
  rw [← (TensorProduct.lid R M).symm_apply_apply (P.coact m), h, TensorProduct.lid_symm_apply]

/-- A right comodule over the ground semiring, a coalgebra over itself, has the coaction
`m ↦ m ⊗ 1`. -/
theorem rightComodule_ground_coact (P : RightComodule R R M) (m : M) :
    P.coact m = m ⊗ₜ[R] (1 : R) := by
  have h := LinearMap.congr_fun P.coact_counit m
  have h2 : (counit (R := R) (A := R)).lTensor M = LinearMap.id := by
    ext x
    simp
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h2, LinearMap.id_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe] at h
  rw [← (TensorProduct.rid R M).symm_apply_apply (P.coact m), h, TensorProduct.rid_symm_apply]

/-- For a group-like element `g`, the map `m ↦ g ⊗ m` is a left comodule structure on any
module. -/
def leftOfGroupLike {g : C} (hg : IsGroupLikeElem R g) : LeftComodule R C M where
  coact := TensorProduct.mk R C M g
  coassoc := by
    ext m
    simp [hg.comul_eq_tmul_self]
  counit_coact := by
    ext m
    simp [hg.counit_eq_one]

/-- For a group-like element `g`, the map `m ↦ m ⊗ g` is a right comodule structure on any
module. -/
def rightOfGroupLike {g : C} (hg : IsGroupLikeElem R g) : RightComodule R C M where
  coact := (TensorProduct.mk R M C).flip g
  coassoc := by
    ext m
    simp [hg.comul_eq_tmul_self]
  coact_counit := by
    ext m
    simp [hg.counit_eq_one]

/-- On the ground semiring as a module, `r ↦ c ⊗ r` is the coaction of a left comodule exactly
when `c` is group-like. -/
theorem exists_leftComodule_tmul_iff (c : C) :
    (∃ P : LeftComodule R C R, ∀ r, P.coact r = c ⊗ₜ[R] r) ↔ IsGroupLikeElem R c := by
  constructor
  · rintro ⟨P, h⟩
    constructor
    · have h1 := LinearMap.congr_fun P.counit_coact 1
      simpa [h] using h1
    · have h1 := congrArg (fun f => TensorProduct.rid R _
        ((TensorProduct.assoc R C C R).symm (f 1))) P.coassoc
      simpa [h] using h1
  · intro hg
    exact ⟨leftOfGroupLike hg, fun r => rfl⟩

/-- On the ground semiring as a module, `r ↦ r ⊗ c` is the coaction of a right comodule exactly
when `c` is group-like. -/
theorem exists_rightComodule_tmul_iff (c : C) :
    (∃ P : RightComodule R C R, ∀ r, P.coact r = r ⊗ₜ[R] c) ↔ IsGroupLikeElem R c := by
  constructor
  · rintro ⟨P, h⟩
    constructor
    · have h1 := LinearMap.congr_fun P.coact_counit 1
      simpa [h] using h1
    · have h1 := congrArg (fun f => TensorProduct.lid R _ (f 1)) P.coassoc
      simpa [h] using h1.symm
  · intro hg
    exact ⟨rightOfGroupLike hg, fun r => rfl⟩

/-- Given coassociativity, an injective linear map `M → C ⊗ M` is counital, hence a left
comodule structure. -/
theorem leftComodule_counit_of_injective (π : M →ₗ[R] C ⊗[R] M)
    (hassoc : TensorProduct.assoc R C C M ∘ₗ (comul (R := R) (A := C)).rTensor M ∘ₗ π =
      π.lTensor C ∘ₗ π)
    (hinj : Function.Injective π) :
    TensorProduct.lid R M ∘ₗ (counit (R := R) (A := C)).rTensor M ∘ₗ π = LinearMap.id := by
  have key1 : ∀ x : C ⊗[R] M, TensorProduct.lid R (C ⊗[R] M)
      ((counit (R := R) (A := C)).rTensor (C ⊗[R] M) (π.lTensor C x)) =
        π (TensorProduct.lid R M ((counit (R := R) (A := C)).rTensor M x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c m => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have key3 : ∀ (y : C ⊗[R] C) (m : M), TensorProduct.lid R (C ⊗[R] M)
      ((counit (R := R) (A := C)).rTensor (C ⊗[R] M)
        (TensorProduct.assoc R C C M (y ⊗ₜ[R] m))) =
        TensorProduct.lid R C ((counit (R := R) (A := C)).rTensor C y) ⊗ₜ[R] m := by
    intro y m
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [smul_tmul']
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  have key2 : ∀ x : C ⊗[R] M, TensorProduct.lid R (C ⊗[R] M)
      ((counit (R := R) (A := C)).rTensor (C ⊗[R] M)
        (TensorProduct.assoc R C C M ((comul (R := R) (A := C)).rTensor M x))) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c m => simp [key3]
    | add x y hx hy => simp only [map_add, hx, hy]
  ext m
  apply hinj
  have h := LinearMap.congr_fun hassoc m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ← key1, ← h, key2,
    LinearMap.id_apply]

/-- Given coassociativity, an injective linear map `M → M ⊗ C` is counital, hence a right
comodule structure. -/
theorem rightComodule_counit_of_injective (π : M →ₗ[R] M ⊗[R] C)
    (hassoc : TensorProduct.assoc R M C C ∘ₗ π.rTensor C ∘ₗ π =
      (comul (R := R) (A := C)).lTensor M ∘ₗ π)
    (hinj : Function.Injective π) :
    TensorProduct.rid R M ∘ₗ (counit (R := R) (A := C)).lTensor M ∘ₗ π = LinearMap.id := by
  have key1 : ∀ x : M ⊗[R] C, TensorProduct.rid R (M ⊗[R] C)
      ((counit (R := R) (A := C)).lTensor (M ⊗[R] C) (π.rTensor C x)) =
        π (TensorProduct.rid R M ((counit (R := R) (A := C)).lTensor M x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m c => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have key3 : ∀ (m : M) (y : C ⊗[R] C), TensorProduct.rid R (M ⊗[R] C)
      ((counit (R := R) (A := C)).lTensor (M ⊗[R] C)
        ((TensorProduct.assoc R M C C).symm (m ⊗ₜ[R] y))) =
        m ⊗ₜ[R] TensorProduct.rid R C ((counit (R := R) (A := C)).lTensor C y) := by
    intro m y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  have key2 : ∀ x : M ⊗[R] C, TensorProduct.rid R (M ⊗[R] C)
      ((counit (R := R) (A := C)).lTensor (M ⊗[R] C)
        ((TensorProduct.assoc R M C C).symm ((comul (R := R) (A := C)).lTensor M x))) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m c => simp [key3]
    | add x y hx hy => simp only [map_add, hx, hy]
  ext m
  apply hinj
  have h := LinearMap.congr_fun hassoc m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ← key1,
    ← (TensorProduct.assoc R M C C).symm_apply_apply (π.rTensor C (π m)), h, key2,
    LinearMap.id_apply]

end General

section GroupAlgebra

/-- The group algebra `ℚ[ℤ/2]` as a left comodule over itself: a group element `g` coacts to
`g ⊗ g`. -/
theorem leftComodule_self_groupAlgebra (g : Multiplicative (ZMod 2)) :
    (LeftComodule.self ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).coact
        (MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) g) =
      MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) g ⊗ₜ[ℚ]
        MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) g :=
  (MonoidAlgebra.isGroupLikeElem_of g).comul_eq_tmul_self

/-- The group algebra `ℚ[ℤ/2]` as a right comodule over itself: a group element `g` coacts to
`g ⊗ g`. -/
theorem rightComodule_self_groupAlgebra (g : Multiplicative (ZMod 2)) :
    (RightComodule.self ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).coact
        (MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) g) =
      MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) g ⊗ₜ[ℚ]
        MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) g :=
  (MonoidAlgebra.isGroupLikeElem_of g).comul_eq_tmul_self

/-- The half sum of the two group elements of `ℚ[ℤ/2]` has counit `1`. -/
theorem counit_average :
    counit (R := ℚ) ((2⁻¹ : ℚ) • ((1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) +
      MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1))) = 1 := by
  rw [map_smul, map_add, MonoidAlgebra.one_def, MonoidAlgebra.of_apply,
    MonoidAlgebra.counit_single, MonoidAlgebra.counit_single]
  norm_num

/-- The half sum of the two group elements of `ℚ[ℤ/2]` is not group-like. -/
theorem not_isGroupLikeElem_average :
    ¬ IsGroupLikeElem ℚ ((2⁻¹ : ℚ) • ((1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) +
      MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1))) := by
  intro h
  rw [MonoidAlgebra.isGroupLikeElem_iff_mem_range_of] at h
  obtain ⟨g, hg⟩ := h
  have h0 := congrArg (fun x => x.coeff 1) hg
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_smul,
    MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.add_apply,
    Finsupp.single_apply, if_neg hne, if_true, smul_eq_mul] at h0
  split_ifs at h0 <;> norm_num at h0

/-- The plane `ℚ × ℚ` is a right comodule over `ℚ[ℤ/2]` with the coaction `m ↦ m ⊗ t`, where
`t` is the generator of `ℤ/2`. -/
theorem exists_rightComodule_prod_generator :
    ∃ P : RightComodule ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) (ℚ × ℚ),
      ∀ m, P.coact m = m ⊗ₜ[ℚ]
        MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) :=
  ⟨rightOfGroupLike (MonoidAlgebra.isGroupLikeElem_of _), fun _ => rfl⟩

/-- A module can carry several comodule structures: on `ℚ × ℚ` the coactions `m ↦ m ⊗ t` and
`m ↦ m ⊗ 1` over `ℚ[ℤ/2]` are different. -/
theorem exists_rightComodule_prod_ne :
    ∃ P Q : RightComodule ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) (ℚ × ℚ),
      P.coact ≠ Q.coact := by
  refine ⟨rightOfGroupLike (MonoidAlgebra.isGroupLikeElem_of (Multiplicative.ofAdd 1)),
    rightOfGroupLike (MonoidAlgebra.isGroupLikeElem_of 1), fun h => ?_⟩
  have h1 := congrArg (fun f => TensorProduct.lid ℚ _
    ((LinearMap.fst ℚ ℚ ℚ).rTensor (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) (f (1, 0)))) h
  have h2 : MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) =
      MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) 1 := by
    simpa [rightOfGroupLike] using h1
  exact absurd (MonoidAlgebra.of_injective h2) (by decide)

/-- The zero map is not a right comodule structure on `ℚ` over `ℚ[ℤ/2]`: it is not counital. -/
theorem not_exists_rightComodule_tmul_zero :
    ¬ ∃ P : RightComodule ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ℚ,
      ∀ r, P.coact r = r ⊗ₜ[ℚ] (0 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := fun h =>
  ((exists_rightComodule_tmul_iff _).1 h).ne_zero rfl

/-- The map `r ↦ r ⊗ (1 + t)/2` is not a right comodule structure on `ℚ` over `ℚ[ℤ/2]`: it is
counital and not coassociative. -/
theorem not_exists_rightComodule_tmul_average :
    ¬ ∃ P : RightComodule ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ℚ,
      ∀ r, P.coact r = r ⊗ₜ[ℚ] ((2⁻¹ : ℚ) • ((1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) +
        MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1))) := fun h =>
  not_isGroupLikeElem_average ((exists_rightComodule_tmul_iff _).1 h)

/-- The zero map is not a left comodule structure on `ℚ` over `ℚ[ℤ/2]`: it is not counital. -/
theorem not_exists_leftComodule_tmul_zero :
    ¬ ∃ P : LeftComodule ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ℚ,
      ∀ r, P.coact r = (0 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ⊗ₜ[ℚ] r := fun h =>
  ((exists_leftComodule_tmul_iff _).1 h).ne_zero rfl

/-- The map `r ↦ (1 + t)/2 ⊗ r` is not a left comodule structure on `ℚ` over `ℚ[ℤ/2]`: it is
counital and not coassociative. -/
theorem not_exists_leftComodule_tmul_average :
    ¬ ∃ P : LeftComodule ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ℚ,
      ∀ r, P.coact r = ((2⁻¹ : ℚ) • ((1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) +
        MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1))) ⊗ₜ[ℚ] r := fun h =>
  not_isGroupLikeElem_average ((exists_leftComodule_tmul_iff _).1 h)

/-- The matrix element of the regular right comodule of `ℚ[ℤ/2]` at a linear form `f` and a
group element `g` is `f g • g`. -/
theorem matrixElement_self_groupAlgebra
    (f : Module.Dual ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) (g : Multiplicative (ZMod 2)) :
    (RightComodule.self ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).matrixElement f
        (MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) g) =
      f (MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) g) •
        MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) g := by
  change TensorProduct.lid ℚ _ (f.rTensor _ (comul (MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) g)))
    = _
  rw [(MonoidAlgebra.isGroupLikeElem_of g).comul_eq_tmul_self, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

end GroupAlgebra

section Sweedler

open Hopf

/-- Value. In the regular left comodule of Sweedler's algebra, which is not cocommutative, the
coefficient of `x ⊗ g` in the coaction of `x` is one: the left factor is the coefficient. -/
theorem leftComodule_self_sweedler :
    TensorProduct.lid ℚ ℚ (TensorProduct.map Sweedler.coeffXLin Sweedler.coeffGLin
      ((LeftComodule.self ℚ (Sweedler ℚ)).coact Sweedler.x)) = 1 := by
  simp [LeftComodule.self]

/-- Value. In the regular right comodule of Sweedler's algebra, which is not cocommutative, the
coefficient of `x ⊗ g` in the coaction of `x` is one: here the right factor is the coefficient. -/
theorem rightComodule_self_sweedler :
    TensorProduct.lid ℚ ℚ (TensorProduct.map Sweedler.coeffXLin Sweedler.coeffGLin
      ((RightComodule.self ℚ (Sweedler ℚ)).coact Sweedler.x)) = 1 := by
  simp [RightComodule.self]

end Sweedler

section Comod

universe u v w

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- A right comodule structure on a vector space over a field gives a comodule in the sense of
`Comod`, with the same space and coaction. -/
def toComod {V : Type w} [AddCommGroup V] [Module k V] (P : RightComodule k A V) :
    Comod.{u, v, w} k A where
  carrier := V
  coact := P.coact
  coassoc := P.coassoc
  counit := by
    ext m
    have h := LinearMap.congr_fun P.coact_counit m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h
    exact ((TensorProduct.rid k V).eq_symm_apply.2 h).trans (TensorProduct.rid_symm_apply m)

/-- A comodule in the sense of `Comod` gives a right comodule structure on its underlying
space, with the same coaction. -/
def ofComod (X : Comod.{u, v, w} k A) : RightComodule k A X where
  coact := X.coact
  coassoc := X.coassoc
  coact_counit := by
    ext m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, X.counit_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, one_smul, LinearMap.id_apply]

/-- Passing from a right comodule structure to `Comod` and back gives the structure again. -/
theorem ofComod_toComod {V : Type w} [AddCommGroup V] [Module k V] (P : RightComodule k A V) :
    ofComod (toComod P) = P :=
  rfl

/-- Passing from a `Comod` to a right comodule structure and back gives the comodule again. -/
theorem toComod_ofComod (X : Comod.{u, v, w} k A) : toComod (ofComod X) = X :=
  rfl

end Comod

end ComoduleSanity
