/-
Tests for the sign representation and the q-antisymmetriser.
-/
import Canon.Hecke.MarkovTrace
import Canon.Homfly.YoungIdempotent
import Canon.Lemmas.Braid.SortBraid
import Canon.Lemmas.Links3.Hecke.AntisymmetriserUnique
import Canon.Published3.Hecke.Antisymmetriser
import Canon.Published3.KazhdanWenzl.HeckeRepresentation.Sanity

/-!
# Tests for the sign representation and the q-antisymmetriser

The antisymmetriser is the idempotent of the sign representation: the generators act on it by `-1`,
it is an idempotent, and it fixes every element on which the generators act by `-1`. On the tensor
powers of an object of a braided category it acts as the antisymmetriser of the braiding.
-/

namespace Published3.HeckeAntisymmetriserSanity

open Published3.Hecke HeckeAlgebraB Garside.Perm Published2.HeckeA

/-- The generators go to `-1` in the sign representation. -/
theorem signRep_T {R : Type*} [CommRing R] (q : R) {n : ℕ} (i : Fin (n - 1)) :
    signRep q n (T (q - 1) q i) = -1 :=
  lift_T _ _ _ _ _ _ i

variable {k : Type*} [Field k] (q : kˣ)

/-- The antisymmetriser is the sum of the elements `(-q) ^ (-ℓ(π)) g_π` over the permutations,
divided by the quantum factorial. -/
theorem antisymmetriser_eq (n : ℕ) : antisymmetriser q n = (qFactorial q⁻¹ n)⁻¹ •
    ∑ π, (-(q : k)) ^ (-(invCount π : ℤ)) • standardBasis ((q : k) - 1) (q : k) n π := by
  simp only [antisymmetriser_eq_sum, zpow_neg, zpow_natCast, ← inv_pow, inv_neg]

/-- On one strand the antisymmetriser is `1`. -/
theorem antisymmetriser_one : antisymmetriser q 1 = 1 := by
  rw [antisymmetriser_eq_sum, Fintype.sum_unique,
    Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1, standardBasis_one, invCount_one]
  simp [qFactorial, qInt]

/-- On two strands the antisymmetriser is the idempotent `(q - g) / (1 + q)`. -/
theorem antisymmetriser_two (hq : 1 + (q : k) ≠ 0) : antisymmetriser q 2 = idem (q : k) 0 := by
  have h₁ : qFactorial q⁻¹ 2 = 1 + (q : k)⁻¹ := by
    simp [qFactorial, qInt, Finset.prod_range_succ, Finset.sum_range_succ]
  have h₂ : invCount (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) = 1 := by decide
  have h₃ : standardBasis ((q : k) - 1) (q : k) 2 (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) =
      T (n := 2) _ _ 0 := standardBasis_adjSwap _ _ (m := 1) 0
  have hq₀ : (q : k) ≠ 0 := q.ne_zero
  have hq₁ : (q : k) + 1 ≠ 0 := by rwa [add_comm]
  rw [antisymmetriser_eq_sum, sum_perm_fin_two, h₁, h₂, h₃, standardBasis_one, invCount_one, idem]
  match_scalars <;> field_simp <;> ring

/-- The generators act on the antisymmetriser by `-1`, from the left. -/
theorem T_mul_antisymmetriser {n : ℕ} (i : Fin (n - 1)) :
    T _ _ i * antisymmetriser q n = -antisymmetriser q n :=
  (antisymmetriser_sign q i).1

/-- The generators act on the antisymmetriser by `-1`, from the right. -/
theorem antisymmetriser_mul_T {n : ℕ} (i : Fin (n - 1)) :
    antisymmetriser q n * T _ _ i = -antisymmetriser q n :=
  (antisymmetriser_sign q i).2

/-- The antisymmetriser fixes every element on which the generators act by `-1`. -/
theorem antisymmetriser_mul {n : ℕ} (hn : (qFactorial q⁻¹ n : k) ≠ 0)
    (x : HeckeAlgebraB k ((q : k) - 1) (q : k) n) (hx : ∀ i, T _ _ i * x = -x) :
    antisymmetriser q n * x = x :=
  antisymmetriser_mul_of_sign hn hx

/-- The antisymmetriser is an idempotent. -/
theorem antisymmetriser_idem {n : ℕ} (hn : (qFactorial q⁻¹ n : k) ≠ 0) :
    antisymmetriser q n * antisymmetriser q n = antisymmetriser q n :=
  antisymmetriser_mul q hn _ (T_mul_antisymmetriser q)

/-- The sign representation is `1` on the antisymmetriser. -/
theorem signRep_antisymmetriser {n : ℕ} (hn : (qFactorial q⁻¹ n : k) ≠ 0) :
    signRep (q : k) n (antisymmetriser q n) = 1 :=
  Hecke.signRep_antisymmetriser hn

section Braided

open CategoryTheory MonoidalCategory KazhdanWenzl

universe w v u

/-- The two forms of the quantum factorial. -/
theorem qFactorial_sq {k : Type*} [Field k] (s : kˣ) (n : ℕ) :
    (qFactorial (s ^ 2)⁻¹ n : k) * (s : k) ^ n.choose 2 = QuantumGroup.qFactorial s n := by
  have h : ∀ j : ℕ, (qInt (s ^ 2)⁻¹ (j + 1) : k) * (s : k) ^ j =
      QuantumGroup.qInt s ((j : ℤ) + 1) := fun j => by
    have h₁ : ((j : ℤ) + 1).toNat = j + 1 := by omega
    have h₂ : (-((j : ℤ) + 1)).toNat = 0 := by omega
    have h₃ : ((j : ℤ) + 1).natAbs = j + 1 := by omega
    have h₄ : ((j : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by omega)
    rw [qInt, QuantumGroup.qInt, h₁, h₂, h₃, h₄, Finset.sum_range_zero, sub_zero, Int.cast_one,
      one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, ← pow_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_neg, ← zpow_add]
    congr 2
    push_cast
    ring
  rw [qFactorial, QuantumGroup.qFactorial, ← Finset.prod_congr rfl fun j _ => h j,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, Nat.choose_two_right]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C}

theorem adjacent_smul (c : k) (a : X ⊗ X ⟶ X ⊗ X) : ∀ (n : ℕ) (i : Fin (n - 1)),
    adjacent (c • a) n i = c • adjacent a n i
  | 0, i => i.elim0
  | 1, i => i.elim0
  | n + 2, i => by
    induction i using Fin.cases with
    | zero =>
      change onFirst (c • a) _ = c • onFirst a _
      simp only [onFirst, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
      rfl
    | succ i =>
      exact (congrArg (X ◁ ·) (adjacent_smul c a (n + 1) i)).trans
        (MonoidalLinear.whiskerLeft_smul X c _)

variable [BraidedCategory C] {T : X ⊗ X ⟶ X ⊗ X}

/-- A multiple of the braiding represents the element of a permutation by the positive braid of the
permutation, up to a scalar. -/
theorem heckeRep_standardBasis {a b c : k} (h : T = c • (β_ X X).hom)
    (hT : T ≫ T = a • T + b • 𝟙 (X ⊗ X))
    (hbraid : onFirst T X ≫ X ◁ T ≫ onFirst T X = X ◁ T ≫ onFirst T X ≫ X ◁ T) {n : ℕ}
    (π : Equiv.Perm (Fin n)) : heckeRep T hT hbraid n (standardBasis a b n π) =
      c ^ invCount π • Homfly.braidEnd X n (_root_.Hecke.positivePermBraid π) := by
  cases n with
  | zero =>
    rw [Subsingleton.elim π 1, standardBasis_one, invCount_one, pow_zero, one_smul, map_one]
    exact (map_one (Homfly.braidEnd X 0)).symm
  | succ m =>
    obtain ⟨w, rfl, hw⟩ := exists_isReduced π
    change _ = _ • Homfly.braidEnd X _ (permBraid _ _)
    rw [standardBasis_apply a b (isReducedWord_wordPerm hw),
      permBraid_wordPerm (Braid.braidRel_σ m) hw, hw]
    clear hw
    induction w with
    | nil => simp
    | cons i w ih =>
      have hi : heckeRep T hT hbraid (m + 1) (HeckeAlgebraB.T a b i) =
          c • Homfly.braidEnd X (m + 1) (Braid.BraidGroup.σ i) := by
        rw [HeckeRepresentationSanity.heckeRep_T, h, adjacent_smul, AdjacentSanity.braiding X m i]
        rfl
      rw [List.map_cons, List.prod_cons, map_mul, ih, List.map_cons, List.prod_cons, map_mul, hi,
        smul_mul_smul_comm, List.length_cons, pow_succ']

/-- In a linear braided category the antisymmetriser acts as the antisymmetriser of the braiding.
When `x⁻¹ β` satisfies the relation `(z - s) (z + s⁻¹) = 0`, the multiple `T = s x⁻¹ β` represents
the Hecke algebra with parameter `s²`. -/
theorem heckeRep_antisymmetriser {x s : kˣ} (h : T = ((s * x⁻¹ : kˣ) : k) • (β_ X X).hom)
    (hT : T ≫ T = (((s ^ 2 : kˣ) : k) - 1) • T + ((s ^ 2 : kˣ) : k) • 𝟙 (X ⊗ X))
    (hbraid : onFirst T X ≫ X ◁ T ≫ onFirst T X = X ◁ T ≫ onFirst T X ≫ X ◁ T) (n : ℕ) :
    heckeRep T hT hbraid n (antisymmetriser (s ^ 2) n) = Homfly.antisymmetriser x s X n := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  have hx : (x : k) ≠ 0 := x.ne_zero
  have hn : (qFactorial (s ^ 2)⁻¹ n : k)⁻¹ =
      (QuantumGroup.qFactorial s n)⁻¹ * (s : k) ^ n.choose 2 := by
    rw [← qFactorial_sq, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs), mul_one]
  rw [antisymmetriser_eq_sum, Homfly.antisymmetriser, map_smul, map_sum, map_sum, hn]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [map_smul, heckeRep_standardBasis h, smul_smul, ← mul_pow, Homfly.braidSumEnd,
    MonoidAlgebra.lift_single]
  congr 2
  push_cast
  field_simp

end Braided

end Published3.HeckeAntisymmetriserSanity
