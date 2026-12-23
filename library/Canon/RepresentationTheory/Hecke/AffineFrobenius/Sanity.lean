import Canon.RepresentationTheory.Hecke.AffineFrobenius
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Canon.RepresentationTheory.Categorification.Rouquier.Category
import Canon.Skein.Hecke.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

noncomputable section

open Equiv
open scoped MvPolynomial.PermAction

namespace Equiv.Perm

private theorem perm_two (w : Perm (Fin 2)) : w = 1 ∨ w = swap 0 1 := by
  have hcard : ([1, swap (0 : Fin 2) 1] : List (Perm (Fin 2))).toFinset.card =
      Fintype.card (Perm (Fin 2)) := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  have hv := Finset.eq_univ_of_card _ hcard ▸ Finset.mem_univ w
  simpa using hv

private theorem coxeterLength_one' : coxeterLength 1 (1 : Perm (Fin 2)) = 0 :=
  Nat.le_zero.mp (Nat.sInf_le ⟨[], rfl, rfl⟩)

private theorem coxeterLength_swap01 : coxeterLength 1 (swap (0 : Fin 2) 1) = 1 := by
  have hmem : 1 ∈ {m | ∃ l : List (Fin 1), l.length = m ∧
      (l.map (coxeterGen 1)).prod = swap (0 : Fin 2) 1} := ⟨[0], rfl, by decide⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨l, hl, hp⟩ := Nat.sInf_mem ⟨1, hmem⟩
  show 1 ≤ sInf _
  rw [← hl]
  rcases l with _ | ⟨a, l⟩
  · exact absurd hp (by decide)
  · simp

private theorem longestElement_one' : longestElement 1 = swap (0 : Fin 2) 1 := by
  have h : coxeterLength 1 (swap (0 : Fin 2) 1) ≤ coxeterLength 1 (longestElement 1) :=
    Classical.choose_spec (Finite.exists_max (coxeterLength 1)) _
  rw [coxeterLength_swap01] at h
  rcases perm_two (longestElement 1) with h3 | h3
  · rw [h3, coxeterLength_one'] at h
    omega
  · exact h3

private theorem reducedWord_swap01 : reducedWord 1 (swap (0 : Fin 2) 1) = [0] := by
  obtain ⟨hred, hp⟩ := reducedWord_spec 1 (swap (0 : Fin 2) 1)
  have h1 : coxeterLength 1 ((reducedWord 1 (swap (0 : Fin 2) 1)).map (coxeterGen 1)).prod =
      (reducedWord 1 (swap (0 : Fin 2) 1)).length := hred
  have h2 : ((reducedWord 1 (swap (0 : Fin 2) 1)).map (coxeterGen 1)).prod =
      swap (0 : Fin 2) 1 := hp
  rw [h2, coxeterLength_swap01] at h1
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1.symm
  rw [Subsingleton.elim a 0] at ha
  exact ha

private theorem reducedWord_one' : reducedWord 1 (1 : Perm (Fin 2)) = [] := by
  obtain ⟨hred, hp⟩ := reducedWord_spec 1 (1 : Perm (Fin 2))
  rw [IsReducedWord, hp, coxeterLength_one'] at hred
  exact List.eq_nil_of_length_eq_zero hred.symm

end Equiv.Perm

namespace MvPolynomial

private theorem demazureOfPerm_w₀ :
    demazureOfPerm ℤ (Perm.longestElement 1) = demazure ℤ (0 : Fin 1) := by
  rw [demazureOfPerm, Perm.longestElement_one', Perm.reducedWord_swap01]
  simp

private theorem demazure_two : demazure ℤ (0 : Fin 1) (X 0) = -1 ∧
    demazure ℤ (0 : Fin 1) (X 1) = 1 ∧ demazure ℤ (0 : Fin 1) 1 = 0 := by
  have hd : (X (Fin.succ (0 : Fin 1)) - X (Fin.castSucc (0 : Fin 1)) :
      MvPolynomial (Fin 2) ℤ) ≠ 0 := sub_ne_zero.mpr (X_injective.ne (by decide))
  have key (P Q : MvPolynomial (Fin 2) ℤ) (hQ : (X (Fin.succ (0 : Fin 1)) -
      X (Fin.castSucc (0 : Fin 1))) * Q = P - rename (Perm.coxeterGen 1 0) P) :
      demazure ℤ (0 : Fin 1) P = Q := by
    have h : (X (Fin.succ (0 : Fin 1)) - X (Fin.castSucc (0 : Fin 1))) *
        demazure ℤ (0 : Fin 1) P = P - rename (Perm.coxeterGen 1 0) P :=
      Classical.epsilon_spec (p := fun Q => (X (Fin.succ (0 : Fin 1)) -
        X (Fin.castSucc (0 : Fin 1))) * Q = P - rename (Perm.coxeterGen 1 0) P) ⟨Q, hQ⟩
    exact mul_left_cancel₀ hd (h.trans hQ.symm)
  refine ⟨key _ _ ?_, key _ _ ?_, key _ _ ?_⟩ <;>
    simp [Perm.coxeterGen_eq_swap, swap_apply_left, swap_apply_right]

namespace PermSmash

open SkewMonoidAlgebra

/-- Form (3) on the smash product: `t(P w) = P δ_{w·w₀}` for every `n` (polynomial part
`single 1`, `T_w = single w 1`); fails for the coefficient at `1` and for `δ_w`.
Catalogue: qt-con-frobenius-form-on-the-smash-product-z-x-sn-over-z-x. -/
theorem topForm_isLongestDeltaForm (R : Type*) [CommRing R] (n : ℕ) :
    Perm.IsLongestDeltaForm id singleOneRingHom (fun w => single w 1) (topForm R n) := by
  classical
  intro P w
  show (single 1 P * single w 1 : PermSmash R n).coeff (Perm.longestElement n)⁻¹ =
    P * Perm.kroneckerDeltaOne n _ (w * Perm.longestElement n)
  rw [single_mul_single, one_mul, one_smul, mul_one, coeff_single]
  by_cases hw : w = (Perm.longestElement n)⁻¹
  · subst hw
    simp [Perm.kroneckerDeltaOne]
  · have hw' : w * Perm.longestElement n ≠ 1 := fun h => hw (mul_eq_one_iff_eq_inv.mp h)
    simp [Perm.kroneckerDeltaOne, hw, hw']

/-- In `ℤ[X₀, X₁] ⋊ S₂`: `t(X₀ s) = X₀`, `t(X₀) = 0`, and `t(s · X₀) = t(X₁ s) = X₁ ≠ t(s) X₀`: the
form is the coefficient of `w₀ = s`, and it is twisted (not a bimodule map) on the right.
Catalogue: qt-con-frobenius-form-on-the-smash-product-z-x-sn-over-z-x. -/
theorem topForm_values_two :
    topForm ℤ 1 (single (swap 0 1) (X 0)) = X 0 ∧ topForm ℤ 1 (single 1 (X 0)) = 0 ∧
      topForm ℤ 1 (single (swap 0 1) 1 * single 1 (X 0)) = X 1 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · show (single (swap 0 1) (X 0) : PermSmash ℤ 1).coeff (Perm.longestElement 1)⁻¹ = X 0
    rw [Perm.longestElement_one', swap_inv, coeff_single, Finsupp.single_eq_same]
  · show (single 1 (X 0) : PermSmash ℤ 1).coeff (Perm.longestElement 1)⁻¹ = 0
    rw [Perm.longestElement_one', swap_inv, coeff_single, Finsupp.single_apply, if_neg (by decide)]
  · have hs : (swap (0 : Fin 2) 1) • (X 0 : MvPolynomial (Fin 2) ℤ) = X 1 :=
      (rename_X _ _).trans (by rw [swap_apply_left])
    rw [single_mul_single, mul_one, one_mul, hs]
    show (single (swap 0 1) (X 1) : PermSmash ℤ 1).coeff (Perm.longestElement 1)⁻¹ = X 1
    rw [Perm.longestElement_one', swap_inv, coeff_single, Finsupp.single_eq_same]

/-- Form (4) on the smash product: `t(P w) = ∂_{w₀}(P) δ_{w·w₀}` for every `n`.
Catalogue: qt-con-composed-frobenius-form-on-z-x-sn-over-the-invariant-subring. -/
theorem invariantForm_isLongestDeltaForm (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) :
    Perm.IsLongestDeltaForm (demazureOfPerm R (Perm.longestElement n)) singleOneRingHom
      (fun w => single w 1) (invariantForm R n) := by
  classical
  intro P w
  have h : topForm R n (single 1 P * single w 1) =
      P * Perm.kroneckerDeltaOne n _ (w * Perm.longestElement n) :=
    topForm_isLongestDeltaForm R n P w
  show demazureOfPerm R _ (topForm R n (single 1 P * single w 1)) = _
  rw [h]
  by_cases hw : w * Perm.longestElement n = 1 <;>
    simp [Perm.kroneckerDeltaOne, hw]

/-- Rouquier's sign in `ℤ[X₀, X₁] ⋊ S₂`: `t(X₁ s) = 1`, `t(X₀ s) = -1` and `t(s) = 0`
(`∂_s(X₀) = -1`; Lauda's `∂` gives the opposite signs, the bare form (3) gives `X₁`, `X₀`, `1`).
Catalogue: qt-con-composed-frobenius-form-on-z-x-sn-over-the-invariant-subring. -/
theorem invariantForm_values_two :
    invariantForm ℤ 1 (single (swap 0 1) (X 1)) = 1 ∧
      invariantForm ℤ 1 (single (swap 0 1) (X 0)) = -1 ∧
      invariantForm ℤ 1 (single (swap 0 1) 1) = 0 := by
  have e (P : MvPolynomial (Fin 2) ℤ) : invariantForm ℤ 1 (single (swap 0 1) P) =
      demazure ℤ (0 : Fin 1) P := by
    show demazureOfPerm ℤ (Perm.longestElement 1)
      ((single (swap 0 1) P : PermSmash ℤ 1).coeff (Perm.longestElement 1)⁻¹) = _
    rw [demazureOfPerm_w₀, Perm.longestElement_one', swap_inv, coeff_single,
      Finsupp.single_eq_same]
  rw [e, e, e]
  exact ⟨demazure_two.2.1, demazure_two.1, demazure_two.2.2⟩

/-- The classical symmetrising form `P w ↦ P δ_{1,w}` of `ℤ[X₀, X₁] ⋊ S₂`. -/
private def classicalForm : PermSmash ℤ 1 →ₗ[MvPolynomial (Fin 2) ℤ] MvPolynomial (Fin 2) ℤ where
  toFun f := f.coeff 1
  map_add' f g := by simp only [SkewMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' c f := by
    simp only [SkewMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- Non-instance: the classical form `P w ↦ P δ_{1,w}` does not satisfy formula (3) in `S₂`.
Catalogue: qt-con-frobenius-form-3-on-the-degenerate-affine-hecke-algebra-over. -/
theorem not_isLongestDeltaForm_classicalForm :
    ¬ Perm.IsLongestDeltaForm id singleOneRingHom (fun w => (single w 1 : PermSmash ℤ 1))
      classicalForm := by
  classical
  intro h
  have h2 : classicalForm (single 1 1) = 1 := by
    show (single 1 1 : PermSmash ℤ 1).coeff 1 = 1
    rw [coeff_single, Finsupp.single_eq_same]
  have h1 : classicalForm (single 1 1 * single 1 1) =
      1 * Perm.kroneckerDeltaOne 1 _ (1 * Perm.longestElement 1) := h 1 1
  simp only [single_mul_single, one_mul, one_smul] at h1
  rw [h2, Perm.longestElement_one'] at h1
  simp [Perm.kroneckerDeltaOne, swap_eq_one_iff] at h1

end PermSmash

end MvPolynomial

namespace Equiv.Perm

/-- One strand (`S₁` trivial, `w₀ = 1`): formula (3)/(4) says exactly `t(ι(P) T_1) = D(P)`, with
no vanishing condition (`δ_{1·w₀} = 1`, the conventions' trivial group).
Catalogue: qt-con-frobenius-form-3-on-the-degenerate-affine-hecke-algebra-over. -/
theorem isLongestDeltaForm_zero {S B A : Type*} [CommRing S] [CommRing B] [Ring A] [Module S A]
    [Module S B] (D : B → B) (ι : B →+* A) (T : Perm (Fin 1) → A) (t : A →ₗ[S] B) :
    IsLongestDeltaForm (n := 0) D ι T t ↔ ∀ P, t (ι P * T 1) = D P := by
  have hw : ∀ w : Perm (Fin 1), w = 1 := fun w => Equiv.ext fun i => Subsingleton.elim _ _
  constructor
  · intro h P
    have h' := h P 1
    rw [hw (longestElement 0), one_mul, kroneckerDeltaOne, Pi.single_eq_same, mul_one] at h'
    exact h'
  · intro h P w
    rw [hw w, hw (longestElement 0), one_mul, kroneckerDeltaOne, Pi.single_eq_same, mul_one]
    exact h P

end Equiv.Perm

namespace DegenerateAffineHecke

/-- The generators of `H̄₂` acting on its right `ℤ[X]`-basis `1, T` by left
multiplication, as `2 × 2` matrices over `ℤ[X₀, X₁]`. -/
private def gen : Gen 2 → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℤ)
  | .x a => ![!![MvPolynomial.X 0, -1; 0, MvPolynomial.X 1],
      !![MvPolynomial.X 1, 1; 0, MvPolynomial.X 0]] a
  | .t _ => !![0, 1; 1, 0]

/-- The representation `H̄₂ → M₂(ℤ[X₀, X₁])`. -/
private def ρ : DegenerateAffineHecke ℤ 2 →ₐ[ℤ] Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℤ) :=
  RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ gen, by
    rintro _ _ (⟨i⟩ | ⟨i, j, h⟩ | ⟨i, j, h⟩ | ⟨a, b⟩ | ⟨i, a⟩)
    · simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, gen]
      ext p q
      fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have := j.isLt; omega
    · have := i.isLt; have := j.isLt; omega
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, gen]
      ext p q
      fin_cases a <;> fin_cases b <;> fin_cases p <;> fin_cases q <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · have hl : QuiverHecke.lft (n := 2) i = 0 :=
        Fin.ext (by have := i.isLt; show (i : ℕ) = 0; omega)
      have hr : QuiverHecke.rgt (n := 2) i = 1 :=
        Fin.ext (by have := i.isLt; show (i : ℕ) + 1 = 1; omega)
      have hs : QuiverHecke.sw (n := 2) i = swap 0 1 := by rw [QuiverHecke.sw, hl, hr]
      rw [hs, hl, hr]
      fin_cases a <;>
      · simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply, gen]
        ext p q
        fin_cases p <;> fin_cases q <;> simp⟩

private theorem poly_X' (a : Fin 2) : poly ℤ (MvPolynomial.X a) = X ℤ a := by
  simp [poly]

private theorem ρ_X (a : Fin 2) : ρ (X ℤ a) = gen (.x a) := by
  simp only [ρ, X, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

private theorem ρ_T (i : Fin 1) : ρ (T ℤ (n := 2) i) = !![0, 1; 1, 0] := by
  simp only [ρ, T, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, gen]

private theorem ρ_poly (P : MvPolynomial (Fin 2) ℤ) :
    ρ (poly ℤ P) 1 0 = 0 ∧ ρ (poly ℤ P) 1 1 = MvPolynomial.rename (swap (0 : Fin 2) 1) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h1 : poly ℤ (n := 2) (MvPolynomial.C c) = algebraMap ℤ (DegenerateAffineHecke ℤ 2) c :=
      (poly ℤ (n := 2)).commutes c
    rw [h1, AlgHom.commutes]
    simp [Matrix.algebraMap_matrix_apply, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, Matrix.add_apply, hp.1, hp.2, hq.1, hq.2, add_zero, and_self]
  | mul_X p a hp =>
    rw [map_mul, map_mul, poly_X', ρ_X]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hp.1, hp.2, zero_mul, zero_add, map_mul,
      MvPolynomial.rename_X]
    fin_cases a <;> simp [gen]

private theorem rename_swap_swap (Q : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.rename (swap (0 : Fin 2) 1) (MvPolynomial.rename (swap (0 : Fin 2) 1) Q) = Q := by
  rw [MvPolynomial.rename_rename]
  convert MvPolynomial.rename_id_apply Q
  funext i
  simp

/-- The `(1, 0)` entry of a `2 × 2` matrix. -/
private def entry₁₀ :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℤ) →ₗ[ℤ] MvPolynomial (Fin 2) ℤ where
  toFun M := M 1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient of `T` in `h = a + T b` (right coefficients), moved to the left. -/
private def t₀ : DegenerateAffineHecke ℤ 2 →ₗ[ℤ] MvPolynomial (Fin 2) ℤ :=
  (MvPolynomial.rename (swap (0 : Fin 2) 1)).toLinearMap ∘ₗ entry₁₀ ∘ₗ ρ.toLinearMap

private theorem Tw_one' : Tw ℤ (1 : Perm (Fin 2)) = 1 := by
  rw [Tw, Perm.reducedWord_one']
  rfl

private theorem Tw_swap : Tw ℤ (swap (0 : Fin 2) 1) = T ℤ (n := 2) (0 : Fin 1) := by
  rw [Tw, Perm.reducedWord_swap01]
  simp

private theorem t₀_spec : Perm.IsLongestDeltaForm (n := 1) id (poly ℤ).toRingHom (Tw ℤ) t₀ := by
  intro P w
  rcases Perm.perm_two w with rfl | rfl
  · rw [Tw_one', mul_one, one_mul, Perm.longestElement_one']
    show MvPolynomial.rename (swap (0 : Fin 2) 1) (ρ (poly ℤ P) 1 0) = _
    rw [(ρ_poly P).1, map_zero]
    simp [Perm.kroneckerDeltaOne, swap_eq_one_iff]
  · rw [Tw_swap, Perm.longestElement_one', swap_mul_self]
    show MvPolynomial.rename (swap (0 : Fin 2) 1) (ρ (poly ℤ P * T ℤ (n := 2) 0) 1 0) = _
    have hm : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℤ)) 1 0 = 1 := rfl
    rw [map_mul, ρ_T, Matrix.mul_apply, Fin.sum_univ_two, (ρ_poly P).1, (ρ_poly P).2, zero_mul,
      zero_add, hm, mul_one, rename_swap_swap]
    simp [Perm.kroneckerDeltaOne]

/-- Form (3) exists on `H̄₂` and `topForm` satisfies it: `t(P T_w) = P δ_{w·w₀}` for all `P`, `w`.
Catalogue: qt-con-frobenius-form-3-on-the-degenerate-affine-hecke-algebra-over. -/
theorem topForm_isLongestDeltaForm_two :
    Perm.IsLongestDeltaForm (n := 1) id (poly ℤ).toRingHom (Tw ℤ) (topForm ℤ 1) :=
  Classical.epsilon_spec (p := Perm.IsLongestDeltaForm (n := 1) (S := ℤ) id (poly ℤ).toRingHom
    (Tw ℤ)) ⟨t₀, t₀_spec⟩

private theorem T_mul_X : T ℤ (n := 2) (0 : Fin 1) * X ℤ 0 =
    poly ℤ (MvPolynomial.X 1) * T ℤ (n := 2) (0 : Fin 1) - poly ℤ 1 := by
  have h := RingQuot.mkAlgHom_rel ℤ (Rel.mixed (k := ℤ) (n := 2) (0 : Fin 1) 0)
  have hl : QuiverHecke.lft (n := 2) (0 : Fin 1) = 0 := rfl
  have hr : QuiverHecke.rgt (n := 2) (0 : Fin 1) = 1 := rfl
  have hs : QuiverHecke.sw (n := 2) (0 : Fin 1) 0 = 1 := by
    rw [QuiverHecke.sw, hl, hr, swap_apply_left]
  rw [hs, if_pos hl.symm, map_sub, map_mul, map_mul, map_neg, map_one] at h
  rw [poly_X', map_one]
  change T ℤ (n := 2) 0 * X ℤ 0 - X ℤ 1 * T ℤ (n := 2) 0 = -1 at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  abel

/-- On `H̄₂`: `t(T) = 1`, `t(1) = 0`, `t(X₀ T) = X₀` and `t(T X₀) = X₁` (`T X₀ = X₁ T - 1`):
polynomials are read on the left of `T_w`, and `t` picks `T_{w₀}`, not `T_1`.
Catalogue: qt-con-frobenius-form-3-on-the-degenerate-affine-hecke-algebra-over. -/
theorem topForm_two : topForm ℤ 1 (T ℤ (n := 2) (0 : Fin 1)) = 1 ∧ topForm ℤ 1 1 = 0 ∧
    topForm ℤ 1 (X ℤ 0 * T ℤ (n := 2) (0 : Fin 1)) = MvPolynomial.X 0 ∧
    topForm ℤ 1 (T ℤ (n := 2) (0 : Fin 1) * X ℤ 0) = MvPolynomial.X 1 := by
  have h := topForm_isLongestDeltaForm_two
  have hT (P : MvPolynomial (Fin 2) ℤ) : topForm ℤ 1 (poly ℤ P * T ℤ (n := 2) (0 : Fin 1)) = P := by
    have h' : topForm ℤ 1 (poly ℤ P * Tw ℤ (swap (0 : Fin 2) 1)) =
        P * Perm.kroneckerDeltaOne 1 _ (swap (0 : Fin 2) 1 * Perm.longestElement 1) := h P _
    rw [Tw_swap, Perm.longestElement_one', swap_mul_self] at h'
    simpa [Perm.kroneckerDeltaOne] using h'
  have h1 (P : MvPolynomial (Fin 2) ℤ) : topForm ℤ 1 (poly ℤ P) = 0 := by
    have h' : topForm ℤ 1 (poly ℤ P * Tw ℤ (1 : Perm (Fin 2))) =
        P * Perm.kroneckerDeltaOne 1 _ (1 * Perm.longestElement 1) := h P _
    rw [Tw_one', mul_one, one_mul, Perm.longestElement_one'] at h'
    simpa [Perm.kroneckerDeltaOne, Pi.single_apply, swap_eq_one_iff] using h'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hT 1
  · simpa using h1 1
  · simpa [poly_X'] using hT (MvPolynomial.X 0)
  · rw [T_mul_X, map_sub, hT, h1, sub_zero]

/-- Rouquier's sign on `H̄₂`: `t(X₁ T) = 1`, `t(X₀ T) = -1`, `t(T X₀) = ∂(X₁) = 1`, `t(T) = 0`.
Catalogue: qt-con-composed-frobenius-form-4-on-the-degenerate-affine-hecke-alg. -/
theorem invariantForm_two :
    invariantForm ℤ 1 (X ℤ 1 * T ℤ (n := 2) (0 : Fin 1)) = 1 ∧
      invariantForm ℤ 1 (X ℤ 0 * T ℤ (n := 2) (0 : Fin 1)) = -1 ∧
      invariantForm ℤ 1 (T ℤ (n := 2) (0 : Fin 1) * X ℤ 0) = 1 ∧
      invariantForm ℤ 1 (T ℤ (n := 2) (0 : Fin 1)) = 0 := by
  have e (h : DegenerateAffineHecke ℤ 2) :
      invariantForm ℤ 1 h = MvPolynomial.demazure ℤ (0 : Fin 1) (topForm ℤ 1 h) := by
    show MvPolynomial.demazureOfPerm ℤ (Perm.longestElement 1) (topForm ℤ 1 h) = _
    rw [MvPolynomial.demazureOfPerm_w₀]
  have hT := topForm_isLongestDeltaForm_two
  have hX (a : Fin 2) : topForm ℤ 1 (X ℤ a * T ℤ (n := 2) (0 : Fin 1)) = MvPolynomial.X a := by
    have h' : topForm ℤ 1 (poly ℤ (MvPolynomial.X a) * Tw ℤ (swap (0 : Fin 2) 1)) =
        MvPolynomial.X a *
          Perm.kroneckerDeltaOne 1 _ (swap (0 : Fin 2) 1 * Perm.longestElement 1) :=
      hT _ _
    rw [Tw_swap, Perm.longestElement_one', swap_mul_self, poly_X'] at h'
    simpa [Perm.kroneckerDeltaOne] using h'
  rw [e, e, e, e, hX, hX, topForm_two.2.2.2, topForm_two.1]
  exact ⟨MvPolynomial.demazure_two.2.1, MvPolynomial.demazure_two.1,
    MvPolynomial.demazure_two.2.1, MvPolynomial.demazure_two.2.2⟩

/-- Form (4) on `H̄₂`: `t(P T_w) = ∂_{w₀}(P) δ_{w·w₀}` for all `P`, `w`.
Catalogue: qt-con-composed-frobenius-form-4-on-the-degenerate-affine-hecke-alg. -/
theorem invariantForm_isLongestDeltaForm_two :
    Perm.IsLongestDeltaForm (n := 1) (MvPolynomial.demazureOfPerm ℤ (Perm.longestElement 1))
      (poly ℤ).toRingHom (Tw ℤ) (invariantForm ℤ 1) := by
  intro P w
  show MvPolynomial.demazureOfPerm ℤ _ (topForm ℤ 1 _) = _
  rw [topForm_isLongestDeltaForm_two P w]
  by_cases hw : w * Perm.longestElement 1 = 1 <;>
    simp [Perm.kroneckerDeltaOne, hw]

end DegenerateAffineHecke

namespace DegenerateAffineHecke

/-- Form (4) is not form (3) on `H̄₂`: `t(T) = ∂_s(1) = 0` for (4) but `t(T) = 1` for (3). Fails
when the composite forgets `∂_{w[1,n]}` (composing with `∂_1 = id` collapses (4) onto (3)).
Catalogue: qt-con-composed-frobenius-form-4-on-the-degenerate-affine-hecke-alg. -/
theorem invariantForm_ne_topForm_two : invariantForm ℤ 1 ≠ topForm ℤ 1 := by
  intro h
  have h1 := invariantForm_two.2.2.2
  rw [h, topForm_two.1] at h1
  exact one_ne_zero h1

end DegenerateAffineHecke

namespace AffineHecke

/-- Agreement of `AffineHecke k q n` with Rouquier's `H_n` of `GL_n` (§3.1.3–3.1.4, `k = ℤ[q^{±1}]`
in the source), in its Bernstein presentation: it is generated by the images of the generators
`Gen` (`X_a`, `X_a⁻¹`, `T_i`); the `X_a` commute; the `T_i` satisfy the far and braid relations
and `(T_i - q)(T_i + 1) = 0`; `T_i X_a = X_a T_i` for `a ≠ i, i + 1`; and
`T_i X_{i+1} - X_i T_i = (q - 1) X_{i+1}` (indices from `0`: `lft i`, `rgt i`). The `R`-module
decomposition `R[X^{±1}] ⊗ H^f` of the source is a theorem not asserted here.
Catalogue: qt-def-affine-hecke-algebra. -/
theorem affineHecke_bernstein_agreement {k : Type*} [CommRing k] (q : k) (n : ℕ) :
    Algebra.adjoin k (Set.range fun g : Gen n =>
        RingQuot.mkAlgHom k (Rel q) (FreeAlgebra.ι k g)) = ⊤ ∧
    (∀ a b : Fin n, (X k q a).1 * (X k q b).1 = (X k q b).1 * (X k q a).1) ∧
    (∀ i j : Fin (n - 1), i.1 + 1 < j.1 → T k q i * T k q j = T k q j * T k q i) ∧
    (∀ i j : Fin (n - 1), j.1 = i.1 + 1 →
      T k q i * T k q j * T k q i = T k q j * T k q i * T k q j) ∧
    ∀ i : Fin (n - 1), (T k q i - algebraMap k _ q) * (T k q i + 1) = 0 ∧
      (∀ a : Fin n, a ≠ QuiverHecke.lft i → a ≠ QuiverHecke.rgt i →
        T k q i * (X k q a).1 = (X k q a).1 * T k q i) ∧
      T k q i * (X k q (QuiverHecke.rgt i)).1 - (X k q (QuiverHecke.lft i)).1 * T k q i =
        algebraMap k _ (q - 1) * (X k q (QuiverHecke.rgt i)).1 := by
  have hX (a : Fin n) : (X k q a).1 = RingQuot.mkAlgHom k (Rel q) (FreeAlgebra.ι k (.x a)) := rfl
  have hT (i : Fin (n - 1)) : T k q i = RingQuot.mkAlgHom k (Rel q) (FreeAlgebra.ι k (.t i)) :=
    rfl
  refine ⟨?_, fun a b => ?_, fun i j h => ?_, fun i j h => ?_,
    fun i => ⟨?_, fun a h₁ h₂ => ?_, ?_⟩⟩
  · rw [show (Set.range fun g : Gen n => RingQuot.mkAlgHom k (Rel q) (FreeAlgebra.ι k g)) =
        RingQuot.mkAlgHom k (Rel q) '' Set.range (FreeAlgebra.ι k) from Set.range_comp _ _,
      Algebra.adjoin_image, FreeAlgebra.adjoin_range_ι, Algebra.map_top, AlgHom.range_eq_top]
    exact RingQuot.mkAlgHom_surjective k (Rel q)
  · simpa only [hX, map_mul] using RingQuot.mkAlgHom_rel k (Rel.comm (q := q) a b)
  · simpa only [hT, map_mul] using RingQuot.mkAlgHom_rel k (Rel.far (q := q) i j h)
  · simpa only [hT, map_mul] using RingQuot.mkAlgHom_rel k (Rel.braid (q := q) i j h)
  · simpa only [hT, map_mul, map_sub, map_add, map_one, map_zero, AlgHom.commutes] using
      RingQuot.mkAlgHom_rel k (Rel.quad (q := q) i)
  · simpa only [hT, hX, map_mul] using RingQuot.mkAlgHom_rel k (Rel.commX (q := q) i a h₁ h₂)
  · simpa only [hT, hX, map_mul, map_sub, AlgHom.commutes] using
      RingQuot.mkAlgHom_rel k (Rel.mixed (q := q) i)

end AffineHecke

namespace HeckeAlgebra

/-- Agreement of `SlNParam x N n` with the finite Hecke algebra `H^f_n` of `GL_n` in Rouquier's
normalisation `(T_i - q)(T_i + 1) = 0` (§3.1.3): for `q = x^{2N}` (`q^{1/2} = x^N`) the rescaled
generator `T_i = x^{N+1} σ_{i+1}`, `σ_{i+1} = generator x N n i`, satisfies it. The braid and far
relations are those of `B_n`, built into `SlNParam`; they are not restated here.
Catalogue: qt-def-iwahori-hecke-algebra-of-type-a-2. -/
theorem slNParam_quadratic_agreement {k : Type*} [Field k] (x : kˣ) (N n : ℕ)
    (i : Fin (n - 1)) :
    ((x : k) ^ (N + 1) • generator x N n i - (x : k) ^ (2 * N) • (1 : SlNParam x N n)) *
      ((x : k) ^ (N + 1) • generator x N n i + 1) = 0 := by
  have hx : (x : k) ≠ 0 := x.ne_zero
  have hτσ : (ofBraid (BraidGroup.sigma i)⁻¹ : SlNParam x N n) * generator x N n i = 1 := by
    rw [generator, T, ← map_mul, inv_mul_cancel, map_one]
  have h0 : (mk : _ →ₐ[k] SlNParam x N n)
      ((↑(x⁻¹)⁻¹ : k) • MonoidAlgebra.of k _ (BraidGroup.sigma i) -
        (↑x⁻¹ : k) • MonoidAlgebra.of k _ (BraidGroup.sigma i)⁻¹) =
      mk (algebraMap k _ ((x : k) ^ N - ((x : k) ^ N)⁻¹)) :=
    RingQuot.mkAlgHom_rel k (Rel.quadratic i)
  rw [map_sub, map_smul, map_smul, AlgHom.commutes, inv_inv,
    Algebra.algebraMap_eq_smul_one] at h0
  change (x : k) • generator x N n i - (↑x⁻¹ : k) • ofBraid (BraidGroup.sigma i)⁻¹ =
    ((x : k) ^ N - ((x : k) ^ N)⁻¹) • (1 : SlNParam x N n) at h0
  have h1 := congrArg (· * generator x N n i) h0
  simp only [sub_mul, smul_mul_assoc, one_mul, hτσ] at h1
  have h3 : (x : k) • (generator x N n i * generator x N n i) =
      ((x : k) ^ N - ((x : k) ^ N)⁻¹) • generator x N n i + (↑x⁻¹ : k) • 1 := by
    rw [← h1, sub_add_cancel]
  have h4 : generator x N n i * generator x N n i = (↑x⁻¹ : k) •
      (((x : k) ^ N - ((x : k) ^ N)⁻¹) • generator x N n i + (↑x⁻¹ : k) • 1) := by
    rw [← h3, smul_smul, Units.inv_mul, one_smul]
  simp only [sub_mul, mul_add, mul_one, smul_mul_smul_comm, one_mul, h4, smul_add, smul_smul,
    Units.val_inv_eq_inv_val]
  match_scalars <;> field_simp <;> ring

end HeckeAlgebra
