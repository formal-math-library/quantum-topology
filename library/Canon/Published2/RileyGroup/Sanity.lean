/-
Tests for `Canon.Published2.RileyGroup`: the matrix group of the figure-eight knot.
-/
import Canon.Lemmas.APolynomial.FigureEightFaithful
import Canon.Published2.RileyGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Tests for Riley's group

* The matrices `A` and `B` satisfy the relation `y a y⁻¹ = b`, `y = a⁻¹ b a b⁻¹`, of the group of
  the figure-eight knot exactly if `σ` is a primitive cube root of unity (`relation_iff`).
* For such a `σ` Riley's group is isomorphic to the group with the generators `a`, `b` and this one
  relation (`exists_mulEquiv`).
* Its elements have entries in `ℤ[σ]`.
* Both matrices are parabolic, and their classes do not commute.
-/

namespace Published2.RileyGroup.Sanity

open Matrix
open scoped MatrixGroups

/-- The primitive cube roots of unity are the roots of `x² + x + 1`. -/
theorem isPrimitiveRoot_iff (σ : ℂ) : IsPrimitiveRoot σ 3 ↔ σ ^ 2 + σ + 1 = 0 := by
  rw [← Polynomial.isRoot_cyclotomic_iff, Polynomial.cyclotomic_three]
  simp [Polynomial.IsRoot]

/-- The entries of the first matrix. -/
theorem coe_meridian : (meridian : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 1] := rfl

/-- The entries of the second matrix. -/
theorem coe_secondMeridian (σ : ℂ) :
    (secondMeridian σ : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; -σ, 1] := rfl

/-- The relation of the figure-eight knot holds exactly for the primitive cube roots of unity. -/
theorem relation_iff (σ : ℂ) :
    (let A := meridian; let B := secondMeridian σ; let y := A⁻¹ * B * A * B⁻¹; y * A * y⁻¹ = B) ↔
      IsPrimitiveRoot σ 3 := by
  rw [isPrimitiveRoot_iff]
  simp only [mul_inv_eq_iff_eq_mul, SpecialLinearGroup.ext_iff, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_inv, coe_meridian, coe_secondMeridian, adjugate_fin_two_of, mul_fin_two,
    Fin.forall_fin_two]
  simp only [mul_one, mul_neg, neg_mul, one_mul, neg_neg, mul_zero, zero_add, add_zero,
    add_neg_cancel_comm, neg_zero, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    zero_mul, cons_val_one, add_eq_right, true_and, right_eq_add, neg_eq_zero, mul_eq_zero,
    add_left_inj]
  constructor
  · intro h
    linear_combination h.1
  · intro h
    have h' : 1 + σ + σ * σ = 0 := by linear_combination h
    exact ⟨h', Or.inr h', by ring⟩

/-- Both matrices are parabolic: their traces are `2`, and they are not the unit matrix, for
`σ ≠ 0`. -/
theorem parabolic {σ : ℂ} (hσ : σ ≠ 0) :
    (Matrix.trace (meridian : Matrix (Fin 2) (Fin 2) ℂ) = 2 ∧ meridian ≠ 1) ∧
      Matrix.trace (secondMeridian σ : Matrix (Fin 2) (Fin 2) ℂ) = 2 ∧ secondMeridian σ ≠ 1 := by
  refine ⟨⟨?_, fun h => ?_⟩, ?_, fun h => ?_⟩
  · rw [coe_meridian, Matrix.trace_fin_two_of]; norm_num
  · have := congrArg (fun g : SL(2, ℂ) => g 0 1) h
    simp [coe_meridian] at this
  · rw [coe_secondMeridian, Matrix.trace_fin_two_of]; norm_num
  · have := congrArg (fun g : SL(2, ℂ) => g 1 0) h
    simp [coe_secondMeridian, hσ] at this

/-- The ring homomorphism from the Eisenstein integers `r + s ω` to the complex numbers that sends
`ω` to a root `σ` of `x² + x + 1`. -/
noncomputable def toComplex {σ : ℂ} (hσ : σ ^ 2 + σ + 1 = 0) :
    FigureEightPresentation.Faithful.EInt →+* ℂ :=
  (QuadraticAlgebra.lift (R := ℤ) (a := -1) (b := -1) ⟨σ, by
    simp only [neg_smul, one_smul]; linear_combination hσ⟩).toRingHom

/-- Its values. -/
theorem toComplex_apply {σ : ℂ} (hσ : σ ^ 2 + σ + 1 = 0)
    (x : FigureEightPresentation.Faithful.EInt) : toComplex hσ x = x.re + x.im * σ := by
  simp [toComplex, QuadraticAlgebra.lift]

/-- It is injective. -/
theorem toComplex_injective {σ : ℂ} (hσ : σ ^ 2 + σ + 1 = 0) : Function.Injective (toComplex hσ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [toComplex_apply] at hx
  apply FigureEightPresentation.Faithful.eq_zero_of_nrm
  have h : ((FigureEightPresentation.Faithful.nrm x : ℤ) : ℂ) = 0 := by
    rw [FigureEightPresentation.Faithful.nrm]
    push_cast
    linear_combination (x.re - x.im - x.im * σ) * hx + x.im ^ 2 * hσ
  exact_mod_cast h

/-- The matrix `A` comes from the Eisenstein integers. -/
theorem map_matA {σ : ℂ} (hσ : σ ^ 2 + σ + 1 = 0) :
    SpecialLinearGroup.map (toComplex hσ) FigureEightPresentation.Faithful.matA = meridian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [FigureEightPresentation.Faithful.coe_matA, coe_meridian]

/-- The matrix `B` comes from the Eisenstein integers. -/
theorem map_matB {σ : ℂ} (hσ : σ ^ 2 + σ + 1 = 0) :
    SpecialLinearGroup.map (toComplex hσ) FigureEightPresentation.Faithful.matB =
      secondMeridian σ := by
  have hω : toComplex hσ ⟨0, -1⟩ = -σ := by rw [toComplex_apply]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FigureEightPresentation.Faithful.coe_matB, coe_secondMeridian, hω]

/-- For a primitive cube root of unity Riley's group is isomorphic to the group of the figure-eight
knot, which has the generators `a`, `b` and the relation `y a y⁻¹ = b` with `y = a⁻¹ b a b⁻¹`. The
isomorphism sends `a` to the class of `A` and `b` to the class of `B`. -/
theorem exists_mulEquiv {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) :
    let a : FreeGroup (Fin 2) := .of 0
    let b : FreeGroup (Fin 2) := .of 1
    let y := a⁻¹ * b * a * b⁻¹
    ∃ e : PresentedGroup {y * a * y⁻¹ * b⁻¹} ≃* rileyGroup σ,
      (e (.of 0) : PSL(2, ℂ)) = meridian ∧ (e (.of 1) : PSL(2, ℂ)) = secondMeridian σ := by
  intro a b y
  rw [isPrimitiveRoot_iff] at hσ
  have hr : y * a * y⁻¹ * b⁻¹ = FigureEightPresentation.relator := by
    simp only [FigureEightPresentation.relator, y, a, b]
    group
  rw [hr]
  let φ : FigureEightPresentation.Grp →* PSL(2, ℂ) := (QuotientGroup.mk' _).comp
    ((SpecialLinearGroup.map (toComplex hσ)).comp FigureEightPresentation.Faithful.hom)
  have hA : φ (.of 0) = meridian := by
    rw [← map_matA hσ]
    exact congrArg (fun g => QuotientGroup.mk' _ (SpecialLinearGroup.map (toComplex hσ) g))
      (FigureEightPresentation.lift_a _ _ _)
  have hB : φ (.of 1) = secondMeridian σ := by
    rw [← map_matB hσ]
    exact congrArg (fun g => QuotientGroup.mk' _ (SpecialLinearGroup.map (toComplex hσ) g))
      (FigureEightPresentation.lift_b _ _ _)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hc := (QuotientGroup.eq_one_iff _).1 hg
    rw [SpecialLinearGroup.mem_center_iff] at hc
    obtain ⟨r, hr, h⟩ := hc
    apply FigureEightPresentation.Faithful.eq_one_of_eq_one_or_eq_neg_one
    have key : ∀ k : SL(2, FigureEightPresentation.Faithful.EInt), scalar (Fin 2) r =
        (SpecialLinearGroup.map (toComplex hσ) k : Matrix (Fin 2) (Fin 2) ℂ) →
          FigureEightPresentation.Faithful.hom g = k := fun k hk => by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      exact toComplex_injective hσ (congrFun₂ (h.symm.trans hk) i j)
    rw [Fintype.card_fin, sq_eq_one_iff] at hr
    rcases hr with rfl | rfl
    · exact Or.inl (key 1 (by simp))
    · refine Or.inr (key (-1) (Matrix.ext fun i j => ?_))
      fin_cases i <;> fin_cases j <;> simp
  have hrange : φ.range = rileyGroup σ := by
    rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure,
      ← Set.range_comp, rileyGroup]
    congr 1
    ext g
    simp only [Set.mem_range, Fin.exists_fin_two, Function.comp_apply, hA, hB, Set.mem_insert_iff,
      Set.mem_singleton_iff, eq_comm]
  exact ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange), hA, hB⟩

/-- The matrices whose class lies in Riley's group have their entries in the ring `ℤ[σ]`. -/
theorem entries_mem {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) {g : SL(2, ℂ)}
    (hg : (g : PSL(2, ℂ)) ∈ rileyGroup σ) (i j : Fin 2) : ∃ m n : ℤ, g i j = m + n * σ := by
  rw [isPrimitiveRoot_iff] at hσ
  have hle : rileyGroup σ ≤
      (SpecialLinearGroup.map (n := Fin 2) (toComplex hσ)).range.map (QuotientGroup.mk' _) := by
    rw [rileyGroup, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨_, ⟨_, map_matA hσ⟩, rfl⟩
    · exact ⟨_, ⟨_, map_matB hσ⟩, rfl⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hle hg
  obtain ⟨r, hr, h⟩ := SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 hk)
  have h' : (SpecialLinearGroup.map (toComplex hσ) k : Matrix (Fin 2) (Fin 2) ℂ) *
      scalar (Fin 2) r = g := by
    rw [h, ← SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  rw [Fintype.card_fin, sq_eq_one_iff] at hr
  rw [← h']
  rcases hr with rfl | rfl
  · exact ⟨(k i j).re, (k i j).im, by simp [toComplex_apply]⟩
  · exact ⟨-(k i j).re, -(k i j).im, by simp [toComplex_apply]; ring⟩

/-- The classes of the two matrices do not commute. -/
theorem not_commute {σ : ℂ} (hσ : σ ≠ 0) :
    ¬Commute (meridian : PSL(2, ℂ)) (secondMeridian σ : PSL(2, ℂ)) := by
  intro h
  obtain ⟨r, hr, h⟩ := SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 h)
  have h' : (meridian : Matrix (Fin 2) (Fin 2) ℂ) * secondMeridian σ * scalar (Fin 2) r =
      secondMeridian σ * (meridian : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [h, ← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel_left,
      SpecialLinearGroup.coe_mul]
  rw [coe_meridian, coe_secondMeridian] at h'
  have h0 := congrFun₂ h' 0 0
  have h1 := congrFun₂ h' 0 1
  simp at h0 h1
  rw [h1, mul_one, add_eq_left, neg_eq_zero] at h0
  exact hσ h0

end Published2.RileyGroup.Sanity
