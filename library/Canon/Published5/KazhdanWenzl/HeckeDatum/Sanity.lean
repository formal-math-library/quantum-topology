/-
Tests for Hecke data.
-/
import Canon.Lemmas.Published5.HeckeDatum
import Canon.Lemmas.Published5.HeckeTowerKernel
import Canon.Lemmas.Published5.VectorDatum
import Canon.Published5.KazhdanWenzl.HeckeDatum

/-!
# Tests for Hecke data

The projection onto the determinant is the idempotent of the sign representation, as in the source,
and the twist is the source's scalar. The action of the Hecke algebras determines the determinant up
to a scalar, and the twist; the object `X` determines the rank.

Example: the vector comodule of quantum `SL(n)`. Non-example: the unit object.
-/

namespace Published5.KazhdanWenzl

namespace HeckeDatumSanity

open CategoryTheory Limits MonoidalCategory BraidRep FrobeniusSchur HeckeAlgebraB.Seminormal
open QuantumGroup QuantumGroup.OqSL

universe w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {q : k} {hq : IsGeneric q}
  {d : ℕ} {X : C} (H : HeckeDatum hq d X)

/-- The projection onto the determinant is the path idempotent of the column, on which all
generators of the Hecke algebra act as `-1`. -/
theorem codet_comp_det {μ : YoungDiagram} (hμ : μ.card = d) (h : μ.rowLen 0 ≤ 1)
    (T : StandardYoungTableau μ) : H.codet ≫ H.det = H.hom d (matrixUnit hq.isUnit hμ T T) := by
  rw [H.codet_comp_det, ← pathIdempotent_cellSeq hq,
    eq_column_of_rowLen_le (Tableau.cellSeq hμ T) (by rwa [Tableau.shape_cellSeq])]

/-- The twist is the source's scalar: a root of unity times `q ^ ((d + 1) / 2)`. -/
theorem exists_root (s : k) (hs : s ^ 2 = q) :
    ∃ ω : k, ω ^ d = 1 ∧ H.twist = ω * s ^ (d + 1) := by
  have h0 : s ≠ 0 := by
    rintro rfl
    exact hq.1 (by rw [← hs]; simp)
  refine ⟨H.twist / s ^ (d + 1), ?_, (div_mul_cancel₀ _ (pow_ne_zero _ h0)).symm⟩
  have h1 : (s ^ (d + 1)) ^ d = q ^ (d * (d + 1) / 2) := by
    rw [← hs, ← pow_mul, ← pow_mul, Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd,
      mul_comm]
  rw [div_pow, H.twist_pow, h1, div_self (pow_ne_zero _ hq.1)]

include H in
/-- The square of `X` is the sum of two different simple objects: its algebra of endomorphisms has
dimension two. -/
theorem finrank_end_two : Module.finrank k (X ⊗ X ⟶ X ⊗ X) = 2 := by
  let e : tensorPow X 2 ≅ X ⊗ X := whiskerLeftIso X (ρ_ X)
  exact (Linear.homCongr k e e).symm.finrank_eq.trans
    ((H.finrank_end_eq_factorial_iff 2).2 H.two_le)

include H in
/-- The object `X` determines the rank. -/
theorem rank_unique {q' : k} {hq' : IsGeneric q'} {d' : ℕ} (H' : HeckeDatum hq' d' X) : d = d' :=
  H.rows_unique H'.toHeckeTower

/-- The action of the Hecke algebras determines the determinant, up to a scalar. -/
theorem det_unique (H' : HeckeDatum hq d X) (h : H'.toHeckeTower = H.toHeckeTower) :
    ∃ c : k, c ≠ 0 ∧ H'.det = c • H.det ∧ H.codet = c • H'.codet :=
  H.exists_det_eq_smul H' h

/-- The action of the Hecke algebras determines the twist. -/
theorem twist_unique (H' : HeckeDatum hq d X)
    (h : H'.toHeckeTower = H.toHeckeTower) : H'.twist = H.twist :=
  H.twist_eq H' h

include H in
/-- The tensor powers of `X` generate the category: an object without morphisms from them is zero.
-/
theorem id_eq_zero {Y : C} (h : ∀ (m : ℕ) (f : tensorPow X m ⟶ Y), f = 0) : 𝟙 Y = 0 := by
  refine (Submodule.mem_bot k).1 (Submodule.span_le.2 ?_ (H.dominates Y Y (𝟙 Y)))
  rintro _ ⟨m, a, b, rfl⟩
  exact (congrArg (a ≫ ·) (h m b)).trans comp_zero

/-- The object of the column with `d` cells is the unit object. -/
theorem obj_column_iso [IsIdempotentComplete C] {μ : YoungDiagram} (hμ : μ.card = d)
    (h : μ.rowLen 0 ≤ 1) : Nonempty (H.obj μ ≅ 𝟙_ C) :=
  H.nonempty_obj_iso hμ μ.rowReadingTableau ⟨H.det, H.codet, H.det_comp_codet⟩
    (codet_comp_det H hμ h _)

end General

/-- The vector comodule of quantum `SL(n)` has a Hecke datum, in which Jimbo's R-matrix gives the
action of the generators. -/
theorem vector_datum {k : Type u} [Field k] {q : kˣ} {n : ℕ} (hn : 2 ≤ n)
    (hq : IsGeneric ((q : k) ^ 2)) : ∃ H : HeckeDatum hq n (vectorComodule q n),
      H.op = OqSL.heckeOperator q n ∧ H.hom = OqSL.heckeAction q n ∧
        H.twist = (q : k) ^ (n + 1) :=
  OqSL.exists_heckeDatum hn hq

/-- The unit object has no Hecke datum. -/
theorem unit_no_datum {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {q : k}
    (hq : IsGeneric q) (d : ℕ) : IsEmpty (HeckeDatum hq d (𝟙_ C)) := by
  refine ⟨fun H => H.id_ne_zero (one_le_two.trans H.two_le) ?_⟩
  have h := H.eq_zero (m := 1) (n := 0) (fun h => ?_) (λ_ (𝟙_ C)).hom
  · rw [← (λ_ (𝟙_ C)).inv_hom_id]
    exact (congrArg ((λ_ (𝟙_ C)).inv ≫ ·) h).trans comp_zero
  · have h1 := H.two_le
    have h2 := Nat.modEq_zero_iff_dvd.1 h
    have h3 := Nat.le_of_dvd one_pos h2
    omega

end HeckeDatumSanity

end Published5.KazhdanWenzl
