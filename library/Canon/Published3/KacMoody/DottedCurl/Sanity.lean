/-
Tests for the dotted curls.
-/
import Canon.Published3.KacMoody.DottedCurl
import Canon.KacMoody.Bubble
import Canon.Lemmas.KacMoody.Brundan.USideCurl
import Canon.Lemmas.Links3.KacMoody.CurlSlide

/-!
# Tests for the dotted curls
-/

namespace Published3.KacMoody.DottedCurlSanity

universe u v w

open PresentedBicategory CategoryTheory CategoryTheory.Bicategory _root_.KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- A curl on the right with fewer than `⟨h_i, λ⟩` dots is zero, and so is a curl on the left with
fewer than `-⟨h_i, λ + α_i⟩` dots. -/
theorem dottedCurls_eq_zero (i : I) (lam : X) (m : ℕ) :
    ((m : ℤ) < h i lam → (dottedCurls k α h Q c i lam 0 m).1 = 0) ∧
      ((m : ℤ) < -h i (lam + α i) → (dottedCurls k α h Q c i lam m 0).2 = 0) := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · refine cell_eq_zero_iff.2 ?_
    rw [pow_zero, mul_one]
    exact U.lunit_cross_dots_counit_mem_rel_of_lt k α h c Q lam i m hm
  · refine cell_eq_zero_iff.2 ?_
    rw [pow_zero, mul_one]
    exact U.unit_dots_cross_lcounit_mem_rel_of_lt k α h c Q lam i m (by simpa [act] using hm)

/-- A curl on the right with `⟨h_i, λ⟩` dots is minus the bubble parameter, and a curl on the left
with `-⟨h_i, λ + α_i⟩` dots is its inverse. -/
theorem dottedCurls_eq_smul_id (i : I) (lam : X) (m : ℕ) :
    ((m : ℤ) = h i lam → (dottedCurls k α h Q c i lam 0 m).1 = (-(c lam i : k)) • 𝟙 _) ∧
      ((m : ℤ) = -h i (lam + α i) → (dottedCurls k α h Q c i lam m 0).2 =
        (((c (lam + α i) i)⁻¹ : kˣ) : k) • 𝟙 _) := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have h1 := U.lunit_cross_dots_counit_add_mem_rel k α h c Q lam i (by omega)
    rw [← hm, Int.toNat_natCast] at h1
    refine (cell_eq_cell_iff (hn := Submodule.smul_mem _ (-(c lam i : k)) (one_mem_cells _ _)).2 ?_)
    rwa [pow_zero, mul_one, neg_smul, sub_neg_eq_add, ← Algebra.algebraMap_eq_smul_one]
  · have e : act α (1, i) lam = lam + α i := by simp [act]
    have h1 := U.unit_dots_cross_lcounit_sub_mem_rel k α h c Q lam i (by rw [e]; omega)
    rw [e, ← hm, Int.toNat_natCast] at h1
    refine (cell_eq_cell_iff (hn := Submodule.smul_mem _ ((((c (lam + α i) i)⁻¹ : kˣ) : k))
      (one_mem_cells _ _)).2 ?_)
    rwa [pow_zero, mul_one, ← Algebra.algebraMap_eq_smul_one]

/-- The dots slide around the loop of a curl, so only their total number matters. -/
theorem dottedCurls_slide (i : I) (lam : X) (m n : ℕ) :
    dottedCurls k α h Q c i lam (m + 1) n = dottedCurls k α h Q c i lam m (n + 1) :=
  Prod.ext (cell_eq_cell_iff.2 (U.lunit_dots_cross_dots_counit_sub_mem_rel k α h Q c lam i m n))
    (cell_eq_cell_iff.2 (U.unit_dots_cross_dots_lcounit_sub_mem_rel k α h Q c lam i m n))

/-- Reduction to bubbles: one more dot on the loop of a curl on the right is a dot before the curl,
minus the clockwise bubble on the right of the strand; one more dot on the loop of a curl on the
left is a dot after the curl, plus the counterclockwise bubble on the left of the strand. -/
theorem dottedCurls_succ (i : I) (lam : X) (m : ℕ) :
    (dottedCurls k α h Q c i lam 0 (m + 1)).1 =
        U.dot k α h Q c i lam ≫ (dottedCurls k α h Q c i lam 0 m).1 -
          (c lam i : k) • ((λ_ _).inv ≫ ((U.dottedBubbles k α h Q c i lam).1.1 m ▷
            U.E k α h Q c i lam (lam + α i) rfl) ≫ (λ_ _).hom) ∧
      (dottedCurls k α h Q c i lam (m + 1) 0).2 =
        (dottedCurls k α h Q c i lam m 0).2 ≫ U.dot k α h Q c i lam +
          (((c (lam + α i) i)⁻¹ : kˣ) : k) • ((ρ_ _).inv ≫ (U.E k α h Q c i lam (lam + α i) rfl ◁
            (U.dottedBubbles k α h Q c i (lam + α i)).1.2 m) ≫ (ρ_ _).hom) := by
  constructor
  · have e1 : (λ_ (U.E k α h Q c i lam (lam + α i) rfl)).inv = cell _ _ 1 (one_mem_cells_of_eq _
        (congrArg Subtype.val (id_comp' _).symm)) := leftUnitor_inv_eq_cell _
    have e2 : (λ_ (U.E k α h Q c i lam (lam + α i) rfl)).hom = cell _ _ 1 (one_mem_cells_of_eq _
        (congrArg Subtype.val (id_comp' _))) := leftUnitor_hom_eq_cell _
    rw [e1, e2, U.dot_eq_cell]
    have h1 := U.lunit_cross_dots_counit_succ k α h c Q lam i m
    refine cell_eq_cell_iff.2 (?_ : _ - (gen k α lam [] (Gen.dot i) [] *
      (gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ 0 *
        gen k α lam [] (Gen.cross i i) [(-1, i)] *
        gen k α lam [(1, i)] (Gen.dot i) [(-1, i)] ^ m * gen k α lam [(1, i)] (Gen.counit i) []) -
      (c lam i : k) • (1 * (whisk k [(1, i)] [] ((((c lam i)⁻¹ : kˣ) : k) • bubbleCW k α lam i m) *
        1))) ∈ _)
    rwa [map_smul, one_mul, mul_one, smul_smul, Units.mul_inv, one_smul, pow_zero, mul_one]
  · have e : act α (1, i) lam = lam + α i := by simp [act]
    have e1 : (ρ_ (U.E k α h Q c i lam (lam + α i) rfl)).inv = cell _ _ 1 (one_mem_cells_of_eq _
        (congrArg Subtype.val (comp_id' _).symm)) := rightUnitor_inv_eq_cell _
    have e2 : (ρ_ (U.E k α h Q c i lam (lam + α i) rfl)).hom = cell _ _ 1 (one_mem_cells_of_eq _
        (congrArg Subtype.val (comp_id' _))) := rightUnitor_hom_eq_cell _
    rw [e1, e2, U.dot_eq_cell]
    have h1 := U.unit_dots_cross_lcounit_succ k α h c Q lam i m
    refine cell_eq_cell_iff.2 (?_ : _ - (gen k α lam [] (Gen.unit i) [(1, i)] *
        gen k α lam [(-1, i)] (Gen.dot i) [(1, i)] ^ m * gen k α lam [(-1, i)] (Gen.cross i i) [] *
        gen k α lam [(-1, i)] (Gen.dot i) [(1, i)] ^ 0 * gen k α lam [] (Gen.lcounit i) [(1, i)] *
          gen k α lam [] (Gen.dot i) [] +
      (((c (lam + α i) i)⁻¹ : kˣ) : k) • (1 * (whisk k [] [(1, i)]
        ((c (lam + α i) i : k) • bubbleCCW k α (lam + α i) i m) * 1))) ∈ _)
    rw [e] at h1
    rwa [map_smul, one_mul, mul_one, smul_smul, Units.inv_mul, one_smul, pow_zero, mul_one, mul_one]

end Published3.KacMoody.DottedCurlSanity
