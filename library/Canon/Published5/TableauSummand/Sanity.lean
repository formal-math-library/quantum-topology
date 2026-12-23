/-
Tests for the summands of the tensor powers of the vector comodule of quantum `SL_n`.
-/
import Canon.Lemmas.Published5.HeckeCharacter
import Canon.Lemmas.Published5.VectorPieri
import Canon.Published5.HeckeMatrixUnit.Sanity
import Canon.Published5.TableauSummand
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Tests for the summands of tensor powers of the vector comodule

The action of the Hecke algebra on basis vectors, the decomposition of the tensor powers into the
summands of the standard tableaux, which are simple or, with too many rows, zero, the summands of
the smallest diagrams, and the rules for the isomorphisms between the summands of one shape.
-/

namespace Published5.TableauSummandSanity

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory QuantumGroup QuantumGroup.OqSL
open HeckeAlgebraB.Seminormal BraidRep OqSL
open scoped TensorProduct

variable {k : Type u} [Field k] {q : kˣ} {m : ℕ} {μ : YoungDiagram}

/-- The isomorphism of a summand with itself is the identity. -/
theorem iso_self (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)
    (T : StandardYoungTableau μ) : tableauSummandIso n hq hμ T T = Iso.refl _ := by
  ext1
  simp only [tableauSummandIso, Iso.refl_hom]
  rw [← summandProjection_inclusion_assoc, summandInclusion_projection,
    summandInclusion_projection_assoc]

/-- The isomorphisms between the summands of one shape compose. -/
theorem iso_trans (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)
    (S T U : StandardYoungTableau μ) :
    tableauSummandIso n hq hμ S T ≪≫ tableauSummandIso n hq hμ T U =
      tableauSummandIso n hq hμ S U := by
  ext1
  simp only [tableauSummandIso, Iso.trans_hom, Category.assoc, summandProjection_inclusion_assoc,
    heckeAction_matrixUnit_comp_assoc n hq]

/-- In the tensor power the isomorphism between two summands is the matrix unit. -/
theorem iso_hom (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)
    (S T : StandardYoungTableau μ) :
    summandProjection n hq hμ S ≫ (tableauSummandIso n hq hμ S T).hom ≫ summandInclusion n hq hμ T =
      heckeAction q n m (matrixUnit hq.isUnit hμ T S) := by
  simp only [tableauSummandIso, Category.assoc, summandProjection_inclusion_assoc,
    summandProjection_inclusion, heckeAction_matrixUnit_comp n hq]

/-- **The action on basis vectors**, on the first two factors: `e_a ⊗ e_b` goes to `q² e_a ⊗ e_b`
for `a = b`, to `q e_b ⊗ e_a` for `a < b` and to `q e_b ⊗ e_a + (q² - 1) e_a ⊗ e_b` for `b < a`. -/
theorem apply_basis (n m : ℕ) (a b : Fin n)
    (z : (tensorPow (vectorComodule q n) m : FDComod k (OqSL k q n).1)) :
    FDComod.Hom.toLinearMap (heckeAction q n (m + 2)
        (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := m + 2) (0 : Fin (m + 1))))
        (Pi.basisFun k (Fin n) a ⊗ₜ[k] (Pi.basisFun k (Fin n) b ⊗ₜ[k] z)) =
      if a = b then (q : k) ^ 2 • (Pi.basisFun k (Fin n) a ⊗ₜ[k] (Pi.basisFun k (Fin n) b ⊗ₜ[k] z))
      else (q : k) • (Pi.basisFun k (Fin n) b ⊗ₜ[k] (Pi.basisFun k (Fin n) a ⊗ₜ[k] z)) +
        if b < a then ((q : k) ^ 2 - 1) •
          (Pi.basisFun k (Fin n) a ⊗ₜ[k] (Pi.basisFun k (Fin n) b ⊗ₜ[k] z)) else 0 := by
  rw [heckeAction_T]
  refine (VectorRMatrix.first_apply (heckeOperator q n) rfl _ a b z).trans ?_
  rw [VectorRMatrix.diagCoeff, VectorRMatrix.swapCoeff]
  split_ifs <;> module

/-- A later generator acts on the factors after the first one. -/
theorem heckeAction_T_succ (n m : ℕ) (i : Fin m) :
    heckeAction q n (m + 2)
        (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := m + 2) i.succ) =
      vectorComodule q n ◁ heckeAction q n (m + 1)
        (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := m + 1) i) := by
  rw [heckeAction_T, heckeAction_T]
  rfl

/-- The inclusion of the summand of a tableau followed by the projection onto the summand of another
tableau, of any shape with the same number of cells, is zero. -/
theorem inclusion_projection_of_ne (n : ℕ) (hq : IsGeneric ((q : k) ^ 2))
    (S T : Σ μ : {μ : YoungDiagram // μ.card = m}, StandardYoungTableau μ.1) (h : S ≠ T) :
    summandInclusion n hq S.1.2 S.2 ≫ summandProjection n hq T.1.2 T.2 = 0 := by
  have hST : matrixUnit hq.isUnit T.1.2 T.2 T.2 * matrixUnit hq.isUnit S.1.2 S.2 S.2 = 0 := by
    obtain ⟨⟨μ, hμ⟩, S⟩ := S
    obtain ⟨⟨ν, hν⟩, T⟩ := T
    by_cases h' : ν = μ
    · subst h'
      exact matrixUnit_mul_of_ne hq hμ _ _ fun e => h (by
        obtain rfl : T = S := e
        rfl)
    · exact matrixUnit_mul_of_shape_ne hq hν hμ _ _ _ _ h'
  have h0 : summandInclusion n hq S.1.2 S.2 ≫ summandProjection n hq S.1.2 S.2 ≫
      summandInclusion n hq S.1.2 S.2 ≫ summandProjection n hq T.1.2 T.2 ≫
        summandInclusion n hq T.1.2 T.2 ≫ summandProjection n hq T.1.2 T.2 = 0 := by
    rw [summandProjection_inclusion_assoc, summandProjection_inclusion_assoc,
      ← Category.assoc (heckeAction q n m (matrixUnit hq.isUnit S.1.2 S.2 S.2)), ← End.mul_def,
      ← map_mul, hST, map_zero, zero_comp, comp_zero]
  rwa [summandInclusion_projection_assoc, summandInclusion_projection, Category.comp_id] at h0

/-- **The symmetric and the antisymmetric vectors.** For `a < b` the path idempotent of the row with
two cells fixes `e_a ⊗ e_b + q e_b ⊗ e_a` and kills `q e_a ⊗ e_b - e_b ⊗ e_a`. -/
theorem row_vectors (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = 2) (h : (0, 1) ∈ μ)
    (T : StandardYoungTableau μ) {a b : Fin n} (hab : a < b)
    (v w : (tensorPow (vectorComodule q n) 2 : FDComod k (OqSL k q n).1))
    (hv : v = Pi.basisFun k (Fin n) a ⊗ₜ[k] (Pi.basisFun k (Fin n) b ⊗ₜ[k] (1 : k)))
    (hw : w = Pi.basisFun k (Fin n) b ⊗ₜ[k] (Pi.basisFun k (Fin n) a ⊗ₜ[k] (1 : k))) :
    FDComod.Hom.toLinearMap (heckeAction q n 2 (matrixUnit hq.isUnit hμ T T)) (v + (q : k) • w) =
        v + (q : k) • w ∧
      FDComod.Hom.toLinearMap (heckeAction q n 2 (matrixUnit hq.isUnit hμ T T))
        ((q : k) • v - w) = 0 := by
  have h1 := hq.one_add_ne_zero
  have hT : FDComod.Hom.toLinearMap (heckeAction q n 2
      (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (0 : Fin 1))) v = (q : k) • w := by
    subst hv hw
    refine (apply_basis n 0 a b (1 : k)).trans ?_
    rw [if_neg hab.ne, if_neg hab.not_gt, add_zero]
    rfl
  have hT' : FDComod.Hom.toLinearMap (heckeAction q n 2
      (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (0 : Fin 1))) w =
        (q : k) • v + ((q : k) ^ 2 - 1) • w := by
    subst hv hw
    refine (apply_basis n 0 b a (1 : k)).trans ?_
    rw [if_neg hab.ne', if_pos hab]
    rfl
  have he : ∀ x, FDComod.Hom.toLinearMap (heckeAction q n 2 (matrixUnit hq.isUnit hμ T T)) x =
      (1 + (q : k) ^ 2)⁻¹ • (x + FDComod.Hom.toLinearMap (heckeAction q n 2
        (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (0 : Fin 1))) x) := fun x => by
    rw [HeckeMatrixUnitSanity.two_cells_row hq hμ h T, map_smul, map_add, map_one,
      FDComod.toLinearMap_smul, FDComod.toLinearMap_add]
    rfl
  rw [he, he, map_add, map_smul, map_sub, map_smul, hT, hT']
  constructor
  · rw [show v + (q : k) • w + ((q : k) • w + (q : k) • ((q : k) • v + ((q : k) ^ 2 - 1) • w)) =
      (1 + (q : k) ^ 2) • (v + (q : k) • w) by module, smul_smul, inv_mul_cancel₀ h1, one_smul]
  · rw [show (q : k) • v - w + ((q : k) • (q : k) • w - ((q : k) • v + ((q : k) ^ 2 - 1) • w)) =
      0 by module, smul_zero]

/-- A summand is zero exactly when its path idempotent acts by zero. -/
theorem isZero_iff (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)
    (T : StandardYoungTableau μ) :
    IsZero (tableauSummand n hq hμ T) ↔ heckeAction q n m (matrixUnit hq.isUnit hμ T T) = 0 := by
  constructor
  · intro h
    rw [← summandProjection_inclusion n hq, h.eq_zero_of_tgt (summandProjection n hq hμ T),
      zero_comp]
  · intro h
    have h1 : 𝟙 (tableauSummand n hq hμ T) = summandInclusion n hq hμ T ≫
        heckeAction q n m (matrixUnit hq.isUnit hμ T T) ≫ summandProjection n hq hμ T := by
      rw [← summandProjection_inclusion_assoc, summandInclusion_projection_assoc,
        summandInclusion_projection]
    rw [IsZero.iff_id_eq_zero, h1, h, zero_comp, comp_zero]

/-- **Too many rows.** For `n = 1` the summand of the column with two cells is zero. -/
theorem isZero_column (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = 2) (h : (1, 0) ∈ μ)
    (T : StandardYoungTableau μ) : IsZero (tableauSummand 1 hq hμ T) := by
  have h0 : heckeAction q 1 2 (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (0 : Fin 1)) =
      (q : k) ^ 2 • 𝟙 _ := by
    refine FDComod.hom_ext (TensorProduct.ext ((Pi.basisFun k (Fin 1)).ext fun a =>
      TensorProduct.ext ((Pi.basisFun k (Fin 1)).ext fun b => LinearMap.ext fun z => ?_)))
    refine (apply_basis 1 0 a b z).trans ?_
    rw [if_pos (Subsingleton.elim a b)]
    rfl
  rw [isZero_iff, HeckeMatrixUnitSanity.two_cells_column hq hμ h T, map_smul, map_sub, map_smul,
    map_one, h0]
  exact (congrArg _ (sub_self _)).trans (smul_zero _)

/-- **One cell.** The summand of the diagram with one cell is the vector comodule. -/
theorem nonempty_iso_vectorComodule (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = 1)
    (T : StandardYoungTableau μ) : Nonempty (tableauSummand n hq hμ T ≅ vectorComodule q n) := by
  have hcells : ∀ ν : YoungDiagram, ν.card = 1 → ν.cells = {(0, 0)} := fun ν hν => by
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hν
    have h : (0, 0) ∈ ν := ν.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) (by
      rw [← YoungDiagram.mem_cells, hc]
      simp)
    rw [← YoungDiagram.mem_cells, hc, Finset.mem_singleton] at h
    rw [hc, h]
  have hu : ∀ S, S = T := fun S => Tableau.ext_entry fun i j => by
    by_cases h : (i, j) ∈ μ
    · have h1 := Tableau.entry_pos_le S h
      have h2 := Tableau.entry_pos_le T h
      simp only at h1 h2
      omega
    · rw [(Tableau.entry_eq_zero_iff S i j).2 h, (Tableau.entry_eq_zero_iff T i j).2 h]
  have h1 : matrixUnit hq.isUnit hμ T T = 1 := eq_of_seminormalRep_eq hq fun ν hν => by
    obtain rfl : ν = μ := YoungDiagram.ext ((hcells ν hν).trans (hcells μ hμ).symm)
    rw [HeckeMatrixUnitSanity.action_eq_one hq hμ T hu, map_one]
  refine ⟨{ hom := summandInclusion n hq hμ T
            inv := summandProjection n hq hμ T
            hom_inv_id := summandInclusion_projection n hq hμ T
            inv_hom_id := ?_ } ≪≫ ρ_ (vectorComodule q n)⟩
  rw [summandProjection_inclusion, h1, map_one]
  rfl

/-- The summand of a standard tableau with more than `n` rows is zero. -/
theorem isZero_of_lt {n : ℕ} (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)
    (hμn : n < μ.colLen 0) (T : StandardYoungTableau μ) : IsZero (tableauSummand n hq hμ T) :=
  (isZero_iff n hq hμ T).2 ((heckeAction_eq_zero_iff hq m _).2 fun _ hν hνn =>
    seminormalRep_matrixUnit_of_ne hq hμ T T hν fun e => hμn.not_ge (e ▸ hνn))

/-- **The summands are irreducible**: the summand of a standard tableau with at most `n` rows is a
simple comodule. -/
theorem simple {n : ℕ} (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m) (hμn : μ.colLen 0 ≤ n)
    (T : StandardYoungTableau μ) : Simple (tableauSummand n hq hμ T) := by
  subst hμ
  have := (isPieriLabelling_tableauSummand n hq).simple μ hμn
  exact Simple.of_iso (tableauSummandIso n hq rfl T μ.rowReadingTableau)

/-- The endomorphisms of the summand of a standard tableau with at most `n` rows are scalars. -/
theorem exists_eq_smul_id {n : ℕ} (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)
    (hμn : μ.colLen 0 ≤ n) (T : StandardYoungTableau μ)
    (f : tableauSummand n hq hμ T ⟶ tableauSummand n hq hμ T) : ∃ c : k, f = c • 𝟙 _ := by
  have ht := (isGeneric_iff_admissible (q ^ 2)).1 hq
  exact exists_eq_smul_of_iso
    (nonempty_tableauSummand_iso ht hq hμ T (⟨μ, hμ, hμn⟩ : KazhdanWenzl.YDn n m) rfl).some
    ((wordPieri q n ht).scalar m ⟨μ, hμ, hμn⟩) f

/-- **The summands of two standard tableaux are isomorphic exactly when their shapes agree.** -/
theorem nonempty_iso_iff {n : ℕ} (hq : IsGeneric ((q : k) ^ 2)) {ν : YoungDiagram} (hμ : μ.card = m)
    (hν : ν.card = m) (hμn : μ.colLen 0 ≤ n) (hνn : ν.colLen 0 ≤ n) (S : StandardYoungTableau μ)
    (T : StandardYoungTableau ν) :
    Nonempty (tableauSummand n hq hμ S ≅ tableauSummand n hq hν T) ↔ μ = ν := by
  constructor
  · exact fun e => eq_of_tableauSummand_iso hq hμ hν (hμ.trans hν.symm) hμn hνn S T e.some
  · rintro rfl
    exact ⟨tableauSummandIso n hq hμ S T⟩

/-- **Schur–Weyl duality**: the tensor power is the direct sum of the summands of the standard
tableaux with at most `n` rows. These are simple, and isomorphic exactly for equal shapes, so the
comodule of a shape occurs as often as there are standard tableaux. -/
theorem schur_weyl (n m : ℕ) (hq : IsGeneric ((q : k) ^ 2)) :
    ∃ _ : HasBiproduct fun T : {T : Σ μ : {μ : YoungDiagram // μ.card = m},
        StandardYoungTableau μ.1 // T.1.1.colLen 0 ≤ n} => tableauSummand n hq T.1.1.2 T.1.2,
      Nonempty (tensorPow (vectorComodule q n) m ≅
        ⨁ fun T : {T : Σ μ : {μ : YoungDiagram // μ.card = m}, StandardYoungTableau μ.1 //
          T.1.1.colLen 0 ≤ n} => tableauSummand n hq T.1.1.2 T.1.2) := by
  classical
  let _ : Fintype {μ : YoungDiagram // μ.card = m} := fintypeYD m
  have : ∀ μ, Finite (StandardYoungTableau μ) := Tableau.finite
  let _ : ∀ μ, Fintype (StandardYoungTableau μ) := fun μ => Fintype.ofFinite _
  have : HasFiniteBiproducts (FDComod k (OqSL k q n).1) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  refine ⟨inferInstance, ⟨{ hom := biproduct.lift fun T => summandProjection n hq T.1.1.2 T.1.2
                            inv := biproduct.desc fun T => summandInclusion n hq T.1.1.2 T.1.2
                            hom_inv_id := ?_, inv_hom_id := ?_ }⟩⟩
  · rw [biproduct.lift_desc]
    simp only [summandProjection_inclusion]
    have h := congrArg (heckeAction q n m) (sum_matrixUnit_self hq (m := m))
    simp only [map_sum, map_one] at h
    rw [KazhdanWenzl.sum_subtype_of_forall_eq_zero (fun T : Σ μ : {μ : YoungDiagram // μ.card = m},
        StandardYoungTableau μ.1 => T.1.1.colLen 0 ≤ n)
      (fun T => heckeAction q n m (matrixUnit hq.isUnit T.1.2 T.2 T.2)) fun T hT =>
        (isZero_iff n hq T.1.2 T.2).1 (isZero_of_lt hq T.1.2 (not_le.1 hT) T.2), Fintype.sum_sigma]
    exact h
  · refine biproduct.hom_ext' _ _ fun S => biproduct.hom_ext _ _ fun T => ?_
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id]
    by_cases h : S = T
    · subst h
      rw [biproduct.ι_π_self, summandInclusion_projection]
    · rw [biproduct.ι_π_ne _ h,
        inclusion_projection_of_ne n hq S.1 T.1 fun e => h (Subtype.ext e)]

end Published5.TableauSummandSanity
