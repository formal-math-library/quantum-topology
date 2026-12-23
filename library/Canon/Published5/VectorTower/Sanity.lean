/-
Tests for the Hecke tower of the vector comodule of quantum `SL_n`.
-/
import Canon.Lemmas.Hecke.Rank
import Canon.Lemmas.Published5.OneBox
import Canon.Lemmas.Published5.PathIdempotent
import Canon.Published5.SeminormalRep.Sanity
import Canon.Published5.VectorTower

/-!
# Tests for quantum Schur–Weyl duality

The generators act by `q²` on the square of a basis vector and by `-1` on the quantum exterior
square. The Hecke algebra on `m` strands acts faithfully on the `m`-th tensor power of the vector
comodule of `O_q(SL_n)` exactly for `m ≤ n`, and then the endomorphisms have dimension `m!`. There
is only one Hecke tower on the vector comodule.
-/

namespace Published5.VectorTowerSanity

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.OqSL
open HeckeAlgebraB.Seminormal BraidRep OqSL
open scoped Nat TensorProduct

universe u

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ}

/-- The generators act on the square of a basis vector by `q²`. -/
theorem op_tmul_self (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (i : Fin n) :
    FDComod.Hom.toLinearMap (vectorTower n hq).op.hom
      (Pi.basisFun k (Fin n) i ⊗ₜ[k] Pi.basisFun k (Fin n) i) =
        (q : k) ^ 2 • (Pi.basisFun k (Fin n) i ⊗ₜ[k] Pi.basisFun k (Fin n) i) := by
  rw [vectorTower_op, toLinearMap_heckeOperator_hom]
  refine (VectorRMatrix.smul_jimboRMatrix_basis i i).trans ?_
  rw [VectorRMatrix.diagCoeff_of_eq rfl, VectorRMatrix.swapCoeff_of_eq rfl, zero_smul, add_zero]

/-- The generators act on the quantum exterior square by `-1`. -/
theorem op_exterior (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) {i j : Fin n} (h : i < j) :
    FDComod.Hom.toLinearMap (vectorTower n hq).op.hom
      ((q : k) • (Pi.basisFun k (Fin n) i ⊗ₜ[k] Pi.basisFun k (Fin n) j) -
        Pi.basisFun k (Fin n) j ⊗ₜ[k] Pi.basisFun k (Fin n) i) =
      -((q : k) • (Pi.basisFun k (Fin n) i ⊗ₜ[k] Pi.basisFun k (Fin n) j) -
        Pi.basisFun k (Fin n) j ⊗ₜ[k] Pi.basisFun k (Fin n) i) := by
  rw [vectorTower_op, toLinearMap_heckeOperator_hom]
  have h1 := VectorRMatrix.smul_jimboRMatrix_basis (q := q) i j
  have h2 := VectorRMatrix.smul_jimboRMatrix_basis (q := q) j i
  rw [VectorRMatrix.diagCoeff_of_lt h, VectorRMatrix.swapCoeff_of_ne h.ne, zero_smul,
    zero_add] at h1
  rw [VectorRMatrix.diagCoeff_of_gt h, VectorRMatrix.swapCoeff_of_ne h.ne'] at h2
  refine (map_sub _ _ _).trans ?_
  rw [map_smul]
  refine (congrArg₂ (fun x y => (q : k) • x - y) h1 h2).trans ?_
  module

/-- **The Hecke algebra on `m` strands acts faithfully on the `m`-th tensor power exactly for
`m ≤ n`.** -/
theorem injective_iff (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) (m : ℕ) :
    Function.Injective ((vectorTower n hq).hom m) ↔ m ≤ n := by
  constructor
  · intro h
    by_contra hmn
    let T := (OneBox.column m).rowReadingTableau
    have h0 : (vectorTower n hq).hom m (matrixUnit hq.isUnit (OneBox.card_column m) T T) = 0 :=
      ((vectorTower n hq).hom_eq_zero_iff m _).2 fun μ hμ hμn =>
        seminormalRep_matrixUnit_of_ne hq _ T T hμ fun e => hmn (by
          subst e
          rcases m with - | m
          · exact Nat.zero_le n
          · exact (YoungDiagram.mem_iff_lt_colLen.1
              (OneBox.mem_column.2 ⟨Nat.lt_succ_self m, rfl⟩)).trans_le hμn)
    have h1 := seminormalRep_matrixUnit_self hq (OneBox.card_column m) T
    rw [h (h0.trans (map_zero _).symm), map_zero] at h1
    have h2 := DFunLike.congr_fun (DFunLike.congr_fun h1 (Finsupp.single T 1)) T
    simp at h2
  · intro h
    refine (injective_iff_map_eq_zero _).2 fun x hx => eq_of_seminormalRep_eq hq fun μ hμ => ?_
    rw [map_zero]
    exact ((vectorTower n hq).hom_eq_zero_iff m x).1 hx μ hμ
      ((OneBox.colLen_le_card μ).trans (hμ.le.trans h))

/-- For `m ≤ n` the endomorphisms of the `m`-th tensor power have dimension `m!`. -/
theorem finrank_end (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) {m : ℕ} (h : m ≤ n) :
    Module.finrank k (End (tensorPow (vectorComodule q n) m)) = m ! := by
  rw [← HeckeAlgebraB.finrank_eq_factorial k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m]
  exact (LinearEquiv.ofBijective ((vectorTower n hq).hom m).toLinearMap
    ⟨(injective_iff n hq m).2 h, (vectorTower n hq).surjective m⟩).finrank_eq.symm

/-- **The object of a Young diagram** in the tower is the summand cut out by any standard tableau of
that shape. -/
theorem nonempty_obj_iso (n : ℕ) (hq : IsGeneric ((q : k) ^ 2)) {μ : YoungDiagram}
    (T : StandardYoungTableau μ) :
    Nonempty ((vectorTower n hq).obj μ ≅ tableauSummand n hq rfl T) := by
  let s := (vectorTower n hq).retract μ
  have hs : s.r ≫ s.i = summandProjection n hq rfl μ.rowReadingTableau ≫
      summandInclusion n hq rfl μ.rowReadingTableau := by
    rw [summandProjection_inclusion, (vectorTower n hq).retract_r_comp_i μ, vectorTower_hom]
  refine ⟨{ hom := s.i ≫ summandProjection n hq rfl μ.rowReadingTableau
            inv := summandInclusion n hq rfl μ.rowReadingTableau ≫ s.r
            hom_inv_id := ?_
            inv_hom_id := ?_ } ≪≫ tableauSummandIso n hq rfl _ T⟩
  · rw [Category.assoc, ← reassoc_of% hs, s.retract, Category.comp_id, s.retract]
  · rw [Category.assoc, reassoc_of% hs, summandInclusion_projection, Category.comp_id,
      summandInclusion_projection]

/-- The tensor power of the first basis vector of the vector comodule of `O_q(SL_(n+1))`. -/
noncomputable def cornerVector (q : kˣ) (n : ℕ) :
    (m : ℕ) → (tensorPow (vectorComodule q (n + 1)) m : FDComod k (OqSL k q (n + 1)).1)
  | 0 => (1 : k)
  | m + 1 => (Pi.basisFun k (Fin (n + 1)) 0 ⊗ₜ[k] cornerVector q n m :)

/-- The tensor powers of the first basis vector are not zero. -/
theorem cornerVector_ne_zero (q : kˣ) (n : ℕ) : ∀ m, cornerVector q n m ≠ 0
  | 0 => one_ne_zero (α := k)
  | m + 1 => fun h => cornerVector_ne_zero q n m (by
    have h' : Pi.basisFun k (Fin (n + 1)) 0 ⊗ₜ[k] cornerVector q n m = 0 := h
    have h1 := congrArg (fun v => TensorProduct.lid k _ (LinearMap.rTensor
      (tensorPow (vectorComodule q (n + 1)) m : FDComod k (OqSL k q (n + 1)).1)
      (LinearMap.proj 0 : (Fin (n + 1) → k) →ₗ[k] k) v)) h'
    simpa using h1)

/-- An automorphism of `V ⊗ V` that multiplies the square of the first basis vector by a scalar does
the same on two neighbouring factors of a tensor power. -/
theorem atPair_cornerVector (J : vectorComodule q (n + 1) ⊗ vectorComodule q (n + 1) ≅
      vectorComodule q (n + 1) ⊗ vectorComodule q (n + 1)) (c : k)
    (hJ : FDComod.Hom.toLinearMap J.hom
      (Pi.basisFun k (Fin (n + 1)) 0 ⊗ₜ[k] Pi.basisFun k (Fin (n + 1)) 0) =
        c • (Pi.basisFun k (Fin (n + 1)) 0 ⊗ₜ[k] Pi.basisFun k (Fin (n + 1)) 0)) :
    ∀ (m : ℕ) (i : Fin m), FDComod.Hom.toLinearMap (atPair J m i).hom (cornerVector q n (m + 1)) =
      c • cornerVector q n (m + 1)
  | 0, i => i.elim0
  | m + 1, i => by
    induction i using Fin.cases with
    | zero =>
      have h : FDComod.Hom.toLinearMap (atPair J (m + 1) 0).hom (cornerVector q n (m + 2)) =
        TensorProduct.assoc k _ _ _ (FDComod.Hom.toLinearMap J.hom
          (Pi.basisFun k (Fin (n + 1)) 0 ⊗ₜ[k] Pi.basisFun k (Fin (n + 1)) 0) ⊗ₜ[k]
            cornerVector q n m) := rfl
      rw [h, hJ, ← TensorProduct.smul_tmul', map_smul]
      rfl
    | succ i =>
      have h : FDComod.Hom.toLinearMap (atPair J (m + 1) i.succ).hom (cornerVector q n (m + 2)) =
        Pi.basisFun k (Fin (n + 1)) 0 ⊗ₜ[k]
          FDComod.Hom.toLinearMap (atPair J m i).hom (cornerVector q n (m + 1)) := rfl
      rw [h, atPair_cornerVector J c hJ m i, TensorProduct.tmul_smul]
      rfl

/-- In a Hecke tower on the vector comodule the square of the first basis vector is not in the
eigenspace of `-1`: otherwise the antisymmetriser on more than `n` strands would not act by zero. -/
theorem op_cornerVector_ne (hq : IsGeneric ((q : k) ^ 2))
    (H : KazhdanWenzl.HeckeTower hq (n + 1) (vectorComodule q (n + 1)))
    (hJ : FDComod.Hom.toLinearMap H.op.hom
      (Pi.basisFun k (Fin (n + 1)) 0 ⊗ₜ[k] Pi.basisFun k (Fin (n + 1)) 0) =
        (-1 : k) • (Pi.basisFun k (Fin (n + 1)) 0 ⊗ₜ[k] Pi.basisFun k (Fin (n + 1)) 0)) :
    False := by
  have key : ∀ x : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n + 2), ∃ c : k,
      FDComod.Hom.toLinearMap (H.hom (n + 2) x) (cornerVector q n (n + 2)) =
          c • cornerVector q n (n + 2) ∧
        seminormalRep hq (OneBox.card_column (n + 2)) x = c • 1 := fun x => by
    induction x using HeckeAlgebraB.induction_on with
    | scalar r =>
      refine ⟨r, ?_, ?_⟩
      · rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, FDComod.toLinearMap_smul]
        rfl
      · rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    | gen i =>
      refine ⟨-1, ?_, ?_⟩
      · exact (congrArg (fun f => FDComod.Hom.toLinearMap f (cornerVector q n (n + 2)))
          (H.hom_T (n + 1) i)).trans (atPair_cornerVector H.op (-1) hJ (n + 1) i)
      · rw [SeminormalRepSanity.T_of_column hq _ fun c hc => (OneBox.mem_column.1 hc).2]
        exact LinearMap.ext fun v => by simp
    | add x y hx hy =>
      obtain ⟨c, h1, h2⟩ := hx
      obtain ⟨d, h3, h4⟩ := hy
      refine ⟨c + d, ?_, ?_⟩
      · rw [map_add, FDComod.toLinearMap_add, LinearMap.add_apply, h1, h3, add_smul]
      · rw [map_add, h2, h4, add_smul]
    | mul x y hx hy =>
      obtain ⟨c, h1, h2⟩ := hx
      obtain ⟨d, h3, h4⟩ := hy
      refine ⟨c * d, ?_, ?_⟩
      · rw [map_mul, End.mul_def, FDComod.toLinearMap_comp, LinearMap.comp_apply, h3, map_smul, h1,
          smul_smul, mul_comm]
      · rw [map_mul, h2, h4, smul_mul_smul_comm, mul_one]
  let T := (OneBox.column (n + 2)).rowReadingTableau
  obtain ⟨c, h1, h2⟩ := key (matrixUnit hq.isUnit (OneBox.card_column (n + 2)) T T)
  have h3 : H.hom (n + 2) (matrixUnit hq.isUnit (OneBox.card_column (n + 2)) T T) = 0 :=
    (H.hom_eq_zero_iff _ _).2 fun μ hμ hμn => seminormalRep_matrixUnit_of_ne hq _ T T hμ fun e => by
      subst e
      exact absurd (YoungDiagram.mem_iff_lt_colLen.1
        (OneBox.mem_column.2 ⟨Nat.lt_succ_self (n + 1), rfl⟩)) (not_lt.2 hμn)
  rw [h3] at h1
  obtain rfl : c = 0 := (smul_eq_zero_iff_left (cornerVector_ne_zero q n (n + 2))).1 h1.symm
  rw [seminormalRep_matrixUnit_self, zero_smul] at h2
  have h4 := DFunLike.congr_fun (DFunLike.congr_fun h2 (Finsupp.single T 1)) T
  simp at h4

/-- The Hecke algebra on two strands is spanned by `1` and the generator. -/
theorem exists_two_strands {a b : k} (y : HeckeAlgebraB k a b 2) :
    ∃ c d : k, y = c • 1 + d • HeckeAlgebraB.T a b (0 : Fin 1) := by
  induction y using HeckeAlgebraB.induction_on with
  | scalar r => exact ⟨r, 0, by rw [zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]⟩
  | gen i => exact ⟨0, 1, by rw [zero_smul, zero_add, one_smul,
      Subsingleton.elim (α := Fin 1) i 0]⟩
  | add x y hx hy =>
    obtain ⟨c, d, rfl⟩ := hx
    obtain ⟨c', d', rfl⟩ := hy
    exact ⟨c + c', d + d', by module⟩
  | mul x y hx hy =>
    obtain ⟨c, d, rfl⟩ := hx
    obtain ⟨c', d', rfl⟩ := hy
    refine ⟨c * c' + d * d' * b, c * d' + d * c' + d * d' * a, ?_⟩
    have h := HeckeAlgebraB.T_mul_self a b (n := 2) (0 : Fin 1)
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, h]
    rw [Algebra.algebraMap_eq_smul_one]
    module

/-- Two automorphisms of `V ⊗ V` that agree on the first two factors of `V ⊗ (V ⊗ 𝟙)` are equal. -/
theorem hom_eq_of_atPair {C : Type*} [Category C] [MonoidalCategory C] {V : C}
    {J J' : V ⊗ V ≅ V ⊗ V} (h : (atPair J 1 0).hom = (atPair J' 1 0).hom) : J.hom = J'.hom := by
  have h1 : (α_ V V (𝟙_ C)).inv ≫ J.hom ▷ 𝟙_ C ≫ (α_ V V (𝟙_ C)).hom =
    (α_ V V (𝟙_ C)).inv ≫ J'.hom ▷ 𝟙_ C ≫ (α_ V V (𝟙_ C)).hom := h
  simpa using h1

/-- If an automorphism of `V ⊗ V` multiplies the tensor square of the first basis vector by a scalar
on the first two factors of `V ⊗ (V ⊗ 𝟙)`, then it does so on `V ⊗ V`. -/
theorem op_of_atPair {J : vectorComodule q (n + 1) ⊗ vectorComodule q (n + 1) ≅
      vectorComodule q (n + 1) ⊗ vectorComodule q (n + 1)} {c : k}
    (h : FDComod.Hom.toLinearMap (atPair J 1 0).hom (cornerVector q n 2) =
      c • cornerVector q n 2) :
    FDComod.Hom.toLinearMap J.hom
      (Pi.basisFun k (Fin (n + 1)) 0 ⊗ₜ[k] Pi.basisFun k (Fin (n + 1)) 0) =
        c • (Pi.basisFun k (Fin (n + 1)) 0 ⊗ₜ[k] Pi.basisFun k (Fin (n + 1)) 0) := by
  have h1 : TensorProduct.assoc k (Fin (n + 1) → k) (Fin (n + 1) → k) k
      (FDComod.Hom.toLinearMap J.hom
        (Pi.basisFun k (Fin (n + 1)) 0 ⊗ₜ[k] Pi.basisFun k (Fin (n + 1)) 0) ⊗ₜ[k] (1 : k)) =
      TensorProduct.assoc k (Fin (n + 1) → k) (Fin (n + 1) → k) k
        ((c • (Pi.basisFun k (Fin (n + 1)) 0 ⊗ₜ[k] Pi.basisFun k (Fin (n + 1)) 0)) ⊗ₜ[k]
          (1 : k)) := by
    rw [← TensorProduct.smul_tmul', map_smul]
    exact h
  have h2 := congrArg (TensorProduct.rid k _) ((TensorProduct.assoc k _ _ _).injective h1)
  simpa only [TensorProduct.rid_tmul, one_smul] using h2

/-- **Uniqueness.** The Hecke algebras act on the tensor powers of the vector comodule in only one
way. -/
theorem unique (n : ℕ) (hq : IsGeneric ((q : k) ^ 2))
    (H : KazhdanWenzl.HeckeTower hq n (vectorComodule q n)) : H = vectorTower n hq := by
  have hop : H.op = heckeOperator q n := by
    ext1
    cases n with
    | zero =>
      exact FDComod.hom_ext (TensorProduct.ext (LinearMap.ext fun a => by
        rw [Subsingleton.elim a 0, map_zero, map_zero]))
    | succ n =>
      have ht := hq.one_add_ne_zero
      let T := HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := 2) (0 : Fin 1)
      obtain ⟨y, hy⟩ := heckeAction_surjective hq 2 (H.hom 2 T)
      obtain ⟨a, b, rfl⟩ := exists_two_strands y
      have hR : heckeAction q (n + 1) 2 T = (atPair (heckeOperator q (n + 1)) 1 0).hom :=
        heckeAction_T q (n + 1) 1 0
      have hR' : H.hom 2 T = (atPair H.op 1 0).hom := H.hom_T 1 0
      suffices h : H.hom 2 T = heckeAction q (n + 1) 2 T from
        hom_eq_of_atPair (hR'.symm.trans (h.trans hR))
      have hT : T * T = ((q : k) ^ 2 - 1) • T + (q : k) ^ 2 • 1 := by
        rw [HeckeAlgebraB.T_mul_self, Algebra.algebraMap_eq_smul_one]
      have hRq := congrArg (heckeAction q (n + 1) 2) hT
      have hRq' := congrArg (H.hom 2) hT
      simp only [map_mul, map_add, map_smul, map_one] at hRq hRq' hy
      have hv := cornerVector_ne_zero q n 2
      have eR : FDComod.Hom.toLinearMap (heckeAction q (n + 1) 2 T) (cornerVector q n 2) =
          (q : k) ^ 2 • cornerVector q n 2 := by
        rw [hR]
        refine atPair_cornerVector _ _ ?_ 1 0
        rw [toLinearMap_heckeOperator_hom]
        refine (VectorRMatrix.smul_jimboRMatrix_basis 0 0).trans ?_
        rw [VectorRMatrix.diagCoeff_of_eq rfl, VectorRMatrix.swapCoeff_of_eq rfl, zero_smul,
          add_zero]
      have eR' : FDComod.Hom.toLinearMap (H.hom 2 T) (cornerVector q n 2) =
          (a + b * (q : k) ^ 2) • cornerVector q n 2 := by
        rw [← hy, FDComod.toLinearMap_add, FDComod.toLinearMap_smul, FDComod.toLinearMap_smul,
          LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, eR, smul_smul, add_smul]
        rfl
      have hquad : (a + b * (q : k) ^ 2 - (q : k) ^ 2) * (a + b * (q : k) ^ 2 + 1) = 0 := by
        have h' : ((a + b * (q : k) ^ 2) * (a + b * (q : k) ^ 2)) • cornerVector q n 2 =
            (((q : k) ^ 2 - 1) * (a + b * (q : k) ^ 2) + (q : k) ^ 2) • cornerVector q n 2 := by
          have h := congrArg (fun f => FDComod.Hom.toLinearMap f (cornerVector q n 2)) hRq'
          rw [End.mul_def, FDComod.toLinearMap_comp, LinearMap.comp_apply, eR', map_smul, eR',
            smul_smul, FDComod.toLinearMap_add, FDComod.toLinearMap_smul, FDComod.toLinearMap_smul,
            LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, eR', smul_smul] at h
          rw [h, add_smul]
          rfl
        have := smul_left_injective k hv h'
        linear_combination this
      have hone : a + b * (q : k) ^ 2 = (q : k) ^ 2 := by
        rcases mul_eq_zero.1 hquad with h | h
        · exact sub_eq_zero.1 h
        · rw [eq_neg_of_add_eq_zero_left h, hR'] at eR'
          exact (op_cornerVector_ne hq H (op_of_atPair eR')).elim
      have hS : ∀ {A : Type u} [Ring A] [Algebra k A] {R : A},
          R * R = ((q : k) ^ 2 - 1) • R + (q : k) ^ 2 • 1 →
            (R - (q : k) ^ 2 • 1) * (R - (q : k) ^ 2 • 1) =
              -(1 + (q : k) ^ 2) • (R - (q : k) ^ 2 • 1) := fun {A} _ _ {R} hR => by
        simp only [sub_mul, mul_sub, hR, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
        module
      have hR₁ := hS hRq
      have hR₂ := hS hRq'
      have hab : H.hom 2 T - (q : k) ^ 2 • 1 =
          b • (heckeAction q (n + 1) 2 T - (q : k) ^ 2 • 1) := by
        rw [← hy, eq_sub_of_add_eq hone]
        module
      rw [hab, smul_mul_smul_comm, hR₁, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at hR₂
      have hcases : heckeAction q (n + 1) 2 T - (q : k) ^ 2 • 1 = 0 ∨ b = 1 := by
        rcases smul_eq_zero.1 hR₂ with h | h
        · have h' : b * (b - 1) * (1 + (q : k) ^ 2) = 0 := by linear_combination -h
          rcases mul_eq_zero.1 ((mul_eq_zero.1 h').resolve_right ht) with rfl | h
          · left
            rw [zero_smul] at hab
            have h0 : H.hom 2 (T - (q : k) ^ 2 • 1) = 0 := by
              rw [map_sub, map_smul, map_one, hab]
            have h1 := (heckeAction_eq_zero_iff hq 2 _).2 ((H.hom_eq_zero_iff 2 _).1 h0)
            rwa [map_sub, map_smul, map_one] at h1
          · exact Or.inr (sub_eq_zero.1 h)
        · exact Or.inl h
      refine (sub_left_inj (a := (q : k) ^ 2 • 1)).1 (hab.trans ?_)
      rcases hcases with h | rfl
      · rw [h, smul_zero]
      · rw [one_smul]
  exact KazhdanWenzl.HeckeTower.eq_of_op_eq (hop.trans (vectorTower_op n hq).symm)

end Published5.VectorTowerSanity
