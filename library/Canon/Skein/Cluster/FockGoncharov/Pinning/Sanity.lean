import Canon.Skein.Cluster.FockGoncharov.Pinning
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic

namespace Pinning.Sanity

open Matrix MatrixGroups Matrix.SpecialLinearGroup

variable {K : Type*} [Field K]

theorem mem_upperBorel {g : SL(2, K)} :
    g ∈ upperBorel ↔ (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := by
  change (g : Matrix (Fin 2) (Fin 2) K).BlockTriangular id ↔ _
  refine ⟨fun h => @h 1 0 (by decide), fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

theorem mem_lowerBorel {g : SL(2, K)} :
    g ∈ lowerBorel ↔ (g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
  change (g : Matrix (Fin 2) (Fin 2) K).BlockTriangular OrderDual.toDual ↔ _
  refine ⟨fun h => @h 0 1 (OrderDual.toDual_lt_toDual.mpr (by decide)), fun h i j hij => ?_⟩
  rw [OrderDual.toDual_lt_toDual] at hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem mem_unipotentPos {g : SL(2, K)} :
    g ∈ unitriangularSubgroup id Function.injective_id ↔ (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) K) 0 0 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := congrFun ((diagonalHom id Function.injective_id).mem_ker.mp hx)
    exact ⟨mem_upperBorel.mp x.2, h 0, h 1⟩
  · rintro ⟨h10, h00, h11⟩
    refine ⟨⟨g, mem_upperBorel.mpr h10⟩, (MonoidHom.mem_ker).mpr ?_, rfl⟩
    funext i; fin_cases i
    exacts [h00, h11]

theorem mem_unipotentNeg {g : SL(2, K)} :
    g ∈ unitriangularSubgroup (OrderDual.toDual : Fin 2 → (Fin 2)ᵒᵈ)
      OrderDual.toDual.injective ↔ (g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) K) 0 0 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := congrFun ((diagonalHom _ OrderDual.toDual.injective).mem_ker.mp hx)
    exact ⟨mem_lowerBorel.mp x.2, h 0, h 1⟩
  · rintro ⟨h01, h00, h11⟩
    refine ⟨⟨g, mem_lowerBorel.mpr h01⟩, (MonoidHom.mem_ker).mpr ?_, rfl⟩
    funext i; fin_cases i
    exacts [h00, h11]

theorem mem_cartan {g : SL(2, K)} : g ∈ (upperBorel ⊓ lowerBorel : Subgroup (SL(2, K))) ↔
    (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
  rw [Subgroup.mem_inf, mem_upperBorel, mem_lowerBorel]

/-- `y(1) x(-1) y(1) = (0 -1; 1 0)`, the matrix the source gives for `s_i` (characterisation). -/
theorem weylElement_coe :
    ((weylElement : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weylElement, Matrix.mul_apply, Fin.sum_univ_two]

theorem upper_mul_upper (a b : K) :
    upperUnipotent a * upperUnipotent b = upperUnipotent (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem upper_zero : upperUnipotent (0 : K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every element of `SL₂(K)` is a product of diagonal, upper and lower unipotent elements. -/
theorem sl2_closure {S : Subgroup (SL(2, K))} (hU : ∀ a, upperUnipotent a ∈ S)
    (hL : ∀ b, lowerUnipotent b ∈ S) (hD : ∀ t, diagonalUnit t ∈ S) (g : SL(2, K)) :
    g ∈ S := by
  have key : ∀ g : SL(2, K), (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 → g ∈ S := by
    intro g hg
    have hdet := g.2
    rw [det_fin_two] at hdet
    have : g = lowerUnipotent
          ((g : Matrix (Fin 2) (Fin 2) K) 1 0 / (g : Matrix (Fin 2) (Fin 2) K) 0 0) *
        diagonalUnit (Units.mk0 _ hg) * upperUnipotent
          ((g : Matrix (Fin 2) (Fin 2) K) 0 1 / (g : Matrix (Fin 2) (Fin 2) K) 0 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      all_goals first | (field_simp; done) | (field_simp; linear_combination hdet)
    rw [this]
    exact mul_mem (mul_mem (hL _) (hD _)) (hU _)
  by_cases h : (g : Matrix (Fin 2) (Fin 2) K) 0 0 = 0
  · have hdet := g.2
    rw [det_fin_two, h] at hdet
    have hc : ((upperUnipotent 1 * g : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, h]
      intro h10; simp [h10] at hdet
    have hg : upperUnipotent (-1) * (upperUnipotent 1 * g) = g := by
      rw [← mul_assoc, upper_mul_upper, neg_add_cancel, upper_zero, one_mul]
    rw [← hg]
    exact mul_mem (hU _) (key _ hc)
  · exact key g h

theorem weylElement_sq_coe :
    ((weylElement : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) ^ 2 = -1 := by
  rw [weylElement_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- In type `A₁`, a word whose product of `s_0 = (0 -1; 1 0)` is diagonal is trivial in `W`. -/
theorem weyl_injective_sl2 (ω : List (Fin 1))
    (h : (ω.map fun _ => (MonoidHom.id (SL(2, K))) weylElement).prod ∈
      (upperBorel ⊓ lowerBorel : Subgroup (SL(2, K)))) :
    (CoxeterMatrix.A 1).toCoxeterSystem.wordProd ω = 1 := by
  let cs := (CoxeterMatrix.A 1).toCoxeterSystem
  have hw : ∀ ω : List (Fin 1), cs.wordProd ω = cs.simple 0 ^ ω.length := by
    intro ω
    induction ω with
    | nil => simp
    | cons i ω ih =>
      rw [cs.wordProd_cons, ih, Subsingleton.elim i 0, List.length_cons, pow_succ']
  simp only [MonoidHom.id_apply, List.map_const', List.prod_replicate] at h
  rw [hw]
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' ω.length
  · rw [hk, pow_mul, cs.simple_sq, one_pow]
  · exfalso
    rw [hk] at h
    have hm := (mem_cartan.mp h).1
    rw [coe_pow, pow_succ, pow_mul, weylElement_sq_coe, weylElement_coe] at hm
    rcases neg_one_pow_eq_or (Matrix (Fin 2) (Fin 2) K) k with h1 | h1 <;> rw [h1] at hm <;>
      simp at hm

theorem unipotentPos_inf_cartan : (unitriangularSubgroup id Function.injective_id :
    Subgroup (SL(2, K))) ⊓ (upperBorel ⊓ lowerBorel) = ⊥ := by
  refine eq_bot_iff.mpr fun g hg => ?_
  obtain ⟨g10, g00, g11⟩ := mem_unipotentPos.mp hg.1
  obtain ⟨-, g01⟩ := mem_cartan.mp hg.2
  rw [Subgroup.mem_bot]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g10, g00, g11, g01]

theorem unipotentNeg_inf_cartan : (unitriangularSubgroup (OrderDual.toDual : Fin 2 → (Fin 2)ᵒᵈ)
    OrderDual.toDual.injective : Subgroup (SL(2, K))) ⊓ (upperBorel ⊓ lowerBorel) = ⊥ := by
  refine eq_bot_iff.mpr fun g hg => ?_
  obtain ⟨g01, g00, g11⟩ := mem_unipotentNeg.mp hg.1
  obtain ⟨g10, -⟩ := mem_cartan.mp hg.2
  rw [Subgroup.mem_bot]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g10, g00, g11, g01]

theorem upperBorel_le_normalizer : (upperBorel : Subgroup (SL(2, K))) ≤ Subgroup.normalizer
    ((unitriangularSubgroup id Function.injective_id : Subgroup (SL(2, K))) : Set (SL(2, K))) := by
  refine (Subgroup.normal_subgroupOf_iff_le_normalizer ?_).mp ?_
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · rw [unitriangularSubgroup, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
    infer_instance

theorem lowerBorel_le_normalizer : (lowerBorel : Subgroup (SL(2, K))) ≤ Subgroup.normalizer
    ((unitriangularSubgroup (OrderDual.toDual : Fin 2 → (Fin 2)ᵒᵈ) OrderDual.toDual.injective :
      Subgroup (SL(2, K))) : Set (SL(2, K))) := by
  refine (Subgroup.normal_subgroupOf_iff_le_normalizer ?_).mp ?_
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · rw [unitriangularSubgroup, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
    infer_instance

theorem upperBorel_eq_sup : (upperBorel : Subgroup (SL(2, K))) =
    upperBorel ⊓ lowerBorel ⊔ unitriangularSubgroup id Function.injective_id := by
  refine le_antisymm (fun g hg => ?_) (sup_le inf_le_left fun _ ⟨x, _, hx⟩ => hx ▸ x.2)
  have g10 := mem_upperBorel.mp hg
  have hdet := g.2
  rw [det_fin_two, g10, mul_zero, sub_zero] at hdet
  have h0 : (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have h11 : ((g : Matrix (Fin 2) (Fin 2) K) 0 0)⁻¹ = (g : Matrix (Fin 2) (Fin 2) K) 1 1 :=
    inv_eq_of_mul_eq_one_right hdet
  have : g = diagonalUnit (Units.mk0 _ h0) * upperUnipotent
      ((g : Matrix (Fin 2) (Fin 2) K) 0 1 * (g : Matrix (Fin 2) (Fin 2) K) 1 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, g10, h11]
    linear_combination (-(g : Matrix (Fin 2) (Fin 2) K) 0 1) * hdet
  rw [this]
  exact mul_mem (Subgroup.mem_sup_left (mem_cartan.mpr (by simp)))
    (Subgroup.mem_sup_right (mem_unipotentPos.mpr (by simp)))

theorem lowerBorel_eq_sup : (lowerBorel : Subgroup (SL(2, K))) = upperBorel ⊓ lowerBorel ⊔
    unitriangularSubgroup (OrderDual.toDual : Fin 2 → (Fin 2)ᵒᵈ) OrderDual.toDual.injective := by
  refine le_antisymm (fun g hg => ?_) (sup_le inf_le_right fun _ ⟨x, _, hx⟩ => hx ▸ x.2)
  have g01 := mem_lowerBorel.mp hg
  have hdet := g.2
  rw [det_fin_two, g01, zero_mul, sub_zero] at hdet
  have h0 : (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have h11 : ((g : Matrix (Fin 2) (Fin 2) K) 0 0)⁻¹ = (g : Matrix (Fin 2) (Fin 2) K) 1 1 :=
    inv_eq_of_mul_eq_one_right hdet
  have : g = lowerUnipotent
      ((g : Matrix (Fin 2) (Fin 2) K) 1 0 * (g : Matrix (Fin 2) (Fin 2) K) 1 1) *
      diagonalUnit (Units.mk0 _ h0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, g01, h11]
    linear_combination (-(g : Matrix (Fin 2) (Fin 2) K) 1 0) * hdet
  rw [this]
  exact mul_mem (Subgroup.mem_sup_right (mem_unipotentNeg.mpr (by simp)))
    (Subgroup.mem_sup_left (mem_cartan.mpr (by simp)))

/-- In a Coxeter group of type `A₁`, reduced words have length at most one. -/
theorem isReduced_length_le_one {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 1) W)
    (ω : List (Fin 1)) (h : cs.IsReduced ω) : ω.length ≤ 1 := by
  match ω, h with
  | [], _ => simp
  | [_], _ => simp
  | i :: j :: rest, h =>
    have hij : cs.wordProd (i :: j :: rest) = cs.wordProd rest := by
      rw [Subsingleton.elim j i, cs.wordProd_cons, cs.wordProd_cons, ← mul_assoc,
        cs.simple_mul_simple_self, one_mul]
    have := cs.length_wordProd_le rest
    rw [← hij, h] at this
    simp at this

/-- The Coxeter group of type `A₁` is finite. -/
instance finite_A1 : Finite (CoxeterMatrix.A 1).Group := by
  let cs := (CoxeterMatrix.A 1).toCoxeterSystem
  refine Finite.of_surjective (fun b : Bool => if b then cs.simple 0 else 1) fun w => ?_
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  match ω, isReduced_length_le_one cs ω hω with
  | [], _ => exact ⟨false, rfl⟩
  | [i], _ => exact ⟨true, by simp [cs.wordProd_singleton, Subsingleton.elim i 0]⟩

/-- The diagonal subgroup of `SL₂(K)` is generated by the `diagonalUnit t`. -/
theorem cartan_eq_closure : (upperBorel ⊓ lowerBorel : Subgroup (SL(2, K))) =
    Subgroup.closure
      (⋃ _ : Fin 1, Set.range fun t => (MonoidHom.id (SL(2, K))) (diagonalUnit t)) := by
  refine le_antisymm (fun g hg => ?_) ((Subgroup.closure_le _).mpr ?_)
  · obtain ⟨g10, g01⟩ := mem_cartan.mp hg
    have hdet := g.2
    rw [det_fin_two, g10, g01, mul_zero, sub_zero] at hdet
    have h0 : (g : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have h11 : ((g : Matrix (Fin 2) (Fin 2) K) 0 0)⁻¹ = (g : Matrix (Fin 2) (Fin 2) K) 1 1 :=
      inv_eq_of_mul_eq_one_right hdet
    have : g = diagonalUnit (Units.mk0 _ h0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [g10, g01, h11]
    rw [this]
    exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨0, _, rfl⟩)
  · rintro _ hx
    obtain ⟨-, t, rfl⟩ := Set.mem_iUnion.mp hx
    exact mem_cartan.mpr (by simp)

/-- In rank one the coroot product is `diagonalUnit`, which is injective. -/
theorem coroot_prod_injective_sl2 (l : List (Fin 1)) (hl : l.Nodup) (t : Fin 1 → Kˣ)
    (h : (l.map fun i => (MonoidHom.id (SL(2, K))) (diagonalUnit (t i))).prod = 1) :
    ∀ i ∈ l, t i = 1 := by
  match l, hl with
  | [], _ => simp
  | [j], _ =>
    intro i hi
    rw [List.mem_singleton] at hi
    subst hi
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      MonoidHom.id_apply] at h
    ext
    simpa using congrArg (fun g : SL(2, K) => (g : Matrix (Fin 2) (Fin 2) K) 0 0) h
  | j :: k :: _, hl =>
    exact ((List.nodup_cons.mp hl).1 (by rw [Subsingleton.elim j k]; simp)).elim

/-- `diagonalUnit (-1) = -1` is central in `SL₂(K)`. -/
theorem diagonalUnit_neg_one_commute (g : SL(2, K)) : Commute (diagonalUnit (-1)) g := by
  show diagonalUnit (-1) * g = g * diagonalUnit (-1)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The central element `(-1, -1)` of `SL₂(K) × SL₂(K)`. -/
def negOnePair : SL(2, K) × SL(2, K) := (diagonalUnit (-1), diagonalUnit (-1))

/-- The subgroup `⟨(-1, -1)⟩` of `SL₂(K) × SL₂(K)`. -/
def negOnePairSubgroup : Subgroup (SL(2, K) × SL(2, K)) := Subgroup.zpowers negOnePair

instance : (negOnePairSubgroup (K := K)).Normal where
  conj_mem n hn g := by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    have hc : Commute negOnePair g :=
      Prod.ext (diagonalUnit_neg_one_commute g.1) (diagonalUnit_neg_one_commute g.2)
    rw [← (hc.zpow_left k).eq, mul_inv_cancel_right]
    exact hn

/-- `(SL₂(K) × SL₂(K))/⟨(-1, -1)⟩`; over `ℂ` this is `SO₄(ℂ)`, which is not simply connected. -/
abbrev SL2PairQuot (K : Type*) [Field K] := (SL(2, K) × SL(2, K)) ⧸ negOnePairSubgroup (K := K)

/-- The factor inclusions `SL₂(K) → (SL₂(K) × SL₂(K))/⟨(-1, -1)⟩`. -/
def factorHom : Fin 2 → SL(2, K) →* SL2PairQuot K :=
  ![(QuotientGroup.mk' _).comp (MonoidHom.inl _ _), (QuotientGroup.mk' _).comp (MonoidHom.inr _ _)]

/-- Agreement: over a field, `diagonalUnit t` is Mathlib's `SpecialLinearGroup.diag2 t`. -/
theorem diagonalUnit_eq_diag2 (t : Kˣ) : diagonalUnit t = diag2 (t : K) t.ne_zero := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2_coe']

/-- The transpose, as an antiautomorphism of `SL₂(K)`. -/
def transposeAnti : SL(2, K) ≃* SL(2, K)ᵐᵒᵖ where
  toFun g := MulOpposite.op g.transpose
  invFun g := g.unop.transpose
  left_inv g := by ext; rfl
  right_inv g := MulOpposite.unop_injective (by ext; rfl)
  map_mul' g h := by
    apply MulOpposite.unop_injective
    ext i j
    change ((g : Matrix (Fin 2) (Fin 2) K) * (h : Matrix (Fin 2) (Fin 2) K))ᵀ i j =
      ((h : Matrix (Fin 2) (Fin 2) K)ᵀ * (g : Matrix (Fin 2) (Fin 2) K)ᵀ) i j
    rw [Matrix.transpose_mul]

theorem mem_of_mul_mem_of_mem {S : Subgroup (SL(2, K))} {a b c d : SL(2, K)}
    (h : a * b * c * d ∈ S) (ha : a ∈ S) (hc : c ∈ S) (hd : d ∈ S) : b ∈ S := by
  have : b = a⁻¹ * (a * b * c * d) * d⁻¹ * c⁻¹ := by group
  rw [this]
  exact mul_mem (mul_mem (mul_mem (inv_mem ha) h) (inv_mem hd)) (inv_mem hc)

/-- Guard (the `choose_spec` of the definition): the chosen `w₀` has maximal length, i.e.
`ℓ(w) ≤ ℓ(w₀)` for every `w` of the finite Coxeter group.
Catalogue: qt-con-the-element-s-g-as-the-square-of-the-standard-representative. -/
theorem longestElement_length_max {B W : Type*} [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) : cs.length w ≤ cs.length cs.longestElement := by
  unfold CoxeterSystem.longestElement
  generalize_proofs h
  exact h.choose_spec w

/-- `y(1) x(-1) y(1) = (0 -1; 1 0)` over `ℚ`: fails under a sign flip of `x` or of `y`,
and under `x(1) y(-1) x(1)`.
Catalogue: qt-con-standard-representatives-of-weyl-group-elements-via-a-pinnin. -/
theorem weylElement_coe_rat :
    ((weylElement : SL(2, ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) = !![0, -1; 1, 0] :=
  weylElement_coe

/-- The corner entry of `diagonalUnit 2` over `ℚ` is `2`: fails under the inverse coroot
`diag(t⁻¹, t)`.
Catalogue: qt-def-pinning-pinglage. -/
theorem diagonalUnit_two_rat :
    ((diagonalUnit (Units.mk0 (2 : ℚ) two_ne_zero) : SL(2, ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 =
      2 := by
  simp

/-- `ℓ(w₀) = 1` in `W(A₁)`: fails when `w₀` is chosen of minimal length.
Catalogue: qt-con-the-element-s-g-as-the-square-of-the-standard-representative. -/
theorem length_longestElement_A1 [Finite (CoxeterMatrix.A 1).Group] :
    (CoxeterMatrix.A 1).toCoxeterSystem.length
      (CoxeterMatrix.A 1).toCoxeterSystem.longestElement = 1 := by
  let cs := (CoxeterMatrix.A 1).toCoxeterSystem
  refine le_antisymm ?_ ?_
  · obtain ⟨ω, hω, heq⟩ := cs.exists_isReduced cs.longestElement
    rw [heq, hω]; exact isReduced_length_le_one cs ω hω
  · exact (cs.length_simple 0).ge.trans (longestElement_length_max cs _)

/-- A function that is polynomial in `a` and in `1 / a` is constant. -/
theorem eval_eq_eval_zero [Infinite K] {P Q : Polynomial K}
    (h : ∀ a : K, a ≠ 0 → P.eval a = Q.eval a⁻¹) (a : K) : P.eval a = P.eval 0 := by
  have key : P * Polynomial.X ^ Q.natDegree = Q.reverse := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.finite_singleton (0 : K)).infinite_compl.mono fun a ha => ?_)
    have ha : a ≠ 0 := ha
    have := invertibleOfNonzero (inv_ne_zero ha)
    have hQ := Polynomial.eval₂_reverse_mul_pow (RingHom.id K) a⁻¹ Q
    rw [invOf_eq_inv, inv_inv, Polynomial.eval₂_id, Polynomial.eval₂_id, ← h a ha] at hQ
    change (P * Polynomial.X ^ Q.natDegree).eval a = Q.reverse.eval a
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hQ, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ ha, one_pow, mul_one]
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · have hd := key ▸ Q.reverse_natDegree_le
    rw [Polynomial.natDegree_mul_X_pow _ hP] at hd
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (by omega : P.natDegree ≤ 0)),
      Polynomial.eval_C, Polynomial.eval_C]

/-- For `b ≠ 0` the upper unipotent lies in the big cell of the lower triangular subgroup. -/
theorem upper_mul_lower_mul_diagonal (b : Kˣ) :
    upperUnipotent (b : K) * lowerUnipotent (-(b : K)⁻¹) * diagonalUnit (-b) =
      weylElement * upperUnipotent (-(b : K)⁻¹) := by
  ext r c
  simp only [coe_mul, weylElement_coe, coe_upperUnipotent, coe_lowerUnipotent, coe_diagonalUnit]
  fin_cases r <;> fin_cases c <;> simp

end Pinning.Sanity
