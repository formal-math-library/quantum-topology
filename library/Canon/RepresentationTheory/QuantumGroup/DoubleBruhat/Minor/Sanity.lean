import Canon.RepresentationTheory.QuantumGroup.DoubleBruhat.Minor
import Mathlib.Algebra.Field.ZMod
import Canon.Skein.Stated.Basic

open Matrix MatrixGroups Matrix.SpecialLinearGroup

namespace DoubleBruhatMinor.Sanity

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

/-- The Coxeter system of type `A₁`. -/
abbrev cs1 : CoxeterSystem (CoxeterMatrix.A 1) (CoxeterMatrix.A 1).Group :=
  (CoxeterMatrix.A 1).toCoxeterSystem

/-- The Coxeter system of type `A₂`. -/
abbrev cs2 : CoxeterSystem (CoxeterMatrix.A 2) (CoxeterMatrix.A 2).Group :=
  (CoxeterMatrix.A 2).toCoxeterSystem

theorem units_one_ne_neg_one : (1 : ℤˣ) ≠ -1 := by decide

/-- The longest element of `A₁` has length one. -/
theorem length_longestElement_A1 : cs1.length cs1.longestElement = 1 := by
  apply le_antisymm
  · obtain ⟨ω, hω, heq⟩ := cs1.exists_isReduced cs1.longestElement
    rw [heq, hω]
    exact isReduced_length_le_one cs1 ω hω
  · have := (Finite.exists_max cs1.length).choose_spec (cs1.simple 0)
    rw [cs1.length_simple] at this
    exact this

/-- The standard representation of `SL₂(K)` on `K²`. -/
def stdRep : Representation K SL(2, K) (Fin 2 → K) where
  toFun g := Matrix.mulVecLin (g : Matrix (Fin 2) (Fin 2) K)
  map_one' := by ext v i; simp
  map_mul' g h := by ext v i; simp

theorem stdRep_apply (g : SL(2, K)) (w : Fin 2 → K) :
    stdRep g w = (g : Matrix (Fin 2) (Fin 2) K) *ᵥ w := rfl

/-- The standard representation of `SL₂(K)` on `K²` is irreducible. -/
theorem stdRep_isIrreducible : (stdRep (K := K)).IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h :
    (⊥ : Submodule K (Fin 2 → K)) = ⊤)⟩
  eq_bot_or_eq_top σ := by
    rw [or_iff_not_imp_left]
    intro hσ
    have hS : σ.toSubmodule ≠ ⊥ := fun h => hσ (Subrepresentation.toSubmodule_injective h)
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hS
    have he0 : (Pi.single 0 1 : Fin 2 → K) ∈ σ.toSubmodule := by
      by_cases h1 : w 1 = 0
      · have h0 : w 0 ≠ 0 := fun h0 => hw0 (by ext i; fin_cases i <;> simp [h0, h1])
        convert σ.toSubmodule.smul_mem (w 0)⁻¹ hw using 1
        ext i; fin_cases i <;> simp [h0, h1]
      · convert σ.toSubmodule.smul_mem (w 1)⁻¹
          (σ.toSubmodule.sub_mem (σ.apply_mem_toSubmodule (upperUnipotent 1) hw) hw) using 1
        ext i; fin_cases i <;>
          simp [stdRep_apply, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail, h1]
    have he1 : (Pi.single 1 1 : Fin 2 → K) ∈ σ.toSubmodule := by
      convert σ.toSubmodule.sub_mem (σ.apply_mem_toSubmodule (lowerUnipotent 1) he0) he0 using 1
      ext i; fin_cases i <;> simp [stdRep_apply]
    refine Subrepresentation.toSubmodule_injective ?_
    show σ.toSubmodule = ⊤
    refine eq_top_iff.mpr fun v _ => ?_
    have hv : v = v 0 • (Pi.single 0 1 : Fin 2 → K) + v 1 • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    rw [hv]
    exact add_mem (σ.toSubmodule.smul_mem _ he0) (σ.toSubmodule.smul_mem _ he1)

theorem diagonalUnit_mul_weylElement (t : Kˣ) :
    diagonalUnit t * (weylElement : SL(2, K)) = weylElement * diagonalUnit t⁻¹ := by
  ext i j
  rw [coe_mul, coe_mul, weylElement_coe]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `x = (x₂₁/x₁₁ lower) · diag(x₁₁, x₁₁⁻¹) · (x₁₂/x₁₁ upper)` when `x₁₁ ≠ 0`. -/
theorem eq_gaussian_sl2 (x : SL(2, K)) (hx : (x : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0) :
    x = lowerUnipotent ((x : Matrix (Fin 2) (Fin 2) K) 1 0 / (x : Matrix (Fin 2) (Fin 2) K) 0 0) *
      diagonalUnit (Units.mk0 _ hx) *
      upperUnipotent ((x : Matrix (Fin 2) (Fin 2) K) 0 1 / (x : Matrix (Fin 2) (Fin 2) K) 0 0) := by
  have hdet := x.2
  rw [det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals first | (field_simp; done) | (field_simp; linear_combination hdet)

/-- `x = s̄ · diag(x₂₁, x₂₁⁻¹) · (x₂₂/x₂₁ upper)` when `x₁₁ = 0`. -/
theorem eq_weylElement_sl2 (x : SL(2, K)) (hx : (x : Matrix (Fin 2) (Fin 2) K) 0 0 = 0)
    (h10 : (x : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0) :
    x = weylElement * diagonalUnit (Units.mk0 _ h10) *
      upperUnipotent ((x : Matrix (Fin 2) (Fin 2) K) 1 1 / (x : Matrix (Fin 2) (Fin 2) K) 1 0) := by
  have hdet := x.2
  rw [det_fin_two, hx, zero_mul, zero_sub] at hdet
  ext i j
  rw [coe_mul, coe_mul, weylElement_coe]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx]
  all_goals first | (field_simp; done) | (field_simp; linear_combination hdet) |
    (field_simp; linear_combination -hdet)

theorem two_units_sq_ne_one : ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ^ 2 ≠ 1 := by
  norm_num

/-- Over an infinite field some unit `t` has `t² ≠ 1` (any `t ∉ {0, 1, -1}`). -/
theorem exists_units_sq_ne_one [Infinite K] : ∃ t : Kˣ, (t : K) ^ 2 ≠ 1 := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact ⟨Units.mk0 x hx.1, by simp [sq_eq_one_iff, hx.2.1, hx.2.2]⟩

/-- Characterisation (5.5): `v_{>0}` multiplies the `v`-letters in decreasing order:
for `i = (1̄, 2̄)` in type `A₂`, `v_{>0} = s₂ s₁` (`≠ s₁ s₂`). -/
theorem suffixProdV_A2 :
    DoubleWord.suffixProdV cs2 [((1 : ℤˣ), (0 : Fin 2)), (1, 1)] 0 =
      cs2.simple 1 * cs2.simple 0 := by
  simp [DoubleWord.suffixProdV]

/-- Characterisation (5.4): `u_{≤k}` multiplies the `u`-letters (`ε = -1`) among the first `k`
in increasing order: for `i = (1, 2̄, 2)`, `u_{≤3} = s₁ s₂`, `u_{≤2} = s₁`. -/
theorem prefixProdU_A2 :
    DoubleWord.prefixProdU cs2 [((-1 : ℤˣ), (0 : Fin 2)), (1, 1), (-1, 1)] 3 =
        cs2.simple 0 * cs2.simple 1 ∧
      DoubleWord.prefixProdU cs2 [((-1 : ℤˣ), (0 : Fin 2)), (1, 1), (-1, 1)] 2 = cs2.simple 0 := by
  simp [DoubleWord.prefixProdU]

/-- Degenerate case `k ∈ -[1, r]` (`k = 0`): `u_{≤0} = e` and `v_{>0} = v⁻¹`, `v` the product of
the `v`-letters in order, for every double word. -/
theorem prefixProdU_zero_suffixProdV_zero {I W : Type*} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (i : DoubleWord I) :
    DoubleWord.prefixProdU cs i 0 = 1 ∧ DoubleWord.suffixProdV cs i 0 =
      (((i.filter fun a => a.1 = 1).map fun a => cs.simple a.2).prod)⁻¹ := by
  refine ⟨by simp [DoubleWord.prefixProdU], ?_⟩
  simp only [DoubleWord.suffixProdV, List.drop_zero]
  generalize i.filter (fun a => a.1 = 1) = L
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, _root_.mul_inv_rev, cs.inv_simple]

theorem pi_single_fin_one (j : Fin 1) : (Pi.single j 1 : Fin 1 → ℤ) 0 = 1 := by
  obtain rfl := Subsingleton.elim j 0; simp

/-- Agreement of `Kauffman.cMatrix` with Costantino–Lê's constants `C_{νν′}` (§2.6, eq. (11)):
with `ω = q^{1/2}` and `C_{νν′} = cMatrix ω ν′ ν`, one has `C_{++} = C_{−−} = 0`,
`C_{−+} = q^{−1/2}` and `C_{+−} = −q^{−5/2}`.
Catalogue: qt-def-constants-c. -/
theorem cMatrix_agreement {R : Type*} [CommRing R] (ω : Rˣ) :
    Kauffman.cMatrix R ω 1 1 = 0 ∧ Kauffman.cMatrix R ω (-1) (-1) = 0 ∧
      Kauffman.cMatrix R ω 1 (-1) = ↑ω⁻¹ ∧ Kauffman.cMatrix R ω (-1) 1 = -↑(ω⁻¹ ^ 5) := by
  have h : (1 : ℤˣ) ≠ -1 := Int.units_ne_iff_eq_neg.mpr rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Kauffman.cMatrix, h, h.symm]

end DoubleBruhatMinor.Sanity
