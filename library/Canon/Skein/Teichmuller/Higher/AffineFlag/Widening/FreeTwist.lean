import Canon.Skein.Teichmuller.Higher.ModuliSpace
import Mathlib.Algebra.Field.Rat

noncomputable section

namespace AffineFlagFreeTwist

open Matrix MatrixGroups Matrix.SpecialLinearGroup HigherTeichmuller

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

instance finite_A1 : Finite (CoxeterMatrix.A 1).Group := by
  let cs := (CoxeterMatrix.A 1).toCoxeterSystem
  refine Finite.of_surjective (fun b : Bool => if b then cs.simple 0 else 1) fun w => ?_
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  match ω, isReduced_length_le_one cs ω hω with
  | [], _ => exact ⟨false, rfl⟩
  | [i], _ => exact ⟨true, by simp [cs.wordProd_singleton, Subsingleton.elim i 0]⟩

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

abbrev csA1 : CoxeterSystem (CoxeterMatrix.A 1) (CoxeterMatrix.A 1).Group :=
  (CoxeterMatrix.A 1).toCoxeterSystem

def loopPair (h : Unit × Fin 3) : Unit × Fin 3 := (h.1, ![1, 0, 2] h.2)

def loopGraph : TrivalentRibbonGraph where
  Vertex := Unit
  pair := loopPair
  pair_involutive h := by
    obtain ⟨⟨⟩, i⟩ := h
    fin_cases i <;> rfl

def trivialConn : TrivalentRibbonGraph.Connection (SL(2, ℚ)) loopGraph 1 where
  transport _ := 1
  transport_pair _ _ := by simp
  transport_leg _ _ := rfl

theorem edgeOf_one_eq_edgeOf_zero :
    loopGraph.edgeOf ((), 1) = loopGraph.edgeOf ((), 0) :=
  Subtype.ext (show ({((), 1), ((), 0)} : Finset (Unit × Fin 3)) = {((), 0), ((), 1)} from
    Finset.pair_comm _ _)

abbrev uOne : SL(2, ℚ) := upperUnipotent 1

abbrev sOne : SL(2, ℚ) := weylElement

theorem uOne_coe : ((uOne : SL(2, ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 1; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem uOne_sOne_coe :
    ((uOne * sOne : SL(2, ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) = !![1, -1; 1, 0] := by
  rw [coe_mul, uOne_coe, weylElement_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

def genConn : TrivalentRibbonGraph.Connection (SL(2, ℚ)) loopGraph 1 where
  transport h := ![uOne, uOne⁻¹, 1] h.2
  transport_pair h hh := by
    obtain ⟨⟨⟩, i⟩ := h
    fin_cases i
    · exact inv_mul_cancel uOne
    · exact mul_inv_cancel uOne
    · exact absurd rfl hh
  transport_leg h hh := by
    obtain ⟨⟨⟩, i⟩ := h
    fin_cases i
    · exact absurd hh (by decide)
    · exact absurd hh (by decide)
    · rfl

abbrev vtx : loopGraph.Vertex := ()

theorem edgeOf_vtx_one :
    loopGraph.edgeOf (vtx, 1) = loopGraph.edgeOf (vtx, 0) :=
  Subtype.ext (show ({(vtx, 1), (vtx, 0)} : Finset (loopGraph.Vertex × Fin 3)) =
    {(vtx, 0), (vtx, 1)} from Finset.pair_comm _ _)

end AffineFlagFreeTwist
