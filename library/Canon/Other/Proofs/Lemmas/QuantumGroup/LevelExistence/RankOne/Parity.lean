import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Tilting
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Parity

/-!
# Parity of the weights of Weyl modules of `sl₂`

The root lattice of `sl₂` consists of the even weights, and the weights of the Weyl module of
weight `a` have the parity of `a`.

## Main results

* `Canon.Sl2Level.weightsIn_weyl_iff`, `Canon.Sl2Level.weightSpace_weyl_eq_bot`.
-/

noncomputable section

open CategoryTheory

namespace Canon.Sl2Level

open LusztigSpecialisation
open CartanDatum (typeA)

/-- The root lattice of `sl₂` consists of the even weights. -/
theorem mem_rootWeights_typeA_one {μ : Fin 1 → ℤ} : μ ∈ (typeA 1).rootWeights ↔ Even (μ 0) := by
  have hr : Set.range (typeA 1).weightLattice.root = {![2]} := by
    rw [Set.range_unique]
    congr 1
    funext i
    fin_cases i
    simp [CartanDatum.weightLattice, typeA, CartanMatrix.A]
  rw [CartanDatum.rootWeights, hr, AddSubgroup.mem_closure_singleton]
  exact ⟨fun ⟨n, hn⟩ => ⟨n, by rw [← hn]; simp; ring⟩,
    fun ⟨n, hn⟩ => ⟨n, funext fun i => by fin_cases i; simp [hn]; ring⟩⟩

/-- The sign of a weight is one exactly on the root lattice. -/
theorem paritySign_eq_one_iff {μ : Fin 1 → ℤ} :
    paritySign ℂ μ = 1 ↔ μ ∈ (typeA 1).rootWeights := by
  rw [mem_rootWeights_typeA_one, paritySign, Units.val_zpow_eq_zpow_val, Units.val_neg,
    Units.val_one]
  rcases Int.even_or_odd (μ 0) with h | h
  · simp [h, h.neg_one_zpow]
  · simp only [h.neg_one_zpow, Int.not_even_iff_odd.2 h, iff_false]
    norm_num

variable {k : ℕ}

/-- On the Weyl module of weight `a` the parity of weights is `(-1) ^ a`. -/
theorem paritySign_eq_of_mem_weightSpace {a : ℕ} {ha : a < k + 2} {μ : Fin 1 → ℤ}
    {x : (weyl k a ha).obj} (hx : x ∈ weightSpace (typeA 1) (param k) (weyl k a ha).obj μ)
    (hx0 : x ≠ 0) : paritySign ℂ μ = (-1 : ℂ) ^ a := by
  have h : (parityIso (weyl k a ha)).hom = ((-1 : ℂ) ^ a) • 𝟙 _ := by
    refine ObjectProperty.hom_ext _ (moduleMap_injective (rankOneWeyl_linearMap_ext ?_))
    have e : tiltingMap (parityIso (weyl k a ha)).hom (rankOneTop (param k) a) =
        ((-1 : ℂ) ^ a) • rankOneTop (param k) a := by
      rw [tiltingMap_parityIso (X := weyl k a ha) (rankOneTop_mem (a : ℕ))]
      simp [paritySign]
      rfl
    exact e
  exact smul_left_injective ℂ hx0
    ((tiltingMap_parityIso hx).symm.trans (congrArg (fun f => tiltingMap f x) h))

/-- The Weyl module of even weight has all its weights in the root lattice. -/
theorem weightsIn_weyl_of_even {a : ℕ} {ha : a < k + 2} (h : Even a) :
    weightsIn (typeA 1) (param k) ((typeA 1).rootWeights : Set (Fin 1 → ℤ)) (weyl k a ha) := by
  intro μ hμ
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hμ
  rw [SetLike.mem_coe, ← paritySign_eq_one_iff, paritySign_eq_of_mem_weightSpace hx hx0,
    h.neg_one_pow]

/-- The Weyl module of odd weight has no weight in the root lattice. -/
theorem weightSpace_weyl_eq_bot {a : ℕ} {ha : a < k + 2} (h : Odd a) {μ : Fin 1 → ℤ}
    (hμ : μ ∈ (typeA 1).rootWeights) :
    weightSpace (typeA 1) (param k) (weyl k a ha).obj μ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  have e := paritySign_eq_of_mem_weightSpace hx hx0
  rw [paritySign_eq_one_iff.2 hμ, h.neg_one_pow] at e
  norm_num at e

/-- The weights of the Weyl module of weight `a` lie in the root lattice exactly when `a` is
even. -/
theorem weightsIn_weyl_iff {a : ℕ} {ha : a < k + 2} :
    weightsIn (typeA 1) (param k) ((typeA 1).rootWeights : Set (Fin 1 → ℤ)) (weyl k a ha) ↔
      Even a := by
  refine ⟨fun h => ?_, weightsIn_weyl_of_even⟩
  have hne : weightSpace (typeA 1) (param k) (weyl k a ha).obj (fun _ => (a : ℤ)) ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨_, rankOneTop_mem a, rankOneTop_ne_zero a⟩
  exact (Int.even_coe_nat _).1 (mem_rootWeights_typeA_one.1 (h _ hne))

end Canon.Sl2Level

end
