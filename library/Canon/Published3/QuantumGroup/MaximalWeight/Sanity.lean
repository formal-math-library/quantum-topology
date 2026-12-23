/-
Tests for the maximal weights of a representation of the restricted quantum group.
-/
import Canon.Published3.QuantumGroup.MaximalWeight
import Canon.Published3.QuantumGroup.GreatestWeight.Sanity

/-!
# Maximal weights: tests

* A greatest weight is the only maximal weight, for a Cartan datum of finite type.
* A nonzero representation of finite type with finitely many weights has a maximal weight.
* The vector module of quantum `𝔰𝔩₃` has the maximal weight `(1, 0)` and no other, at every
  parameter.
* The direct sum of the simple modules of quantum `𝔰𝔩₂` with highest weights `0` and `1` has the two
  maximal weights `0` and `1`, and no greatest weight.
* The zero module has no maximal weight.
-/

namespace Published3

namespace MaximalWeightSanity

open _root_.QuantumGroup GreatestWeightSanity

section General

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
variable {V : Type*} [AddCommGroup V] [Module B V] {W : Type*} [AddCommGroup W] [Module B W]

/-- For a Cartan datum of finite type two weights that are each at least the other are equal. -/
theorem eq_of_sub_mem [Fintype I] (hC : C.IsFiniteType) {x y : I → ℤ}
    (hx : x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot))
    (hy : y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) : x = y := by
  classical
  obtain ⟨β, hβ, h1⟩ := exists_toWeight_eq hx
  obtain ⟨γ, hγ, h2⟩ := exists_toWeight_eq hy
  have h3 : β + γ = 0 := hC.toWeight_injective <| by
    rw [C.toWeight_add, h1, h2, C.toWeight_zero]
    abel
  have h4 : β = 0 := le_antisymm (by rw [← h3]; exact le_add_of_nonneg_right hγ) hβ
  rw [h4, C.toWeight_zero] at h1
  exact (sub_eq_zero.mp h1.symm)

/-- If there is a greatest weight, then it is the only maximal weight. -/
theorem isMaximalWeight_iff_eq [Fintype I] (hC : C.IsFiniteType)
    {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V} {x y : I → ℤ}
    (hx : IsGreatestWeight ρ x) : IsMaximalWeight ρ y ↔ y = x := by
  constructor
  · exact fun hy => (hy.2 x hx.1 (hx.2 y hy.1)).symm
  · rintro rfl
    exact ⟨hx.1, fun z hz h => eq_of_sub_mem hC h (hx.2 z hz)⟩

/-- The zero module has no maximal weight. -/
theorem not_isMaximalWeight_of_subsingleton [Subsingleton V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) (x : I → ℤ) :
    ¬ IsMaximalWeight ρ x := fun h =>
  h.1 (Subsingleton.elim _ _)

/-- **Existence**: for a Cartan datum of finite type, above each weight of a representation with
finitely many weights there is a maximal one. -/
theorem exists_isMaximalWeight [Fintype I] (hC : C.IsFiniteType)
    {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}
    (hf : {x | RestrictedUq.weightSpace ρ x ≠ ⊥}.Finite) {x : I → ℤ}
    (hx : RestrictedUq.weightSpace ρ x ≠ ⊥) :
    ∃ y, IsMaximalWeight ρ y ∧ y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  let P : PartialOrder (I → ℤ) :=
    { le := fun a b => b - a ∈ AddSubmonoid.closure (Set.range C.simpleRoot)
      lt := fun a b => b - a ∈ AddSubmonoid.closure (Set.range C.simpleRoot) ∧
        ¬ a - b ∈ AddSubmonoid.closure (Set.range C.simpleRoot)
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun a => by
        rw [sub_self]
        exact zero_mem _
      le_trans := fun a b c h1 h2 => by
        rw [← sub_add_sub_cancel c b a]
        exact add_mem h2 h1
      le_antisymm := fun a b h1 h2 => eq_of_sub_mem hC h2 h1 }
  obtain ⟨y, hy, hm⟩ := @Set.Finite.exists_le_maximal (I → ℤ) P.toPreorder _ x hf hx
  exact ⟨y, ⟨hm.1, fun z hz h => (P.le_antisymm y z h (hm.2 hz h)).symm⟩, hy⟩

/-- The direct sum of two representations. -/
noncomputable def sumRep (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V)
    (σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W) :
    RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B (V × W) :=
  (LinearMap.prodMapAlgHom B V W).comp (ρ.prod σ)

/-- The weights of a direct sum are the weights of the two summands. -/
theorem weightSpace_sumRep_ne_bot_iff
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V)
    (σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W) (x : I → ℤ) :
    RestrictedUq.weightSpace (sumRep ρ σ) x ≠ ⊥ ↔
      RestrictedUq.weightSpace ρ x ≠ ⊥ ∨ RestrictedUq.weightSpace σ x ≠ ⊥ := by
  have h : RestrictedUq.weightSpace (sumRep ρ σ) x =
      (RestrictedUq.weightSpace ρ x).prod (RestrictedUq.weightSpace σ x) := by
    ext ⟨v, w⟩
    simp only [RestrictedUq.weightSpace, sumRep, Submodule.mem_prod, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨fun i => ⟨congrArg Prod.fst (h i).1, fun t => congrArg Prod.fst ((h i).2 t)⟩,
        fun i => ⟨congrArg Prod.snd (h i).1, fun t => congrArg Prod.snd ((h i).2 t)⟩⟩
    · exact fun h i => ⟨Prod.ext (h.1 i).1 (h.2 i).1,
        fun t => Prod.ext ((h.1 i).2 t) ((h.2 i).2 t)⟩
  rw [h, Ne, Submodule.prod_eq_bot_iff, not_and_or]

end General

section Sl2

open RestrictedWeightSanity

variable (B : Type*) [CommRing B] [IsDomain B] (ζ : Bˣ)

/-- The weights of the Weyl module of quantum `𝔰𝔩₂` with highest weight `n`, at a parameter of
infinite order. -/
theorem weightSpace_weylEnd_ne_bot_iff (hζ : ∀ m : ℤ, ζ ^ m = 1 → m = 0) (n : ℕ) (x : Fin 1 → ℤ) :
    RestrictedUq.weightSpace (C := CartanDatum.typeA 1) (weylEnd B ζ n) x ≠ ⊥ ↔
      ∃ j : Fin (n + 1), x 0 = n - 2 * ((j : ℕ) : ℤ) := by
  constructor
  · intro hx
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hx
    by_contra hne
    push Not at hne
    exact hv0 (funext fun a => apply_eq_zero_of_mem_weightSpace B ζ hζ n hv a (hne a))
  · rintro ⟨j, hj⟩ h
    have h1 := single_mem_weightSpace_weylEnd B ζ n j x hj
    rw [h, Submodule.mem_bot] at h1
    have h2 := congrFun h1 j
    rw [Pi.single_eq_same] at h2
    exact one_ne_zero h2

/-- **Two maximal weights**: at a parameter of infinite order the direct sum of the simple modules
of quantum `𝔰𝔩₂` with highest weights `0` and `1` has exactly the maximal weights `0` and `1`. -/
theorem isMaximalWeight_sumRep_iff (hζ : ∀ m : ℤ, ζ ^ m = 1 → m = 0) (x : Fin 1 → ℤ) :
    IsMaximalWeight (C := CartanDatum.typeA 1) (sumRep (weylEnd B ζ 0) (weylEnd B ζ 1)) x ↔
      x 0 = 0 ∨ x 0 = 1 := by
  have hw (y : Fin 1 → ℤ) : RestrictedUq.weightSpace (C := CartanDatum.typeA 1)
      (sumRep (weylEnd B ζ 0) (weylEnd B ζ 1)) y ≠ ⊥ ↔ y 0 = 0 ∨ y 0 = 1 ∨ y 0 = -1 := by
    rw [weightSpace_sumRep_ne_bot_iff, weightSpace_weylEnd_ne_bot_iff B ζ hζ,
      weightSpace_weylEnd_ne_bot_iff B ζ hζ]
    simp [Fin.exists_fin_succ]
  have hroot : (CartanDatum.typeA 1).simpleRoot 0 0 = 2 := rfl
  have hc (z : Fin 1 → ℤ)
      (hz : z ∈ AddSubmonoid.closure (Set.range (CartanDatum.typeA 1).simpleRoot)) :
      0 ≤ z 0 ∧ 2 ∣ z 0 := by
    induction hz using AddSubmonoid.closure_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [hroot]
      omega
    | zero => simp
    | add y z _ _ hy hz =>
      rw [Pi.add_apply]
      omega
  constructor
  · rintro ⟨hx, hm⟩
    rcases (hw x).mp hx with h | h | h
    · exact .inl h
    · exact .inr h
    · have h1 : (fun _ => 1) - x = (CartanDatum.typeA 1).simpleRoot 0 := by
        funext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [Pi.sub_apply, h, hroot]
        rfl
      have h2 := congrFun (hm (fun _ => 1) ((hw _).mpr (.inr (.inl rfl)))
        (h1 ▸ AddSubmonoid.subset_closure (Set.mem_range_self 0))) 0
      exact .inr h2.symm
  · intro h
    refine ⟨(hw x).mpr (h.imp_right .inl), fun y hy hyx => ?_⟩
    have h1 := hc _ hyx
    have h2 := (hw y).mp hy
    rw [Pi.sub_apply] at h1
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    omega

/-- This direct sum has no greatest weight. -/
theorem not_isGreatestWeight_sumRep (hζ : ∀ m : ℤ, ζ ^ m = 1 → m = 0) (x : Fin 1 → ℤ) :
    ¬ IsGreatestWeight (C := CartanDatum.typeA 1) (sumRep (weylEnd B ζ 0) (weylEnd B ζ 1)) x := by
  intro h
  have h1 (y : Fin 1 → ℤ) (hy : y 0 = 0 ∨ y 0 = 1) : y = x :=
    (isMaximalWeight_iff_eq (CartanDatum.isFiniteType_fin_one _) h).mp
      ((isMaximalWeight_sumRep_iff B ζ hζ y).mpr hy)
  have h2 := congrFun ((h1 (fun _ => 0) (.inl rfl)).trans (h1 (fun _ => 1) (.inr rfl)).symm) 0
  exact zero_ne_one h2

end Sl2

section Sl3

open Sl3Vector

/-- **Quantum `𝔰𝔩₃`**: at every unit of a nontrivial commutative ring the vector module has the
maximal weight `(1, 0)`, the first fundamental weight, and no other. -/
theorem isMaximalWeight_vectorModule_iff (B : Type*) [CommRing B] [Nontrivial B] (ζ : Bˣ)
    (x : Fin 2 → ℤ) : IsMaximalWeight (restrictedAction B ζ) x ↔ x = ![1, 0] :=
  isMaximalWeight_iff_eq isFiniteType_typeA_two (isGreatestWeight_vectorModule B ζ)

end Sl3

end MaximalWeightSanity

end Published3
