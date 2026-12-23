/-
Tests of the action of `U_q(𝔤)` on weight representations.
-/
import Canon.Published3.QuantumGroup.WeightRepAction
import Canon.Published3.QuantumGroup.ChevalleyInvolution
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample
import Mathlib

/-!
# Weight representations as modules over `U_q(𝔤)`, tested

* The values of the action on the generators; on the vector representation of quantum `sl₂` the
  element `K` is the diagonal matrix with the entries `q` and `q⁻¹`.
* The weight representation of a module of type 1 gives back the action on the module; the vectors
  of weight `x` of a weight representation are those that `K_i` multiplies by `q_i ^ x i`, and the
  module of a weight representation is of type 1.
* The exchange of the generators is an involution, it composes the action of `U_q(𝔤)` with the
  Chevalley involution, and on the vector representation of quantum `sl₂` it exchanges the two
  weights.
-/

namespace Published3.QuantumGroup.WeightRepActionSanity

universe u

open _root_.QuantumGroup WeightRep

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j}

section action

variable {k : Type u} [Field k] {q : kˣ} (M : WeightRep D k q) (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1)

/-- The generator `E_i` acts as the operator `E_i`. -/
theorem action_E (i : I) : M.action hq (Uq.E k q _ i) = M.E i :=
  Uq.lift_E ..

/-- The generator `F_i` acts as the operator `F_i`. -/
theorem action_F (i : I) : M.action hq (Uq.F k q _ i) = M.F i :=
  Uq.lift_F ..

/-- The generator `K_i` multiplies the vectors of weight `x` by `q_i ^ ⟨h i, x⟩`. -/
theorem action_K (i : I) {x : X} {v : M.V} (hv : v ∈ M.weight x) :
    M.action hq (Uq.K k q _ (Finsupp.single i 1)) v = (((q ^ C.d i) ^ h i x : kˣ) : k) • v := by
  rw [action, Uq.lift_K, M.K_apply _ hv, rootCoweight_single, one_smul, AddMonoidHom.nsmul_apply,
    zpow_d_smul]

/-- On the vector representation of quantum `sl₂` the generator `K` is the diagonal matrix with the
entries `q` and `q⁻¹`. -/
theorem action_vectorRep_K (hq' : ∀ i, (q ^ (CartanDatum.rankOne 1 Nat.one_pos).d i) ^ 2 ≠ 1)
    (v : Fin 2 → k) :
    (vectorRep k q).action hq' (Uq.K k q _ (Finsupp.single () 1)) v =
      ![(q : k) * v 0, ((q⁻¹ : kˣ) : k) * v 1] := by
  have key (x : ℤ) (v : Fin 2 → k) (h0 : 1 ≠ x → v 0 = 0) (h1 : -1 ≠ x → v 1 = 0) :
      (((q ^ 1) ^ x : kˣ) : k) • v = Matrix.toLin' !![(q : k), 0; 0, ((q⁻¹ : kˣ) : k)] v := by
    funext j
    fin_cases j
    · rcases eq_or_ne 1 x with rfl | hx
      · simp [dotProduct]
      · simp [dotProduct, h0 hx]
    · rcases eq_or_ne (-1) x with rfl | hx
      · simp [dotProduct]
      · simp [dotProduct, h1 hx]
  have e : (vectorRep k q).action hq' (Uq.K k q _ (Finsupp.single () 1)) =
      Matrix.toLin' !![(q : k), 0; 0, ((q⁻¹ : kˣ) : k)] :=
    (vectorRep k q).linearMap_ext fun x v hv =>
      have hv' := (mem_vectorRep_weight k q).1 hv
      (action_K _ hq' () hv).trans (key x v hv'.1 hv'.2)
  have e' : Matrix.toLin' !![(q : k), 0; 0, ((q⁻¹ : kˣ) : k)] v =
      ![(q : k) * v 0, ((q⁻¹ : kˣ) : k) * v 1] := by
    funext j
    fin_cases j <;> simp [dotProduct]
  exact (LinearMap.congr_fun e v).trans e'

end action

section typeOne

variable {k : Type u} [Field k] {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (hq' : ∀ i, (q ^ C.d i) ^ 2 ≠ 1)

/-- The action of `U_q(𝔤)` on the weight representation of a module of type 1 is the action on the
module. -/
theorem action_ofTypeOne (V : Type u) [AddCommGroup V] [Module k V]
    [Module (Uq k q (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]
    (hV : IsTypeOne q (RootDatum.rootLattice C) V) (u : Uq k q (RootDatum.rootLattice C)) (v : V) :
    (ofTypeOne hq V hV).action hq' u v = u • v := by
  have e : (ofTypeOne hq V hV).action hq' = Algebra.lsmul k k V := by
    refine Uq.hom_ext (action_E _ hq') (action_F _ hq') fun μ =>
      (ofTypeOne hq V hV).linearMap_ext fun x v hv => ?_
    rw [action, Uq.lift_K, K_apply _ _ hv]
    refine .trans ?_ (hv μ).symm
    congr 3
    induction μ using Finsupp.induction_linear with
    | zero => simp
    | add μ ν hμ hν => rw [map_add, map_add, AddMonoidHom.add_apply, hμ, hν]
    | single i n => simp
  exact LinearMap.congr_fun (AlgHom.congr_fun e u) v

/-- The vectors of weight `x` of a weight representation lie in the weight space of its module. -/
theorem mem_weightSpace_action (M : WeightRep D k q) {x : X} {v : M.V} (hv : v ∈ M.weight x) :
    RepModule.of (M.action hq') v ∈ weightSpace q (RootDatum.rootLattice C)
      (RepModule (M.action hq')) (C.weight fun i => h i x) := by
  rw [mem_weightSpace_rootLattice_iff]
  intro i
  rw [RepModule.smul_of, action_K M hq' i hv, map_smul, CartanDatum.weight_single, one_mul, zpow_mul,
    zpow_natCast]

/-- The module of a weight representation is of type 1. -/
theorem isTypeOne_action (M : WeightRep D k q) :
    IsTypeOne q (RootDatum.rootLattice C) (RepModule (M.action hq')) := by
  have h1 : (⨆ x, M.weight x) ≤ (Submodule.span k {v : RepModule (M.action hq') |
      ∃ wt : (I →₀ ℤ) →+ ℤ, (∀ i, (C.d i : ℤ) ∣ wt ((RootDatum.rootLattice C).root i)) ∧
        v ∈ weightSpace q (RootDatum.rootLattice C) (RepModule (M.action hq')) wt}).comap
      (RepModule.of (M.action hq')).toLinearMap := iSup_le fun x v hv =>
    Submodule.subset_span ⟨_, fun i => by simp, mem_weightSpace_action hq' M hv⟩
  rw [M.iSup_weight] at h1
  exact eq_top_iff.2 fun v _ => h1 (x := (RepModule.of (M.action hq')).symm v) trivial

include hq in
/-- The vectors of weight `x` are those that `K_i` multiplies by `q_i ^ x i` for all `i`. -/
theorem mem_weight_iff (M : WeightRep (eval_simpleRoot C) k q) {x : I → ℤ} {v : M.V} :
    v ∈ M.weight x ↔ ∀ i, M.action hq' (Uq.K k q _ (Finsupp.single i 1)) v =
      (((q ^ C.d i) ^ x i : kˣ) : k) • v := by
  refine ⟨fun hv i => action_K M hq' i hv, fun hv => ?_⟩
  have hv' : RepModule.of (M.action hq') v ∈ weightSpace q (RootDatum.rootLattice C)
      (RepModule (M.action hq')) (C.weight x) := by
    rw [mem_weightSpace_rootLattice_iff]
    intro i
    rw [RepModule.smul_of, hv, map_smul, CartanDatum.weight_single, one_mul, zpow_mul, zpow_natCast]
  have htop : v ∈ M.weight x ⊔ ⨆ (y) (_ : y ≠ x), M.weight y := by
    rw [← iSup_split_single, M.iSup_weight]
    trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 htop
  have hb' : RepModule.of (M.action hq') b ∈ ⨆ (y) (_ : y ≠ x), weightSpace q
      (RootDatum.rootLattice C) (RepModule (M.action hq')) (C.weight y) := by
    refine (iSup₂_le fun y hy w hw => ?_ : (⨆ (y) (_ : y ≠ x), M.weight y) ≤
      (⨆ (y) (_ : y ≠ x), weightSpace q (RootDatum.rootLattice C) (RepModule (M.action hq'))
        (C.weight y)).comap (RepModule.of (M.action hq')).toLinearMap) hb
    have hw' := mem_weightSpace_action hq' M hw
    exact (le_iSup₂_of_le (f := fun y (_ : y ≠ x) => weightSpace q (RootDatum.rootLattice C)
      (RepModule (M.action hq')) (C.weight y)) y hy le_rfl) hw'
  have hb0 : RepModule.of (M.action hq') b = 0 := by
    refine Submodule.disjoint_def.1 (((iSupIndep_weightSpace (R := RootDatum.rootLattice C)
      (V := RepModule (M.action hq')) hq).comp C.weight_injective) x) _ ?_ hb'
    rw [map_add] at hv'
    exact (add_mem_cancel_left (mem_weightSpace_action hq' M ha)).1 hv'
  rwa [(RepModule.of (M.action hq')).map_eq_zero_iff.1 hb0, add_zero]

end typeOne

section exchange

variable {k : Type u}

/-- Exchanging the generators twice gives the weight representation back. -/
theorem exchange_exchange [CommRing k] {q : kˣ} (M : WeightRep D k q) : M.exchange.exchange = M := by
  cases M
  simp [exchange]

/-- The action on the exchanged representation is the composite with the Chevalley involution. -/
theorem action_exchange [Field k] {q : kˣ} (M : WeightRep D k q) (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1)
    (u : Uq k q (RootDatum.rootLattice C)) :
    M.exchange.action hq u = M.action hq (chevalleyInvolution k q _ u) := by
  refine AlgHom.congr_fun (φ₁ := M.exchange.action hq)
    (φ₂ := (M.action hq).comp (chevalleyInvolution k q (RootDatum.rootLattice C)).toAlgHom) (Uq.hom_ext ?_ ?_ ?_) u
  · exact fun i => (action_E _ hq i).trans <|
      ((congrArg (M.action hq) (Uq.chevalleyHom_E i)).trans (action_F _ hq i)).symm
  · exact fun i => (action_F _ hq i).trans <|
      ((congrArg (M.action hq) (Uq.chevalleyHom_F i)).trans (action_E _ hq i)).symm
  · refine fun μ => .trans ?_ (congrArg (M.action hq) (Uq.chevalleyHom_K μ)).symm
    rw [action, Uq.lift_K, action, Uq.lift_K]
    refine M.exchange.linearMap_ext fun x v hv => ?_
    rw [K_apply _ _ hv]
    refine .trans ?_ (M.K_apply _ hv).symm
    rw [map_neg, map_neg, AddMonoidHom.neg_apply, neg_neg]
    rfl

/-- In the exchanged vector representation of quantum `sl₂` the first basis vector has the weight
`-1` and `E` sends it to the second one, which has the weight `1`. -/
theorem exchange_vectorRep [CommRing k] (q : kˣ) :
    (![1, 0] : Fin 2 → k) ∈ (vectorRep k q).exchange.weight (-1) ∧
      (![0, 1] : Fin 2 → k) ∈ (vectorRep k q).exchange.weight 1 ∧
      (vectorRep k q).exchange.E () (![1, 0] : Fin 2 → k) = (![0, 1] : Fin 2 → k) :=
  ⟨(mem_vectorRep_weight k q).2 (by simp), (mem_vectorRep_weight k q).2 (by simp),
    vectorRep_F k q () _⟩

end exchange

end Published3.QuantumGroup.WeightRepActionSanity
