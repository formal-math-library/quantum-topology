import Canon.Lemmas.Links3.QuantumGroup.SlTwoExample
import Canon.Published3.QuantumGroup.HalfAction
import Canon.Published3.QuantumGroup.HalfEmbedding
import Canon.Published3.QuantumGroup.WeightRepAction

/-!
# The actions of the halves of a quantum group, tested

* They are the restrictions of a representation of the quantum group to its two halves.
* They commute with the morphisms of weight representations.
* A product of generators of the positive half raises the weight by the sum of the roots, one of the
  negative half lowers it.
* On the vector representation of quantum `sl₂` the generator acts by the two matrix units, and its
  square by zero.
-/

namespace Published3.QuantumGroup.HalfActionTest

universe u

open _root_.QuantumGroup WeightRep

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [Field k] {q : kˣ} (M : WeightRep D k q)

/-- A generator of the positive half acts as `E_i`, and one of the negative half as `F_i`. -/
theorem action_theta (i : I) :
    M.positiveAction (PositiveHalf.theta k q C i) = M.E i ∧
      M.negativeAction (PositiveHalf.theta k q C i) = M.F i :=
  ⟨PositiveHalf.lift_theta k q C _ _ i, PositiveHalf.lift_theta k q C _ _ i⟩

/-- If the operators `E_i` are those of a representation of the quantum group, the action of the
positive half is the restriction of this representation. -/
theorem positiveAction_eq_restrict {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)
    (ρ : Uq k q R →ₐ[k] Module.End k M.V) (hρ : ∀ i, ρ (Uq.E k q R i) = M.E i) :
    M.positiveAction = ρ.comp (PositiveHalf.toPos k q R) :=
  PositiveHalf.hom_ext fun i => by
    rw [(action_theta M i).1, AlgHom.comp_apply, ← hρ]
    exact congrArg ρ (Uq.serreToE_serreGen k q R i).symm

/-- If the operators `F_i` are those of a representation of the quantum group, the action of the
negative half is the restriction of this representation. -/
theorem negativeAction_eq_restrict {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)
    (ρ : Uq k q R →ₐ[k] Module.End k M.V) (hρ : ∀ i, ρ (Uq.F k q R i) = M.F i) :
    M.negativeAction = ρ.comp (PositiveHalf.toNeg k q R) :=
  PositiveHalf.hom_ext fun i => by
    rw [(action_theta M i).2, AlgHom.comp_apply, ← hρ]
    exact congrArg ρ (Uq.serreToF_serreGen k q R i).symm

/-- The actions of the halves are the restrictions of the action of the quantum group. -/
theorem action_comp (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) :
    (M.action hq).comp (PositiveHalf.toPos k q (RootDatum.rootLattice C)) = M.positiveAction ∧
      (M.action hq).comp (PositiveHalf.toNeg k q (RootDatum.rootLattice C)) = M.negativeAction :=
  ⟨(positiveAction_eq_restrict M _ _ fun _ => Uq.lift_E ..).symm,
    (negativeAction_eq_restrict M _ _ fun _ => Uq.lift_F ..).symm⟩

open CategoryTheory in
/-- The morphisms of weight representations commute with the actions of both halves. -/
theorem hom_action {N : WeightRep D k q} (f : M ⟶ N) (x : PositiveHalf k q C) (v : M.V) :
    f.1 (M.positiveAction x v) = N.positiveAction x (f.1 v) ∧
      f.1 (M.negativeAction x v) = N.negativeAction x (f.1 v) := by
  have ht : Algebra.adjoin k (Set.range (PositiveHalf.theta k q C)) = ⊤ :=
    Uq.adjoin_range_serreGen k q C
  have hx : x ∈ Algebra.adjoin k (Set.range (PositiveHalf.theta k q C)) := ht ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction generalizing v with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [(action_theta M i).1, (action_theta M i).2, (action_theta N i).1, (action_theta N i).2]
    exact ⟨LinearMap.congr_fun (f.2.1 i) v, LinearMap.congr_fun (f.2.2.1 i) v⟩
  | algebraMap c => simp [Module.algebraMap_end_apply]
  | add x y _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply, (hx v).1, (hx v).2, (hy v).1, (hy v).2, and_self]
  | mul x y _ _ hx hy =>
    simp only [map_mul, Module.End.mul_apply, (hx _).1, (hx _).2, (hy v).1, (hy v).2, and_self]

/-- A product of generators of the positive half raises the weight by the sum of the simple roots,
and one of the negative half lowers it. -/
theorem action_prod_mem (w : List I) {x : X} {v : M.V} (hv : v ∈ M.weight x) :
    M.positiveAction (w.map (PositiveHalf.theta k q C)).prod v ∈ M.weight (x + (w.map α).sum) ∧
      M.negativeAction (w.map (PositiveHalf.theta k q C)).prod v ∈
        M.weight (x - (w.map α).sum) := by
  induction w with
  | nil => simpa using hv
  | cons i w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, map_mul, map_mul,
      (action_theta M i).1, (action_theta M i).2, add_comm (α i), ← add_assoc, ← sub_sub]
    exact ⟨M.E_mem i _ _ ih.1, M.F_mem i _ _ ih.2⟩

end General

/-- On the vector representation of quantum `sl₂`, with the basis `v₀`, `v₁`, the generator `θ` acts
by `v₁ ↦ v₀`, `v₀ ↦ 0` through the positive half and by `v₀ ↦ v₁`, `v₁ ↦ 0` through the negative
half. -/
theorem action_vectorRep (k : Type u) [Field k] (q : kˣ) (a b : k) :
    (vectorRep k q).positiveAction (PositiveHalf.theta k q _ ()) (![a, b] : Fin 2 → k) = ![b, 0] ∧
      (vectorRep k q).negativeAction (PositiveHalf.theta k q _ ()) (![a, b] : Fin 2 → k) =
        ![0, a] := by
  rw [(action_theta _ ()).1, (action_theta _ ()).2]
  exact ⟨vectorRep_E k q () _, vectorRep_F k q () _⟩

end Published3.QuantumGroup.HalfActionTest
