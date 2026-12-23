/-
Tests of the isomorphisms of the weight representations of a quantum group with their double duals.
-/
import Canon.Lemmas.Links3.QuantumGroup.SlTwoExample
import Canon.Published3.QuantumGroup.StandardPivotal.Sanity
import Canon.Published3.QuantumGroup.WeightRepBidual

/-!
# Weight representations and their double duals, tested

* The isomorphism sends `v` of weight `x` to the functional `f ↦ χ(x) f(v)`.
* For the quantum group of a connected reductive group the character `x ↦ q ^ (2ρ, x)` has the
  required values at the simple roots, and the isomorphism is `v ↦ (f ↦ f(K_2ρ v))`.
* The condition on the character cannot be dropped: on the vector representation of quantum `sl₂`
  the map `v ↦ (f ↦ χ(x) f(v))` commutes with `E` only if `χ (2) = q ^ 2`. -/

noncomputable section

namespace Published3.QuantumGroup.WeightRepBidualSanity

universe u

open _root_.QuantumGroup CategoryTheory WeightRep ProjectiveWeightRep

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

/-- Value: the isomorphism sends `v` of weight `x` to the functional `f ↦ χ(x) f(v)`. -/
theorem bidualIso_apply (χ : AddChar X kˣ) (hχ : ∀ i, χ (α i) = q ^ (2 * C.d i))
    (M : ProjectiveWeightRep D k q) {x : X} {v : M.obj.V} (hv : v ∈ M.obj.weight x)
    (f : Module.Dual k M.obj.V) :
    (show Module.Dual k (Module.Dual k M.obj.V) from (bidualIso χ hχ M).hom.hom.1 v) f =
      (χ x : k) * f v := by
  change f (M.obj.characterAction χ v) = _
  rw [M.obj.characterAction_apply χ hv, map_smul, smul_eq_mul]

end General

section Reductive

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- Example: for a connected reductive group the character `x ↦ q ^ (2ρ, x)` has the required values
at the simple roots. -/
theorem twoRhoCharacter_root (i : I) :
    twoRhoCharacter G q (G.root i) = q ^ (2 * G.cartan.d i) := by
  rw [StandardPivotalSanity.twoRhoCharacter_root, ← zpow_natCast]
  push_cast
  rfl

/-- Link: the isomorphism of this character is `v ↦ (f ↦ f(K_2ρ v))`. -/
theorem bidualIso_twoRho (M : ProjectiveWeightRep G.coroot_root k q) (v : M.obj.V)
    (f : Module.Dual k M.obj.V) :
    (show Module.Dual k (Module.Dual k M.obj.V) from
      (bidualIso (twoRhoCharacter G q) twoRhoCharacter_root M).hom.hom.1 v) f =
        f (M.obj.K G.twoRhoCoweight v) := by
  have e : M.obj.characterAction (twoRhoCharacter G q) = M.obj.K G.twoRhoCoweight :=
    M.obj.linearMap_ext fun x v hv => by
      rw [M.obj.characterAction_apply _ hv, M.obj.K_apply _ hv]
      rfl
  rw [← e]
  rfl

end Reductive

section Examples

variable (k : Type u) [CommRing k] (q : kˣ)

/-- The condition on the character is needed: on the vector representation of quantum `sl₂` the map
`v ↦ (f ↦ χ(x) f(v))` commutes with the operators of `E` only if `χ (2) = q ^ 2`. -/
theorem character_two_of_commute (χ : AddChar ℤ kˣ)
    (h : Module.Dual.eval k (vectorRep k q).V ∘ₗ (vectorRep k q).characterAction χ ∘ₗ
        (vectorRep k q).E () =
      (vectorRep k q).dual.dualE () ∘ₗ Module.Dual.eval k (vectorRep k q).V ∘ₗ
        (vectorRep k q).characterAction χ) : χ 2 = q ^ 2 := by
  obtain ⟨v, w, hv, hw, hE, hf⟩ : ∃ v w : (vectorRep k q).V, v ∈ (vectorRep k q).weight 1 ∧
      w ∈ (vectorRep k q).weight (-1) ∧ (vectorRep k q).E () w = v ∧ firstCoord k q v = 1 :=
    ⟨(![1, 0] : Fin 2 → k), (![0, 1] : Fin 2 → k),
      (mem_vectorRep_weight k q).2 ⟨fun h => absurd rfl h, fun _ => rfl⟩,
      (mem_vectorRep_weight k q).2 ⟨fun _ => rfl, fun h => absurd rfl h⟩,
      vectorRep_E k q () ![0, 1], rfl⟩
  have e : firstCoord k q ((vectorRep k q).characterAction χ ((vectorRep k q).E () w)) =
      firstCoord k q (((q ^ 2 : kˣ) : k) • (vectorRep k q).E ()
        ((vectorRep k q).characterAction χ w)) :=
    (LinearMap.congr_fun (LinearMap.congr_fun h w) (firstCoord k q)).trans
      (LinearMap.congr_fun ((vectorRep k q).dual_dualE_eval () _) (firstCoord k q))
  rw [hE, (vectorRep k q).characterAction_apply χ hv, (vectorRep k q).characterAction_apply χ hw,
    map_smul ((vectorRep k q).E ()), hE, smul_smul, map_smul, map_smul, hf, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, ← Units.val_mul] at e
  rw [← one_add_one_eq_two, AddChar.map_add_eq_mul]
  nth_rewrite 1 [Units.ext e]
  rw [mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, mul_one]

/-- Value: for a torus and the trivial character the isomorphism is the evaluation. -/
theorem bidualIso_torus (M : ProjectiveWeightRep (C := noRoots) (α := fun i : Empty => (i.elim : ℤ))
    (h := fun i => i.elim) (fun i => i.elim) ℚ 1) (v : M.obj.V) (f : Module.Dual ℚ M.obj.V) :
    (show Module.Dual ℚ (Module.Dual ℚ M.obj.V) from
      (bidualIso 1 (fun i => i.elim) M).hom.hom.1 v) f = f v :=
  congrArg f (LinearMap.congr_fun M.obj.characterAction_one v)

end Examples

end Published3.QuantumGroup.WeightRepBidualSanity

end
