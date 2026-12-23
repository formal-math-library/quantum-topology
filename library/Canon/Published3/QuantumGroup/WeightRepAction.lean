/-
Weight representations and modules over the quantum group `U_q(𝔤)`.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRep
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightSpaces

/-!
# Weight representations and modules over `U_q(𝔤)`

Over a field `k`, at a unit `q` with `q_i² ≠ 1` for all `i`, the quantum group `U_q(𝔤)` acts on
every weight representation. If `q` is not a root of unity, a module over `U_q(𝔤)` that is spanned
by its vectors of integral weight is in this way a weight representation. The exchange of the
generators `E_i` and `F_i` turns a weight representation into another one.

## Main definitions

* `Published3.QuantumGroup.WeightRep.action M hq`: the action of `U_q(𝔤)` on `M`.
* `Published3.QuantumGroup.WeightRep.ofTypeOne hq V hV`: the weight representation of a module `V`
  of type 1.
* `Published3.QuantumGroup.WeightRep.exchange M`: the twist of `M` by the automorphism `ω` with
  `ω E_i = F_i` and `ω F_i = E_i`.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j}

section exchange

variable {k : Type u} [CommRing k] {q : kˣ}

/-- The twist `M^ω` of a weight representation `M` by the automorphism `ω` of the quantum group that
exchanges the generators `E_i` and `F_i` and inverts the elements `K_μ`: on the module of `M` the
generators `E_i` and `F_i` act as `F_i` and `E_i` do on `M`, and the vectors of weight `x` are the
vectors of `M` of weight `-x`.

See more: standard textbooks -/
def exchange (M : WeightRep D k q) : WeightRep D k q where
  V := M.V
  weight x := M.weight (-x)
  iSupIndep_weight := M.iSupIndep_weight.comp neg_injective
  iSup_weight := (Equiv.neg X).iSup_comp (g := M.weight) ▸ M.iSup_weight
  E := M.F
  F := M.E
  E_mem i x v hv := by
    rw [neg_add']
    exact M.F_mem i _ v hv
  F_mem i x v hv := by
    rw [neg_sub', sub_neg_eq_add]
    exact M.E_mem i _ v hv
  lie_self i x v hv := by
    rw [← neg_sub, M.lie_self i _ v hv, map_neg, qInt_neg, neg_smul, neg_neg]
  lie_of_ne i j hij := (M.lie_of_ne j i hij.symm).symm
  serre_E := M.serre_F
  serre_F := M.serre_E

end exchange

variable {k : Type u} [Field k] {q : kˣ}

/-- The coweight `∑ n_i d_i h_i` of an element `∑ n_i α_i` of the root lattice. -/
def rootCoweight (C : CartanDatum I) (h : I → X →+ ℤ) : (I →₀ ℤ) →+ (X →+ ℤ) :=
  Finsupp.liftAddHom fun i => zmultiplesHom _ (C.d i • h i)

@[simp]
theorem rootCoweight_single (i : I) (n : ℤ) :
    rootCoweight C h (Finsupp.single i n) = n • C.d i • h i := by
  simp [rootCoweight]

include D in
/-- The pairing of the coweight of `μ` with the root `α i` is the value `(μ, α i)` of the form. -/
theorem rootCoweight_root (μ : I →₀ ℤ) (i : I) :
    rootCoweight C h μ (α i) = (RootDatum.rootLattice C).pairing i μ := by
  induction μ using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, AddMonoidHom.zero_apply]
  | add μ ν hμ hν => rw [map_add, map_add, AddMonoidHom.add_apply, hμ, hν]
  | single j n => simp [RootDatum.rootLattice, D]

/-- The **action of the quantum group** `U_q(𝔤)` on a weight representation `M`, over a field and
with `q_i² ≠ 1` for `q_i = q ^ d i`: the algebra map from `U_q(𝔤)` to the endomorphisms of `M` that
sends the generators `E_i` and `F_i` to the operators `E_i` and `F_i` of `M`, and the element `K_μ`,
for `μ = ∑ n_i α_i` in the root lattice, to the operator that multiplies the vectors of weight `x`
by `q ^ ∑ n_i d_i ⟨h i, x⟩`.

See more: standard textbooks -/
def action (M : WeightRep D k q) (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) :
    Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k M.V :=
  Uq.lift M.E M.F (fun μ => M.K (rootCoweight C h μ)) (by rw [map_zero, K_zero])
    (fun μ ν => by rw [K_mul_K, map_add])
    (fun μ i => by rw [K_mul_E, rootCoweight_root (D := D)])
    (fun μ i => by rw [K_mul_F, rootCoweight_root (D := D)])
    (fun i => M.linearMap_ext fun x v hv => by
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, M.lie_self i x v hv,
        LatticeDatum.rootLattice_root, map_neg, rootCoweight_single, one_smul, LinearMap.smul_apply,
        LinearMap.sub_apply, M.K_apply _ hv, M.K_apply _ hv, ← sub_smul, smul_smul,
        AddMonoidHom.neg_apply, AddMonoidHom.nsmul_apply, ← smul_neg, zpow_d_smul, zpow_d_smul,
        ← sub_inv_mul_qInt, inv_mul_cancel_left₀ fun e => hq i ?_]
      rw [sub_eq_zero, Units.val_inj] at e
      rw [pow_two, ← mul_inv_cancel (q ^ C.d i), ← e])
    M.lie_of_ne M.serre_E M.serre_F

/-- The weights `I → ℤ`, in the coordinates of the fundamental weights, with the simple roots and
the simple coroots are a root datum. -/
theorem eval_simpleRoot (C : CartanDatum I) (i j : I) :
    Pi.evalAddMonoidHom (fun _ => ℤ) i (C.simpleRoot j) = C.cartan i j :=
  rfl

/-- The **weight representation of a module of type 1**: for a unit `q` that is not a root of unity
and a module `V` over `U_q(𝔤)` that is spanned by its vectors of integral weight, the module `V`
with its weight spaces and the action of the generators `E_i` and `F_i`. A weight is given by its
coordinates `x i = ⟨α_i^∨, x⟩` in the fundamental weights; a vector has the weight `x` when `K_i`
multiplies it by `q_i ^ x i` for all `i`.

See more: standard textbooks -/
def ofTypeOne (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (V : Type u) [AddCommGroup V] [Module k V]
    [Module (Uq k q (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V]
    (hV : IsTypeOne q (RootDatum.rootLattice C) V) :
    WeightRep (eval_simpleRoot C) k q where
  V := V
  weight x := weightSpace q (RootDatum.rootLattice C) V (C.weight x)
  iSupIndep_weight := (iSupIndep_weightSpace hq).comp C.weight_injective
  iSup_weight := by
    rw [eq_top_iff, ← hV, Submodule.span_le]
    rintro v ⟨wt, hwt, hv⟩
    obtain ⟨x, rfl⟩ := C.exists_weight_eq fun i => by
      simpa only [LatticeDatum.rootLattice_root] using hwt i
    exact Submodule.mem_iSup_of_mem x hv
  E i := Algebra.lsmul k k V (Uq.E k q (RootDatum.rootLattice C) i)
  F i := Algebra.lsmul k k V (Uq.F k q (RootDatum.rootLattice C) i)
  E_mem i x v hv := by
    rw [CartanDatum.weight_add, ← LatticeDatum.rootLattice_pairing]
    exact E_smul_mem_weightSpace hv i
  F_mem i x v hv := by
    rw [CartanDatum.weight_sub, ← LatticeDatum.rootLattice_pairing]
    exact F_smul_mem_weightSpace hv i
  lie_self i x v hv := by
    have hi : (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ)) ≠ 0 := fun e =>
      hq (C.d i * 2) (mul_ne_zero (C.d_pos i).ne' two_ne_zero) <| by
        rw [sub_eq_zero, Units.val_inj] at e
        rw [pow_mul, pow_two, ← mul_inv_cancel (q ^ C.d i), ← e]
    change Uq.E k q (RootDatum.rootLattice C) i • Uq.F k q (RootDatum.rootLattice C) i • v -
      Uq.F k q (RootDatum.rootLattice C) i • Uq.E k q (RootDatum.rootLattice C) i • v = _
    rw [← mul_smul, ← mul_smul, ← sub_smul, Uq.E_mul_F_sub, smul_assoc, sub_smul, hv, hv, ← sub_smul,
      smul_smul, map_neg, LatticeDatum.weight_rootLattice_root, ← mul_neg, zpow_mul, zpow_mul,
      zpow_natCast, ← sub_inv_mul_qInt, inv_mul_cancel_left₀ hi, Pi.evalAddMonoidHom_apply]
  lie_of_ne i j hij := by rw [← map_mul, ← map_mul, Uq.E_mul_F_comm hij]
  serre_E i j hij := by rw [← map_qSerre, Uq.qSerre_E hij, map_zero]
  serre_F i j hij := by rw [← map_qSerre, Uq.qSerre_F hij, map_zero]

end Published3.QuantumGroup.WeightRep

end
