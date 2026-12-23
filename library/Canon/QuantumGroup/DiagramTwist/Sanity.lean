/-
Tests for automorphisms of the quantum group and twisted representations.
-/
import Canon.QuantumGroup.DiagramTwist
import Canon.Lemmas.QuantumGroup.KMatrix.NaturalModule
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.Presentation
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases

/-!
# Tests for diagram automorphisms and twists

* `φ E_i = E_(σ i)`, `φ F_i = F_(σ i)`, `φ K_μ = K_(σ μ)`; the identity gives the identity and
  composites give composites; `diagramEquiv` turns the three nodes of `A₁ × A₁ × A₁` round.
* The exchange of the nodes of `A₂` is an automorphism of the diagram that preserves the
  symmetrizers, and it moves `E_1` to `E_2`; the exchange of the nodes of `B₂` is none; for two
  nodes without an edge and with symmetrizers `1`, `2` the exchange is one that does not preserve
  them.
* For `U_q(𝔰𝔩₂)` the rescaling `E ↦ c E`, `F ↦ c⁻¹ F` is an automorphism that comes from no
  diagram, and the twist of the natural module by it multiplies the action of `E` by `c`.
* In the twist by `φ` the element `u` acts as `φ u`; the twist by the identity has the same
  action; twisting twice is twisting by the composite and commutes with the tensor product; a
  vector of weight `x` has weight `x ∘ σ` in the twist by the diagram automorphism `σ`.
-/

namespace QuantumGroup.DiagramTwistSanity

open scoped TensorProduct

open Uq

universe u

section Hom

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ} {σ σ' : Equiv.Perm I}
  (hσ : C.IsDiagramAutomorphism σ) (hσ' : C.IsDiagramAutomorphism σ')
  (hd : ∀ i, C.d (σ i) = C.d i) (hd' : ∀ i, C.d (σ' i) = C.d i)

/-- `φ E_i = E_(σ i)`. -/
theorem diagramHom_E (i : I) :
    diagramHom k q σ hσ hd (E k q (RootDatum.rootLattice C) i) = E k q _ (σ i) :=
  lift_E ..

/-- `φ F_i = F_(σ i)`. -/
theorem diagramHom_F (i : I) :
    diagramHom k q σ hσ hd (F k q (RootDatum.rootLattice C) i) = F k q _ (σ i) :=
  lift_F ..

/-- `φ K_μ = K_(σ μ)`. -/
theorem diagramHom_K (μ : I →₀ ℤ) :
    diagramHom k q σ hσ hd (K k q (RootDatum.rootLattice C) μ) = K k q _ (μ.mapDomain σ) :=
  lift_K ..

/-- The identity of the diagram gives the identity. -/
theorem diagramHom_one (h : C.IsDiagramAutomorphism 1)
    (h1 : ∀ i, C.d ((1 : Equiv.Perm I) i) = C.d i) :
    diagramHom k q 1 h h1 = AlgHom.id k (Uq k q (RootDatum.rootLattice C)) :=
  hom_ext (fun i => by rw [diagramHom_E]; rfl) (fun i => by rw [diagramHom_F]; rfl)
    (fun μ => by rw [diagramHom_K, Equiv.Perm.coe_one, Finsupp.mapDomain_id]; rfl)

/-- Composites of automorphisms of the diagram give composites. -/
theorem diagramHom_trans (h : C.IsDiagramAutomorphism (σ.trans σ'))
    (h2 : ∀ i, C.d ((σ.trans σ') i) = C.d i) :
    diagramHom k q (σ.trans σ') h h2 =
      (diagramHom k q σ' hσ' hd').comp (diagramHom k q σ hσ hd) :=
  hom_ext (fun i => (diagramHom_E ..).trans (by simp [AlgHom.comp_apply]))
    (fun i => (diagramHom_F ..).trans (by simp [AlgHom.comp_apply]))
    (fun μ => (diagramHom_K ..).trans
      (by simp [AlgHom.comp_apply, ← Finsupp.mapDomain_comp, Equiv.coe_trans]))

/-- The automorphism of the bialgebra has the values of `diagramHom`. -/
theorem diagramEquiv_apply (u : Uq k q (RootDatum.rootLattice C)) :
    diagramEquiv k q σ hσ hd u = diagramHom k q σ hσ hd u :=
  rfl

end Hom

section Examples

/-- For `A₂` the exchange of the nodes is an automorphism of the diagram preserving the
symmetrizers, and it carries `E_1` to `E_2` and `K_1` to `K_2`. -/
theorem diagramHom_swap {k : Type*} [Field k] {q : kˣ} :
    ∃ (h : (CartanDatum.typeA 2).IsDiagramAutomorphism (Equiv.swap 0 1))
      (hd : ∀ i, (CartanDatum.typeA 2).d (Equiv.swap 0 1 i) = (CartanDatum.typeA 2).d i),
      diagramHom k q (Equiv.swap 0 1) h hd
            (E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) = E k q _ 1 ∧
        diagramHom k q (Equiv.swap 0 1) h hd
            (K k q (RootDatum.rootLattice (CartanDatum.typeA 2)) (Finsupp.single 0 1)) =
          K k q _ (Finsupp.single 1 1) :=
  ⟨⟨fun i j => by fin_cases i <;> fin_cases j <;> decide⟩, fun _ => rfl,
    diagramHom_E .., (diagramHom_K ..).trans (by rw [Finsupp.mapDomain_single]; rfl)⟩

/-- For `B₂` the exchange of the nodes is no automorphism of the diagram. -/
theorem not_isDiagramAutomorphism_swap :
    ¬ CartanDatum.typeB2.IsDiagramAutomorphism (Equiv.swap 0 1) := fun h => by
  have h1 := h.cartan_apply 0 1
  revert h1
  decide

/-- Two nodes without an edge, with symmetrizers `1` and `2`. -/
def twoNodes : CartanDatum (Fin 2) where
  cartan i j := if i = j then 2 else 0
  d := ![1, 2]
  cartan_diag _ := if_pos rfl
  cartan_nonpos i j h := by simp [h]
  d_pos := by decide
  symm i j := by by_cases h : i = j <;> simp [h, eq_comm]

/-- An automorphism of the diagram need not preserve the symmetrizers when the diagram is not
connected. -/
theorem exists_not_preserving : twoNodes.IsDiagramAutomorphism (Equiv.swap 0 1) ∧
    twoNodes.d (Equiv.swap 0 1 0) ≠ twoNodes.d 0 :=
  ⟨⟨fun i j => by simp [twoNodes]⟩, by decide⟩

/-- Three nodes without edges. -/
def three : CartanDatum (Fin 3) where
  cartan i j := if i = j then 2 else 0
  d _ := 1
  cartan_diag _ := if_pos rfl
  cartan_nonpos i j h := by simp [h]
  d_pos _ := Nat.one_pos
  symm i j := by by_cases h : i = j <;> simp [h, eq_comm]

/-- Turning three commuting copies of `U_q(𝔰𝔩₂)` round carries the generators of the first to those
of the second, with no change of sign. -/
theorem diagramHom_rotate (h : three.IsDiagramAutomorphism (finRotate 3))
    (hd : ∀ i, three.d (finRotate 3 i) = three.d i) :
    diagramHom ℚ 1 (finRotate 3) h hd (E ℚ 1 (RootDatum.rootLattice three) 0) = E ℚ 1 _ 1 ∧
      diagramHom ℚ 1 (finRotate 3) h hd (F ℚ 1 (RootDatum.rootLattice three) 0) = F ℚ 1 _ 1 :=
  ⟨diagramHom_E .., diagramHom_F ..⟩

/-- As an automorphism of the bialgebra the rotation carries `E_0` to `E_1`, and its inverse
carries it to `E_2`. -/
theorem diagramEquiv_rotate (h : three.IsDiagramAutomorphism (finRotate 3))
    (hd : ∀ i, three.d (finRotate 3 i) = three.d i) :
    diagramEquiv ℚ 1 (finRotate 3) h hd (E ℚ 1 (RootDatum.rootLattice three) 0) = E ℚ 1 _ 1 ∧
      (diagramEquiv ℚ 1 (finRotate 3) h hd).symm (E ℚ 1 (RootDatum.rootLattice three) 0) =
        E ℚ 1 _ 2 :=
  ⟨diagramHom_E h hd 0, (diagramHom_E h.symm
    (CartanDatum.IsDiagramAutomorphism.d_symm_apply hd) 0).trans
      (congrArg (E ℚ 1 _) (show (finRotate 3).symm 0 = 2 by decide))⟩

end Examples

section Twist

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]
  (M N : OIntRep C q)

open OIntRep

/-- In the twist `u` acts as `φ u`; the twist by the identity changes nothing, and twisting twice
is twisting by the composite. -/
theorem twist_ρ
    (φ ψ : Uq k q (RootDatum.rootLattice C) ≃ₐc[k] Uq k q (RootDatum.rootLattice C))
    (u : Uq k q (RootDatum.rootLattice C)) :
    (M.twist φ).ρ u = M.ρ (φ u) ∧ (M.twist (BialgEquiv.refl k _)).ρ u = M.ρ u ∧
      ((M.twist φ).twist ψ).ρ u = (M.twist (ψ.trans φ)).ρ u :=
  ⟨rfl, rfl, rfl⟩

omit [Fintype I] [DecidableEq I] [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)] in
/-- The values of a weight at a permuted element of the lattice. -/
theorem weight_comp {σ : Equiv.Perm I} (hd : ∀ i, C.d (σ i) = C.d i) (x : I → ℤ) (μ : I →₀ ℤ) :
    C.weight (x ∘ σ) μ = C.weight x (μ.mapDomain σ) := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single j n => simp [CartanDatum.weight, Finsupp.mapDomain_single, hd]

/-- A vector of weight `x` has weight `x ∘ σ` in the twist by a diagram automorphism `σ`. -/
theorem mem_twist_weightPiece (σ : Equiv.Perm I) (hσ : C.IsDiagramAutomorphism σ)
    (hd : ∀ i, C.d (σ i) = C.d i) (x : I → ℤ) (v : M.V) (hv : v ∈ M.weightPiece x) :
    (v : (M.twist (diagramEquiv k q σ hσ hd)).V) ∈
      (M.twist (diagramEquiv k q σ hσ hd)).weightPiece (x ∘ σ) := by
  refine mem_weightPiece.2 fun μ => ?_
  change M.ρ (diagramHom k q σ hσ hd (K k q _ μ)) v = _
  rw [diagramHom_K, weight_comp hd]
  exact mem_weightPiece.1 hv _

/-- The twist of a tensor product is the tensor product of the twists. -/
theorem twist_tensor
    (φ : Uq k q (RootDatum.rootLattice C) ≃ₐc[k] Uq k q (RootDatum.rootLattice C)) :
    ((M.tensor N).twist φ).ρ = ((M.twist φ).tensor (N.twist φ)).ρ := by
  refine AlgHom.ext fun u => ?_
  set f : Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C) := ↑φ
  have hf : ∀ v, comulOp k q (RootDatum.rootLattice C) (f v) =
      Algebra.TensorProduct.map f f (comulOp k q (RootDatum.rootLattice C) v) := by
    intro v
    have hflip : ∀ w, comulOp k q (RootDatum.rootLattice C) w =
        TensorProduct.comm k _ _ (Coalgebra.comul (R := k) w) :=
      DFunLike.congr_fun (Uq.comulOp_eq (k := k) (q := q) (R := RootDatum.rootLattice C))
    have hc : Coalgebra.comul (R := k) (f v) =
        TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := k) v) :=
      (LinearMap.congr_fun (CoalgHomClass.map_comp_comul φ) v).symm
    rw [hflip, hflip, hc]
    induction Coalgebra.comul (R := k) v using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rfl
  change tensorRho M.ρ N.ρ (f u) = tensorRho (M.ρ.comp f) (N.ρ.comp f) u
  rw [tensorRho_apply, tensorRho_apply, hf u]
  induction comulOp k q (RootDatum.rootLattice C) u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => rfl

end Twist

section Scale

open Sl2Braiding

/-- For `U_q(𝔰𝔩₂)` over `ℚ`, `q = 4`, the twist of the natural module by the rescaling by `c`
multiplies the action of `E` by `c`. -/
theorem exists_twist_scale
    [Fact datum.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (ratTwo ^ datum.index) ^ n ≠ 1)] :
    ∃ (M : OIntRep datum (ratTwo ^ datum.index)) (v w : M.V), v ≠ 0 ∧
      M.ρ (E ℚ _ _ ()) w = v ∧ ∀ c : ℚˣ,
        (M.twist (rankOneScale c)).ρ (E ℚ _ _ ()) w = (c : ℚ) • v := by
  obtain ⟨M, v, w, -, hvv, -, -, -, -, hE, -⟩ :=
    OIntRep.exists_naturalModule (s := ratTwo) ratTwo_pow_ne_one
  refine ⟨M, v, w, fun h => hvv (by rw [h, TensorProduct.zero_tmul]), hE, fun c => ?_⟩
  change M.ρ (rankOneScale c (E ℚ _ _ ())) w = _
  rw [rankOneScale_E, map_smul, LinearMap.smul_apply, hE]

/-- The hypotheses of the last test hold. -/
theorem exists_twist_scale_facts :
    Fact datum.IsFiniteType ∧ Fact (∀ n : ℕ, n ≠ 0 → (ratTwo ^ datum.index) ^ n ≠ 1) :=
  ⟨⟨isFiniteType_datum⟩, ⟨sq_pow_ne_one ratTwo ratTwo_pow_ne_one⟩⟩

end Scale

end QuantumGroup.DiagramTwistSanity
