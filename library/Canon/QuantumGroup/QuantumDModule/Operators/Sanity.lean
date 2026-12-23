/-
Tests for the moment map, the invariants and the operators on `V^{⊗n} ⊗ M`.
-/
import Canon.ChainFactorization.ModuliAlgebra
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.LoopCommutation
import Canon.Lemmas.FurtherTheory.QuantumDModule.TensorPower
import Canon.Lemmas.Hopf.DoubleDeterminant
import Canon.Lemmas.Hopf.DoubleFactorizable
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.QuantumGroup.QuantumDModule.CommutativeMoment
import Canon.Lemmas.QuantumGroup.QuantumDModule.CounitLeg
import Canon.Lemmas.QuantumGroup.QuantumDModule.CyclicThreeModule
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpTranslation
import Canon.Lemmas.QuantumGroup.QuantumDModule.FactorizableMoment
import Canon.Lemmas.QuantumGroup.QuantumDModule.InvariantAction
import Canon.Lemmas.QuantumGroup.QuantumDModule.InvariantFunctoriality
import Canon.Lemmas.QuantumGroup.QuantumDModule.MomentFusion
import Canon.Lemmas.QuantumGroup.QuantumDModule.OIntPower
import Canon.Lemmas.QuantumGroup.QuantumDModule.TrivialCompletion
import Canon.QuantumGroup.QuantumDModule.AdjointAction.Sanity
import Canon.QuantumGroup.QuantumDModule.DiffOpHom
import Canon.QuantumGroup.QuantumDModule.EllipticDouble.Coefficients.Sanity
import Canon.QuantumGroup.QuantumDModule.Operators

/-!
# Tests for the operators on `V^{⊗n} ⊗ M`

Tensor powers, the braid relations of the braidings on chosen factors, and the operators `X_1` and
`Y_1`.  The moment map of two group elements and of the punctured torus.  The action of the locally
finite part on `Z ⊗ M` and its invariants: equivariant maps for a finite group, the usual invariants
for an abelian group, and values for `ℤ/3` and for the double of a symmetric group.
-/

noncomputable section

namespace Hopf.RibbonCompletion.OperatorsSanity

universe u v w x

open TensorProduct Hopf.RibbonCompletion.Sanity
open scoped Coalgebra

section Operators

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  {M : Type x} [AddCommGroup M] [Module k M]

/-- `V^{⊗0}` is the trivial module and `V^{⊗2} = (k ⊗ V) ⊗ V`. -/
theorem tensorPower_values (V : FDRep k U) :
    tensorPower V 0 = FDRep.trivial k U ∧
      tensorPower V 2 = ((FDRep.trivial k U).tensor V).tensor V :=
  ⟨rfl, rfl⟩

/-- `V^{⊗n}` has dimension `d^n`, `d` that of `V`. -/
theorem finrank_tensorPower (V : FDRep k U) :
    ∀ n, Module.finrank k (tensorPower V n).V = Module.finrank k V.V ^ n
  | 0 => by
    show Module.finrank k k = _
    rw [Module.finrank_self, pow_zero]
  | n + 1 => by
    show Module.finrank k ((tensorPower V n).V ⊗[k] V.V) = _
    rw [Module.finrank_tensorProduct, finrank_tensorPower V n, pow_succ]

/-- `V^{⊗n}` is the tensor power `Hopf.tensorPowerRep` on Mathlib's tensor power of the space. -/
theorem exists_equiv_tensorPower (V : FDRep k U) :
    ∃ e : ∀ n, (tensorPower V n).V ≃ₗ[k] ⨂[k]^n V.V,
      e 0 (1 : k) = PiTensorProduct.tprod k Fin.elim0 ∧
        (∀ n (x : (tensorPower V n).V) (v : V.V), e (n + 1) (x ⊗ₜ[k] v) =
          TensorPower.mulEquiv (e n x ⊗ₜ[k] PiTensorProduct.tprod k fun _ : Fin 1 => v)) ∧
        ∀ n, IsRepHom (tensorPower V n).ρ (tensorPowerRep V.ρ n) (e n).toLinearMap :=
  FurtherTheory.QuantumDModule.exists_equiv_tensorPower V

open QuantumGroup in
/-- The tensor powers of an object of `O_int`, which are formed with the opposite coproduct, are
these with the factors in the opposite order. -/
theorem exists_equiv_oInt {I : Type*} [Fintype I] {C : CartanDatum I} [Fact C.IsFiniteType]
    {q : kˣ} [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)] (M : OIntRep C q) :
    ∃ e : ∀ n, (tensorPower ⟨M.V, M.ρ⟩ n).V ≃ₗ[k] (M.tensorPower n).V, e 0 (1 : k) = (1 : k) ∧
      (∀ n (x : (tensorPower ⟨M.V, M.ρ⟩ n).V) (v : M.V), e (n + 1) (x ⊗ₜ[k] v) = v ⊗ₜ[k] e n x) ∧
      ∀ n, IsRepHom (tensorPower ⟨M.V, M.ρ⟩ n).ρ (M.tensorPower n).ρ (e n).toLinearMap :=
  exists_equiv_tensorPower_oInt M

/-- On two factors `T_1` is the braiding, the factor next to `M` being the last. -/
theorem braidOperator_two_apply (V : FDRep k U) (hV : 𝓡.category V) (c : k) (v w : V.V) (m : M) :
    𝓡.braidOperator M V hV 2 0 (((c ⊗ₜ[k] v) ⊗ₜ[k] w) ⊗ₜ[k] m) =
      (TensorProduct.assoc k k V.V V.V).symm (c ⊗ₜ[k] 𝓡.braiding V V hV hV (v ⊗ₜ[k] w)) ⊗ₜ[k] m :=
  rfl

/-- On three factors `T_1` leaves the last factor alone and `T_2` the first. -/
theorem braidOperator_three_apply (V : FDRep k U) (hV : 𝓡.category V) (c : k) (u v w : V.V)
    (m : M) :
    𝓡.braidOperator M V hV 3 0 ((((c ⊗ₜ[k] u) ⊗ₜ[k] v) ⊗ₜ[k] w) ⊗ₜ[k] m) =
        ((TensorProduct.assoc k k V.V V.V).symm (c ⊗ₜ[k] 𝓡.braiding V V hV hV (u ⊗ₜ[k] v)) ⊗ₜ[k] w)
          ⊗ₜ[k] m ∧
      𝓡.braidOperator M V hV 3 1 ((((c ⊗ₜ[k] u) ⊗ₜ[k] v) ⊗ₜ[k] w) ⊗ₜ[k] m) =
        (TensorProduct.assoc k (k ⊗[k] V.V) V.V V.V).symm
          ((c ⊗ₜ[k] u) ⊗ₜ[k] 𝓡.braiding V V hV hV (v ⊗ₜ[k] w)) ⊗ₜ[k] m := by
  exact ⟨rfl, rfl⟩

/-- The tensor `t ⊗ v₀ ⊗ ⋯ ⊗ v_{r-1}` of `V^{⊗(n+r)}`, for `t` in `V^{⊗n}`. -/
def extend {V : FDRep k U} {n : ℕ} (t : (tensorPower V n).V) :
    ∀ {r : ℕ}, (Fin r → V.V) → (tensorPower V (n + r)).V
  | 0, _ => t
  | r + 1, v => extend t (fun i : Fin r => v i.castSucc) ⊗ₜ[k] v (Fin.last r)

/-- Jordan numbers the factors from right to left, with `M` at index `0`, and his `T_j` braids the
factors `j + 1` and `j`. On `n` factors this is the operator at `n - 1 - j`: here `j = r + 1`, with
`r` factors between the two that are braided and `M`, and `p` factors on their other side. -/
theorem braidOperator_fromRight (V : FDRep k U) (hV : 𝓡.category V) (p r : ℕ)
    (t : (tensorPower V p).V) (a b : V.V) (v : Fin r → V.V) (m : M) :
    𝓡.braidOperator M V hV (p + 2 + r) (p + 2 + r - 1 - (r + 1))
        (extend (n := p + 2) ((t ⊗ₜ[k] a) ⊗ₜ[k] b) v ⊗ₜ[k] m) =
      extend (n := p + 2) ((TensorProduct.assoc k (tensorPower V p).V V.V V.V).symm
        (t ⊗ₜ[k] 𝓡.braiding V V hV hV (a ⊗ₜ[k] b))) v ⊗ₜ[k] m := by
  rw [show p + 2 + r - 1 - (r + 1) = p by omega]
  refine congrArg (· ⊗ₜ[k] m) ?_
  show 𝓡.powerBraiding V hV (p + 2 + r) p _ = _
  induction r with
  | zero =>
    have h : 𝓡.powerBraiding V hV (p + 2) p =
        (TensorProduct.assoc k (tensorPower V p).V V.V V.V).symm.conj
          ((𝓡.braiding V V hV hV).lTensor (tensorPower V p).V) := if_pos rfl
    exact LinearMap.congr_fun h _
  | succ r ih =>
    have h : ∀ q i, i + 2 ≤ q → 𝓡.powerBraiding V hV (q + 1) i =
        (𝓡.powerBraiding V hV q i).rTensor V.V
      | 0, i, hq => by omega
      | q + 1, i, hq => if_neg (by omega)
    exact (LinearMap.congr_fun (h (p + 2 + r) p (by omega)) _).trans
      (congrArg (· ⊗ₜ[k] v (Fin.last r)) (ih fun i => v i.castSucc))

/-- Where the factors `i + 1` and `i + 2` do not both exist, the operator is the identity. -/
theorem braidOperator_of_le (V : FDRep k U) (hV : 𝓡.category V) {n i : ℕ} (h : n ≤ i + 1) :
    𝓡.braidOperator M V hV n i = 1 :=
  FurtherTheory.QuantumDModule.braidOperator_of_le 𝓡 V hV h

/-- Outside the range of the factors the operator is the identity. -/
theorem braidOperator_one (V : FDRep k U) (hV : 𝓡.category V) (i : ℕ) :
    𝓡.braidOperator M V hV 1 i = 1 :=
  LinearMap.ext fun z => by simp [braidOperator, powerBraiding, Module.End.one_eq_id]

/-- For `R = 1` the operator `T_1` exchanges the two factors. -/
theorem braidOperator_trivialCompletion {U : Type v} [Ring U] [HopfAlgebra k U]
    [Coalgebra.IsCocomm k U] (V : FDRep k U) (c : k) (v w : V.V) (m : M) :
    (trivialCompletion k U).braidOperator M V trivial 2 0 (((c ⊗ₜ[k] v) ⊗ₜ[k] w) ⊗ₜ[k] m) =
      (((c ⊗ₜ[k] w) ⊗ₜ[k] v) ⊗ₜ[k] m) := by
  have h : (trivialCompletion k U).braiding V V trivial trivial (v ⊗ₜ[k] w) = w ⊗ₜ[k] v := by
    change TensorProduct.comm k V.V V.V
      (((trivialCompletion k U).rMatrix V V trivial trivial : Module.End k _) (v ⊗ₜ[k] w)) = _
    rw [(trivialCompletion_values V V).1]
    rfl
  rw [braidOperator_two_apply (trivialCompletion k U) V trivial c v w m, h]
  rfl

open Hopf.CyclicThree in
/-- Value: for the group of order three with `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` and the character
`g ↦ ζ`, the operator `T_1` is multiplication by `ζ`; its inverse would give `ζ²`. -/
theorem braidOperator_cyclicThree {k : Type u} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (M : Type x) [AddCommGroup M] [Module k M] :
    (CyclicThree.completion hζ).braidOperator M (CyclicThree.characterModule hζ) trivial 2 0 =
      ζ • (1 : Module.End k _) := by
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  let A := MonoidAlgebra k (Multiplicative (ZMod 3))
  let V := CyclicThree.characterModule hζ
  let χ : A →ₐ[k] k := MonoidAlgebra.lift _ _ _ (CyclicThree.character hζ)
  let φ : A ⊗[k] A →ₐ[k] k := Algebra.TensorProduct.lift χ χ fun _ _ => mul_comm _ _
  have hφ : ∀ r (a b : V.V), FDRep.tensorAction V V r (a ⊗ₜ b) = φ r • a ⊗ₜ[k] b := fun r a b => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_smul]
    | tmul x y => exact TensorProduct.smul_tmul_smul (χ x) (χ y) a b
  have hR : φ (Hopf.CyclicThree.rMatrix k ζ (gen k)) = ζ := by
    have h1 : φ (gen k ⊗ₜ 1) = ζ :=
      (congrArg₂ (· * ·) (CyclicThree.lift_character_gen hζ).1 (map_one χ)).trans (mul_one _)
    have h2 : φ (1 ⊗ₜ gen k) = ζ :=
      (congrArg₂ (· * ·) (map_one χ) (CyclicThree.lift_character_gen hζ).1).trans (one_mul _)
    rw [Hopf.CyclicThree.rMatrix, tensor, map_smul, map_poly, h1, h2]
    simp only [poly, smul_eq_mul]
    linear_combination (⅟3 : k) * 2 * hζ + ⅟3 * (3 * ζ + ζ ^ 3 + 1) * h3 +
      ζ * invOf_mul_self (3 : k)
  have hb : ∀ a b : V.V, (CyclicThree.completion hζ).braiding V V trivial trivial (a ⊗ₜ[k] b) =
      ζ • a ⊗ₜ[k] b := fun a b => by
    change TensorProduct.comm k V.V V.V
      (FDRep.tensorAction V V (Hopf.CyclicThree.rMatrix k ζ (gen k)) (a ⊗ₜ b)) = _
    rw [hφ, hR, map_smul, TensorProduct.comm_tmul]
    have h : ∀ x y : k, x ⊗ₜ[k] y = (x * y) ⊗ₜ[k] (1 : k) := fun x y => by
      simpa [mul_comm] using (TensorProduct.smul_tmul (R := k) y x (1 : k)).symm
    have h' : ∀ x y : k, x ⊗ₜ[k] y = y ⊗ₜ[k] x := fun x y => by rw [h, mul_comm, ← h]
    exact congrArg (ζ • ·) (h' b a)
  have e : ∀ (c : k) (s : V.V ⊗[k] V.V) (m : M),
      (TensorProduct.assoc k k V.V V.V).symm (c ⊗ₜ[k] (ζ • s)) ⊗ₜ[k] m =
        ζ • ((TensorProduct.assoc k k V.V V.V).symm (c ⊗ₜ[k] s) ⊗ₜ[k] m) := fun c s m => by
    rw [tmul_smul, map_smul, smul_tmul']
  refine TensorProduct.ext_fourfold fun c a b m =>
    (braidOperator_two_apply _ V trivial c a b m).trans ?_
  rw [hb]
  exact e c _ m

/-- For `R = 1` the operators permute the factors, so `T_1` and `T_2` do not commute. -/
theorem not_commute_braidOperator {k : Type u} [Field k] :
    let V : FDRep k k := ⟨Fin 2 → k, Algebra.ofId k (Module.End k (Fin 2 → k))⟩
    ¬ Commute ((trivialCompletion k k).braidOperator k V trivial 3 0)
      ((trivialCompletion k k).braidOperator k V trivial 3 1) := by
  intro V h
  have hb : ∀ v w : V.V, (trivialCompletion k k).braiding V V trivial trivial (v ⊗ₜ[k] w) =
      w ⊗ₜ[k] v := fun v w => by
    change TensorProduct.comm k V.V V.V
      (((trivialCompletion k k).rMatrix V V trivial trivial : Module.End k _) (v ⊗ₜ[k] w)) = _
    rw [(trivialCompletion_values V V).1]
    rfl
  have h0 : ∀ u v w : V.V, (trivialCompletion k k).braidOperator k V trivial 3 0
      (((((1 : k) ⊗ₜ[k] u) ⊗ₜ[k] v) ⊗ₜ[k] w) ⊗ₜ[k] (1 : k)) =
        ((((1 : k) ⊗ₜ[k] v) ⊗ₜ[k] u) ⊗ₜ[k] w) ⊗ₜ[k] (1 : k) := fun u v w =>
    (braidOperator_three_apply _ V trivial 1 u v w 1).1.trans (by rw [hb]; rfl)
  have h1 : ∀ u v w : V.V, (trivialCompletion k k).braidOperator k V trivial 3 1
      (((((1 : k) ⊗ₜ[k] u) ⊗ₜ[k] v) ⊗ₜ[k] w) ⊗ₜ[k] (1 : k)) =
        ((((1 : k) ⊗ₜ[k] u) ⊗ₜ[k] w) ⊗ₜ[k] v) ⊗ₜ[k] (1 : k) := fun u v w =>
    (braidOperator_three_apply _ V trivial 1 u v w 1).2.trans (by rw [hb]; rfl)
  let e : Fin 2 → V.V := fun i => (Pi.single i 1 : Fin 2 → k)
  have hc : ∀ x, (trivialCompletion k k).braidOperator k V trivial 3 0
      ((trivialCompletion k k).braidOperator k V trivial 3 1 x) =
        (trivialCompletion k k).braidOperator k V trivial 3 1
          ((trivialCompletion k k).braidOperator k V trivial 3 0 x) := LinearMap.congr_fun h.eq
  have h' := (h0 (e 0) (e 1) (e 0)).symm.trans <|
    (congrArg _ (h1 (e 0) (e 0) (e 1))).symm.trans <| (hc _).trans <|
      (congrArg _ (h0 (e 0) (e 0) (e 1))).trans (h1 (e 0) (e 0) (e 1))
  let p : Fin 2 → V.V →ₗ[k] k := fun i => (LinearMap.proj i : (Fin 2 → k) →ₗ[k] k)
  let m := LinearMap.mul' k k
  have h2 := congrArg (m ∘ₗ TensorProduct.map (m ∘ₗ TensorProduct.map (m ∘ₗ TensorProduct.map
    (m ∘ₗ TensorProduct.map LinearMap.id (p 1)) (p 0)) (p 0)) LinearMap.id) h'
  have h3 : ∀ u v w : V.V, (m ∘ₗ TensorProduct.map (m ∘ₗ TensorProduct.map (m ∘ₗ TensorProduct.map
    (m ∘ₗ TensorProduct.map LinearMap.id (p 1)) (p 0)) (p 0)) LinearMap.id)
      (((((1 : k) ⊗ₜ[k] u) ⊗ₜ[k] v) ⊗ₜ[k] w) ⊗ₜ[k] (1 : k)) =
        1 * (p 1 u) * p 0 v * p 0 w * 1 := fun u v w => rfl
  have h4 := (h3 _ _ _).symm.trans (h2.trans (h3 _ _ _))
  have he : ∀ i j, p i (e j) = if i = j then 1 else 0 := fun i j =>
    Pi.single_apply j (1 : k) i
  simp [he] at h4

/-- Neighbouring operators satisfy the braid relation and distant ones commute. -/
theorem braidOperator_relations (V : FDRep k U) (hV : 𝓡.category V) (m : ℕ) (i j : Fin m) :
    ((j : ℕ) = i + 1 →
      𝓡.braidOperator M V hV (m + 1) i * 𝓡.braidOperator M V hV (m + 1) j *
          𝓡.braidOperator M V hV (m + 1) i =
        𝓡.braidOperator M V hV (m + 1) j * 𝓡.braidOperator M V hV (m + 1) i *
          𝓡.braidOperator M V hV (m + 1) j) ∧
      ((i : ℕ) + 2 ≤ j →
        Commute (𝓡.braidOperator M V hV (m + 1) i) (𝓡.braidOperator M V hV (m + 1) j)) := by
  have e : ∀ l : Fin m, 𝓡.braidOperator M V hV (m + 1) l =
      Module.End.rTensorAlgHom k (tensorPower V (m + 1)).V M
        (EllipticTower.braidSite (P := fun n => (tensorPower V n).V) (powerTower V) m l
          (𝓡.braiding V V hV hV)) := fun l => by
    rw [braidSite_powerTower]
    exact LinearMap.ext fun _ => rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [e, e, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg _ (EllipticTower.braid_braidSite (P := fun n => (tensorPower V n).V)
      (powerTower V) _ (braiding_yangBaxter V hV) h)
  · rw [e, e]
    exact (EllipticTower.commute_braidSite (P := fun n => (tensorPower V n).V)
      (powerTower V) h _ _).map _

variable {X : Type w} [Ring X] [Algebra k X] (α : X →ₐ[k] Module.End k M)

/-- The operator of a pure tensor acts on the last factor and on `M` only. -/
theorem lastFactorOperator_apply (V : FDRep k U) (n : ℕ) (f : Module.End k V.V) (e : X)
    (p : (tensorPower V n).V) (v : V.V) (m : M) :
    lastFactorOperator α V n (f ⊗ₜ[k] e) ((p ⊗ₜ[k] v) ⊗ₜ[k] m) =
      (p ⊗ₜ[k] f v) ⊗ₜ[k] α e m := by
  rfl

/-- The matrix unit `E₁₂` acts on the last of two factors: it sends `(e₁ ⊗ e₂) ⊗ m` to
`(e₁ ⊗ e₁) ⊗ m` and `(e₂ ⊗ e₁) ⊗ m` to `0`. -/
theorem lastFactorOperator_matrixUnit (m : M) :
    let V : FDRep k k := ⟨Fin 2 → k, Algebra.ofId k (Module.End k (Fin 2 → k))⟩
    let e : Fin 2 → V.V := fun i => (Pi.single i 1 : Fin 2 → k)
    let E : Module.End k V.V := (Matrix.toLin' !![0, 1; 0, 0] : Module.End k (Fin 2 → k))
    lastFactorOperator α V 1 (E ⊗ₜ[k] 1) ((((1 : k) ⊗ₜ[k] e 0) ⊗ₜ[k] e 1) ⊗ₜ[k] m) =
        (((1 : k) ⊗ₜ[k] e 0) ⊗ₜ[k] e 0) ⊗ₜ[k] m ∧
      lastFactorOperator α V 1 (E ⊗ₜ[k] 1) ((((1 : k) ⊗ₜ[k] e 1) ⊗ₜ[k] e 0) ⊗ₜ[k] m) = 0 := by
  intro V e E
  have h : E (e 1) = e 0 ∧ E (e 0) = 0 := by
    constructor
    · show (Matrix.toLin' !![0, 1; 0, 0] : Module.End k (Fin 2 → k)) (Pi.single 1 1) = Pi.single 0 1
      ext i
      fin_cases i <;> simp
    · show (Matrix.toLin' !![0, 1; 0, 0] : Module.End k (Fin 2 → k)) (Pi.single 0 1) = 0
      ext i
      fin_cases i <;> simp
  have hm : α 1 m = m := by rw [map_one]; rfl
  refine ⟨(lastFactorOperator_apply α V 1 E 1 _ (e 1) m).trans ?_,
    (lastFactorOperator_apply α V 1 E 1 _ (e 0) m).trans ?_⟩
  · exact congrArg₂ (fun y z => (((1 : k) ⊗ₜ[k] e 0) ⊗ₜ[k] y) ⊗ₜ[k] z) h.1 hm
  · exact (congrArg (fun y => (((1 : k) ⊗ₜ[k] e 1) ⊗ₜ[k] y) ⊗ₜ[k] α 1 m) h.2).trans (by
      simp only [tmul_zero, zero_tmul]; rfl)

/-- The operators multiply as the elements do, and `1` gives the identity. -/
theorem lastFactorOperator_mul (V : FDRep k U) (n : ℕ) (e f : Module.End k V.V ⊗[k] X) :
    lastFactorOperator α V n (e * f) = lastFactorOperator α V n e * lastFactorOperator α V n f ∧
      lastFactorOperator α V n (1 : Module.End k V.V ⊗[k] X) = 1 := by
  constructor
  · simp only [lastFactorOperator, map_mul, Module.End.mul_eq_comp, LinearMap.lTensor_comp,
      LinearEquiv.conj_comp]
    rfl
  · refine LinearMap.ext fun z => ?_
    simp [lastFactorOperator, LinearEquiv.conj_apply, Module.End.one_eq_id]
    rfl

/-- The operator commutes with the braidings of the other factors. -/
theorem commute_lastFactorOperator_braidOperator (V : FDRep k U) (hV : 𝓡.category V) {n i : ℕ}
    (hi : i + 2 ≤ n) (e : Module.End k V.V ⊗[k] X) :
    Commute (lastFactorOperator α V n e) (𝓡.braidOperator M V hV (n + 1) i) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : 𝓡.powerBraiding V hV (n + 1 + 1) i = (𝓡.powerBraiding V hV (n + 1) i).rTensor V.V :=
    if_neg (by omega)
  have hb : 𝓡.braidOperator M V hV (n + 1 + 1) i =
      (TensorProduct.assoc k (tensorPower V (n + 1)).V V.V M).symm.conj
        ((𝓡.powerBraiding V hV (n + 1) i).rTensor (V.V ⊗[k] M)) :=
    TensorProduct.ext_threefold fun p v m =>
      congrArg (· ⊗ₜ[k] m) (LinearMap.congr_fun h (p ⊗ₜ[k] v))
  rw [hb]
  exact (LinearEquiv.conj_comp _ _ _).symm.trans ((congrArg _ ((LinearMap.lTensor_comp_rTensor _ _
    _).trans (LinearMap.rTensor_comp_lTensor _ _ _).symm)).trans (LinearEquiv.conj_comp _ _ _))

/-- `Y_1`: at the monodromy matrix, acting on a module `N` of the class, the operator is the
double braiding of the last factor and `N`, and the identity on the other factors. -/
theorem lastFactorOperator_monodromy [𝓡.LOperators] (V N : FDRep k U) (hV : 𝓡.category V)
    (hN : 𝓡.category N) (n : ℕ) (p : (tensorPower V n).V) (v : V.V) (m : N.V) :
    lastFactorOperator N.ρ V n (𝓡.monodromy V hV) ((p ⊗ₜ[k] v) ⊗ₜ[k] m) =
      (TensorProduct.assoc k (tensorPower V n).V V.V N.V).symm
        (p ⊗ₜ[k] 𝓡.braiding N V hN hV (𝓡.braiding V N hV hN (v ⊗ₜ[k] m))) := by
  change (TensorProduct.assoc k (tensorPower V n).V V.V N.V).symm
    (p ⊗ₜ[k] actOn k V.V U N.ρ (𝓡.monodromy V hV) (v ⊗ₜ[k] m)) = _
  rw [monodromy, map_mul, LOperators.actOn_lMinus, LOperators.actOn_lPlus]
  rfl

end Operators

section MomentMatrix

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  {X : Type w} [Ring X] [Algebra k X]

/-- The moment map of two trivial matrices is `ν²`. -/
theorem momentMatrix_one (W : FDRep k U) (hW : 𝓡.category W) :
    𝓡.momentMatrix W hW (1 : Module.End k W.V ⊗[k] X) 1 =
      ((𝓡.ribbon W hW : Module.End k W.V) * 𝓡.ribbon W hW) ⊗ₜ[k] (1 : X) := by
  simp [momentMatrix]

/-- Where `a` is not invertible the moment map is read as `0`. -/
theorem momentMatrix_zero (W : FDRep k U) (hW : 𝓡.category W)
    (b : Module.End k W.V ⊗[k] X) : 𝓡.momentMatrix W hW 0 b = 0 := by
  simp [momentMatrix]

/-- Behind an invariant linear form `f` on `W` the ribbon element acts by `1`: at `f` and a vector
`w` the coefficient of the moment map of any two matrices, also of such as do not commute with the
ribbon element, is that of `b a⁻¹ b⁻¹ a`. -/
theorem entry_momentMatrix_of_invariant (W : FDRep k U) (hW : 𝓡.category W) {f : W.V →ₗ[k] k}
    (hf : IsRepHom W.ρ (FDRep.trivial k U).ρ f) (w : W.V) (a b : Module.End k W.V ⊗[k] X) :
    entry X (f ∘ₗ LinearMap.applyₗ w) (𝓡.momentMatrix W hW a b) =
      entry X (f ∘ₗ LinearMap.applyₗ w) (b * Ring.inverse a * Ring.inverse b * a) := by
  have hν : ∀ v, f ((𝓡.ribbon W hW : Module.End k W.V) v) = f v := fun v => by
    have h := LinearMap.congr_fun (𝓡.ribbon_natural W _ hW 𝓡.trivial_mem f hf) v
    rwa [ribbon_trivial] at h
  rw [momentMatrix]
  generalize b * Ring.inverse a * Ring.inverse b * a = t
  induction t using TensorProduct.induction_on with
  | zero => rw [mul_zero]
  | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]
  | tmul T x =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact congrArg (· • x) ((hν _).trans (hν _))

/-- With `R = 1` the moment map of the actions of two group elements `g`, `h` is the action of
`h g⁻¹ h⁻¹ g`. -/
theorem momentMatrix_group {G : Type v} [Group G] (W : FDRep k (MonoidAlgebra k G)) (g h : G) :
    (trivialCompletion k (MonoidAlgebra k G)).momentMatrix W trivial
        (W.ρ (MonoidAlgebra.of k G g) ⊗ₜ[k] (1 : k)) (W.ρ (MonoidAlgebra.of k G h) ⊗ₜ[k] (1 : k)) =
      W.ρ (MonoidAlgebra.of k G (h * g⁻¹ * h⁻¹ * g)) ⊗ₜ[k] (1 : k) := by
  let φ : MonoidAlgebra k G →ₐ[k] Module.End k W.V ⊗[k] k :=
    (Algebra.TensorProduct.includeLeft (S := k)).comp W.ρ
  have hinv : ∀ a : G, Ring.inverse (φ (MonoidAlgebra.of k G a)) = φ (MonoidAlgebra.of k G a⁻¹) :=
    fun a => Ring.inverse_unit
      ⟨φ (MonoidAlgebra.of k G a), φ (MonoidAlgebra.of k G a⁻¹),
        by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one],
        by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]⟩
  simp only [momentMatrix, (trivialCompletion_values (k := k) W W).2.2, mul_one,
    ← Algebra.TensorProduct.one_def, one_mul]
  show φ _ * Ring.inverse (φ _) * Ring.inverse (φ _) * φ _ = φ _
  rw [hinv, hinv, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul]

open QuantumGroup ChainFactorization in
/-- For the quantum group of a reductive datum, with a ribbon element that acts as the inverse of
the twist, this moment map of the matrices of the two loops of a punctured torus is the one of the
moduli algebra of that surface, `ChainFactorization.momentMatrix`. -/
theorem momentMatrix_eq_puncturedTorus {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
    (D : RibbonDatum G ℂ q) (𝓡 : RibbonCompletion ℂ (RestrictedUq G.latticeDatum ℂ q))
    (V : FreeLusztigRep G ℂ q) (hV : 𝓡.category ⟨V.obj.V, V.obj.ρ⟩)
    (h : (𝓡.ribbon _ hV : Module.End ℂ V.obj.V) * 𝓡.ribbon _ hV = twistSqInv D V) :
    𝓡.momentMatrix ⟨V.obj.V, V.obj.ρ⟩ hV (loopMatrix D 1 (.a 0) V) (loopMatrix D 1 (.b 0) V) =
      ChainFactorization.momentMatrix D 1 V := by
  have inv : ∀ l : SurfaceLoop 1, Ring.inverse (loopMatrix D 1 l V) = loopMatrix D 1 l.inv V :=
    fun l => Ring.inverse_unit ⟨_, _, loopMatrix_mul_loopMatrix_inv l V,
      loopMatrix_inv_mul_loopMatrix l V⟩
  simp only [RibbonCompletion.momentMatrix, h, inv, ChainFactorization.momentMatrix,
    List.ofFn_succ, List.ofFn_zero, List.prod_singleton, handleMatrix, mul_assoc]
  rfl

/-- An algebra map takes the moment map of two invertible matrices to that of their images. -/
theorem map_momentMatrix {Y : Type*} [Ring Y] [Algebra k Y] (φ : X →ₐ[k] Y) (W : FDRep k U)
    (hW : 𝓡.category W) {a b : Module.End k W.V ⊗[k] X} (ha : IsUnit a) (hb : IsUnit b) :
    Algebra.TensorProduct.map (AlgHom.id k _) φ (𝓡.momentMatrix W hW a b) =
      𝓡.momentMatrix W hW (Algebra.TensorProduct.map (AlgHom.id k _) φ a)
        (Algebra.TensorProduct.map (AlgHom.id k _) φ b) :=
  RibbonCompletion.map_momentMatrix φ hW ha hb

/-- The moment map of the canonical matrices of `D_q(U)` respects the unit and the braided
product: it is `1` on the trivial module and fuses as the canonical matrices do. -/
theorem momentMatrix_fusion_ellipticDouble (V W : FDRep k U) (hV : 𝓡.category V)
    (hW : 𝓡.category W) :
    let μ := fun Z hZ =>
      𝓡.momentMatrix Z hZ (EllipticDouble.matA 𝓡 Z hZ) (EllipticDouble.matB 𝓡 Z hZ)
    μ (FDRep.trivial k U) 𝓡.trivial_mem = 1 ∧
      firstLeg k V.V W.V _ (μ V hV) *
          ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
          secondLeg k V.V W.V _ (μ W hW) =
        ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
          μ (V.tensor W) (𝓡.tensor_mem V W hV hW) := by
  have h := isFusionFamily_momentMatrix (EllipticDouble.isFusionFamily_matA 𝓡)
    (EllipticDouble.isFusionFamily_matB 𝓡) fun V W hV hW =>
      EllipticDouble.cross_matB_matA 𝓡 V W hV hW
  exact ⟨h.trivial, h.fusion V W hV hW⟩

open Hopf.CyclicThree in
/-- The matrices of functions on `ℤ/3` and of translations by the monodromy have trivial moment
map, as the ribbon element cancels their commutator. -/
theorem momentMatrix_cyclicThree {k : Type} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (W : FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3)))) :
    (CyclicThree.completion hζ).momentMatrix W trivial (functionMatrix W)
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
          (translation k (Multiplicative (ZMod 3)))
          ((CyclicThree.completion hζ).monodromy W trivial)) = 1 :=
  CyclicThree.commutator_functions hζ W

end MomentMatrix

section MomentAction

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {M : Type x}
  [AddCommGroup M] [Module k M] (σ : (locallyFinitePart k U).1 →ₐ[k] Module.End k M) (Z : FDRep k U)

/-- The coaction of `U` on `U'` is the coproduct. -/
private theorem map_coact (x : (locallyFinitePart k U).1) :
    Algebra.TensorProduct.map (AlgHom.id k U) (locallyFinitePart k U).1.val
      ((locallyFinitePart k U).2.1.coact x) = Coalgebra.comul (x : U) :=
  FurtherTheory.CoidealSubalgebra.map_coact
    FurtherTheory.CoidealSubalgebra.isCoidealSubalgebra_adLocallyFinite x

/-- `x` acts as `x₍₁₎ ⊗ x₍₂₎`. -/
theorem momentAction_apply {ι : Type*} (s : Finset ι) (x : (locallyFinitePart k U).1) (a : ι → U)
    (b : ι → (locallyFinitePart k U).1)
    (h : Coalgebra.comul (x : U) = ∑ i ∈ s, a i ⊗ₜ[k] (b i : U)) (z : Z.V) (m : M) :
    momentAction σ Z x (z ⊗ₜ[k] m) = ∑ i ∈ s, Z.ρ (a i) z ⊗ₜ[k] σ (b i) m := by
  have hx : (locallyFinitePart k U).2.1.coact x = ∑ i ∈ s, a i ⊗ₜ[k] b i :=
    FurtherTheory.CoidealSubalgebra.map_val_injective _ ((map_coact x).trans (by simp [h]))
  change Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (Algebra.TensorProduct.map Z.ρ σ ((locallyFinitePart k U).2.1.coact x)) _ = _
  simp [hx, Module.endTensorEndAlgHom_apply]

/-- A group-like element `x` of `U'` acts as `x ⊗ x`. -/
theorem momentAction_of_isGroupLikeElem {x : (locallyFinitePart k U).1}
    (hx : IsGroupLikeElem k (x : U)) (z : Z.V) (m : M) :
    momentAction σ Z x (z ⊗ₜ[k] m) = Z.ρ x z ⊗ₜ[k] σ x m := by
  simpa using momentAction_apply σ Z {()} x (fun _ => x) (fun _ => x)
    (by simpa using hx.comul_eq_tmul_self) z m

/-- On `1 ⊗ M` an element acts as on `M`. -/
theorem momentAction_trivial (x : (locallyFinitePart k U).1) (m : M) :
    momentAction σ (FDRep.trivial k U) x ((1 : k) ⊗ₜ[k] m) = (1 : k) ⊗ₜ[k] σ x m := by
  have h : ∀ t : U ⊗[k] (locallyFinitePart k U).1, Module.endTensorEndAlgHom (R := k) (S := k)
      (A := k) (Algebra.TensorProduct.map (FDRep.trivial k U).ρ σ t) ((1 : k) ⊗ₜ[k] m) =
        (1 : k) ⊗ₜ[k] σ (TensorProduct.lid k _ ((Coalgebra.counit (R := k)).rTensor _ t)) m :=
    fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, tmul_add, hp, hq]
      | tmul u y =>
        simp [FDRep.trivial, trivialRep_apply, Module.endTensorEndAlgHom_apply, smul_tmul']
  exact (h _).trans (congrArg (fun y => (1 : k) ⊗ₜ[k] σ y m)
    (LinearMap.congr_fun (locallyFinitePart k U).2.1.counit_coact x))

/-- On the tensor product of two `U`-modules `U'` acts as `U`. -/
theorem momentAction_of_rep (τ : U →ₐ[k] Module.End k M) (x : (locallyFinitePart k U).1) :
    momentAction (τ.comp (locallyFinitePart k U).1.val) Z x = tensorRep Z.ρ τ x := by
  have e : ∀ t : U ⊗[k] (locallyFinitePart k U).1,
      Algebra.TensorProduct.map Z.ρ (τ.comp (locallyFinitePart k U).1.val) t =
        Algebra.TensorProduct.map Z.ρ τ
          (Algebra.TensorProduct.map (AlgHom.id k U) (locallyFinitePart k U).1.val t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul u y => rfl
  refine (congrArg (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (e _)).trans ?_
  exact congrArg (fun t => Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (Algebra.TensorProduct.map Z.ρ τ t)) (map_coact x)

/-- No factor `V`: the invariants are the vectors of `M` on which `U'` acts by the counit. -/
theorem mem_momentInvariants_trivial (m : M) :
    (1 : k) ⊗ₜ[k] m ∈ momentInvariants σ (FDRep.trivial k U) ↔
      ∀ x : (locallyFinitePart k U).1, σ x m = (Coalgebra.counit (x : U) : k) • m := by
  refine forall_congr' fun x => ?_
  rw [momentAction_trivial, ← tmul_smul]
  exact (TensorProduct.lid k M).symm.injective.eq_iff

/-- `(Z ⊗ M)^{inv} = Hom(1, Z ⊗ M)`: if `U'` is all of `U`, the invariant vectors of two `U`-modules
are the maps of modules from the trivial one. -/
theorem mem_momentInvariants_iff_isRepHom (hU : (locallyFinitePart k U).1 = ⊤)
    (τ : U →ₐ[k] Module.End k M) (z : Z.V ⊗[k] M) :
    z ∈ momentInvariants (τ.comp (locallyFinitePart k U).1.val) Z ↔
      IsRepHom (trivialRep k U) (tensorRep Z.ρ τ) (LinearMap.toSpanSingleton k _ z) := by
  have e : ∀ x : U, LinearMap.toSpanSingleton k _ z ∘ₗ trivialRep k U x =
      tensorRep Z.ρ τ x ∘ₗ LinearMap.toSpanSingleton k _ z ↔
        tensorRep Z.ρ τ x z = (Coalgebra.counit x : k) • z := fun x => by
    refine ⟨fun h => ?_, fun h => LinearMap.ext_ring ?_⟩
    · simpa [trivialRep_apply] using (LinearMap.congr_fun h 1).symm
    · simpa [trivialRep_apply] using h.symm
  refine ⟨fun hz x => (e x).2 ?_, fun hz x => ?_⟩
  · have hx : x ∈ (locallyFinitePart k U).1 := hU ▸ Algebra.mem_top
    rw [← momentAction_of_rep Z τ ⟨x, hx⟩]
    exact hz ⟨x, hx⟩
  · rw [momentAction_of_rep Z τ x]
    exact (e x).1 (hz x)

end MomentAction

section Invariants

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {M : Type x} [AddCommGroup M] [Module k M] (α : 𝓡.EllipticDouble →ₐ[k] Module.End k M)
  {μ : (locallyFinitePart k U).1 →ₐ[k] 𝓡.EllipticDouble}
  (hμ : FurtherTheory.IsQuantumMomentMap (locallyFinitePart k U).2.1 (locallyFinitePart k U).2.2
    𝓡.EllipticDouble.2.1 μ)

include hμ in
/-- For a quantum moment map the action commutes with the canonical matrices of `Z`. -/
theorem commute_momentAction (Z : FDRep k U) (hZ : 𝓡.category Z) (x : (locallyFinitePart k U).1) :
    Commute (momentAction (α.comp μ) Z x)
        (actOn k Z.V 𝓡.EllipticDouble α (EllipticDouble.matA 𝓡 Z hZ)) ∧
      Commute (momentAction (α.comp μ) Z x)
        (actOn k Z.V 𝓡.EllipticDouble α (EllipticDouble.matB 𝓡 Z hZ)) :=
  (EllipticDouble.isUnit_actOn_commute Z hZ α hμ).2.2 x

/-- A map of quantum D-modules carries invariants to invariants. -/
theorem lTensor_mem_momentInvariants_functorial {M' : Type x} [AddCommGroup M'] [Module k M']
    (α' : 𝓡.EllipticDouble →ₐ[k] Module.End k M') {f : M →ₗ[k] M'}
    (hf : ∀ d m, f (α d m) = α' d (f m)) {Z : FDRep k U} {z : Z.V ⊗[k] M}
    (hz : z ∈ momentInvariants (α.comp μ) Z) : f.lTensor Z.V z ∈ momentInvariants (α'.comp μ) Z :=
  lTensor_mem_momentInvariants (fun x => LinearMap.ext (hf (μ x))) hz

variable (V : FDRep k U) (hV : 𝓡.category V)

include hμ

/-- The operators `T_i` keep the invariants. -/
theorem braidOperator_mem_momentInvariants (n i : ℕ) {z : (tensorPower V n).V ⊗[k] M}
    (hz : z ∈ momentInvariants (α.comp μ) (tensorPower V n)) :
    𝓡.braidOperator M V hV n i z ∈ momentInvariants (α.comp μ) (tensorPower V n) := by
  rcases le_or_gt n (i + 1) with h | h
  · rwa [FurtherTheory.QuantumDModule.braidOperator_of_le 𝓡 V hV h]
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨ρ, hρ⟩ := EllipticDouble.exists_braidGroup_action V hV α hμ n
    have h' := (hρ ⟨z, hz⟩).1 ⟨i, by omega⟩
    exact h' ▸ (ρ (EllipticBraid.exchange True _) ⟨z, hz⟩).2

/-- `X_1` and `Y_1`: for a module over `D_q(U)` the operators at `A_V` and `B_V` are invertible,
the inverses being the operators of `A_V⁻¹` and `B_V⁻¹`, and they keep the invariants. -/
theorem lastFactorOperator_ellipticDouble (n : ℕ) :
    ∀ e ∈ ({EllipticDouble.matA 𝓡 V hV, EllipticDouble.matB 𝓡 V hV} :
        Set (Module.End k V.V ⊗[k] 𝓡.EllipticDouble)),
      lastFactorOperator α V n e * lastFactorOperator α V n (Ring.inverse e) = 1 ∧
        lastFactorOperator α V n (Ring.inverse e) * lastFactorOperator α V n e = 1 ∧
        ∀ z ∈ momentInvariants (α.comp μ) (tensorPower V (n + 1)),
          lastFactorOperator α V n e z ∈ momentInvariants (α.comp μ) (tensorPower V (n + 1)) := by
  have inv : ∀ e : Module.End k V.V ⊗[k] 𝓡.EllipticDouble, IsUnit e →
      lastFactorOperator α V n e * lastFactorOperator α V n (Ring.inverse e) = 1 ∧
        lastFactorOperator α V n (Ring.inverse e) * lastFactorOperator α V n e = 1 := fun e he =>
    ⟨by rw [← (lastFactorOperator_mul α V n _ _).1, Ring.mul_inverse_cancel _ he,
        (lastFactorOperator_mul α V n 1 1).2],
      by rw [← (lastFactorOperator_mul α V n _ _).1, Ring.inverse_mul_cancel _ he,
        (lastFactorOperator_mul α V n 1 1).2]⟩
  obtain ⟨ρ, hρ⟩ := EllipticDouble.exists_braidGroup_action V hV α hμ n
  rintro e (rfl | rfl)
  · refine ⟨(inv _ ((EllipticDouble.isFusionFamily_matA 𝓡).isUnit V hV)).1,
      (inv _ ((EllipticDouble.isFusionFamily_matA 𝓡).isUnit V hV)).2, fun z hz => ?_⟩
    have h := (hρ ⟨z, hz⟩).2.1
    exact h ▸ (ρ (EllipticBraid.horizontalLoop True (Fin.last n)) ⟨z, hz⟩).2
  · refine ⟨(inv _ ((EllipticDouble.isFusionFamily_matB 𝓡).isUnit V hV)).1,
      (inv _ ((EllipticDouble.isFusionFamily_matB 𝓡).isUnit V hV)).2, fun z hz => ?_⟩
    have h := (hρ ⟨z, hz⟩).2.2
    exact h ▸ (ρ (EllipticBraid.verticalLoop True (Fin.last n)) ⟨z, hz⟩).2

end Invariants

/-- The quantum moment map of a factorizable ribbon Hopf algebra of finite dimension takes the
matrices `(ρ_W ⊗ id)(R₂₁ R)` to `momentMatrix`. -/
theorem exists_momentMap_momentMatrix {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] {𝓡 : RibbonCompletion k U} [𝓡.LOperators] (hF : 𝓡.IsFactorizable) :
    ∃ μ : (locallyFinitePart k U).1 →ₐ[k] 𝓡.EllipticDouble,
      FurtherTheory.IsQuantumMomentMap (locallyFinitePart k U).2.1 (locallyFinitePart k U).2.2
        𝓡.EllipticDouble.2.1 μ ∧
      ∀ W hW (t : Module.End k W.V ⊗[k] (locallyFinitePart k U).1),
        (locallyFinitePart k U).1.val.toLinearMap.lTensor _ t = 𝓡.monodromy W hW →
          μ.toLinearMap.lTensor _ t =
            𝓡.momentMatrix W hW (EllipticDouble.matA 𝓡 W hW) (EllipticDouble.matB 𝓡 W hW) :=
  exists_momentMap_of_isFactorizable hF

section Counit

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {M : Type x}
  [AddCommGroup M] [Module k M] {σ : (locallyFinitePart k U).1 →ₐ[k] Module.End k M}
  (h : ∀ x : (locallyFinitePart k U).1, σ x = algebraMap k _ (Coalgebra.counit (x : U)))
  (Z : FDRep k U)

include h

/-- If `U'` acts on `M` by the counit, it acts on `Z` alone, in the usual way. -/
theorem momentAction_of_counit (x : (locallyFinitePart k U).1) :
    momentAction σ Z x = (Z.ρ x).rTensor M := by
  let τ : U →ₐ[k] Module.End k M := (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k U)
  have h' : ∀ t : U ⊗[k] U, Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map Z.ρ τ t) =
        (Z.ρ (TensorProduct.rid k U ((Coalgebra.counit (R := k)).lTensor U t))).rTensor M :=
    fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, LinearMap.rTensor_add, hp, hq]
      | tmul u y =>
        refine TensorProduct.ext' fun z m => ?_
        simp [τ, Module.endTensorEndAlgHom_apply, Algebra.ofId_apply, smul_tmul']
  obtain rfl : σ = τ.comp (locallyFinitePart k U).1.val := AlgHom.ext h
  rw [momentAction_of_rep Z τ x, tensorRep_apply, h', Coalgebra.lTensor_counit_comul,
    TensorProduct.rid_tmul, one_smul]

/-- The invariants are then those of `Z`. -/
theorem tmul_mem_momentInvariants_of_counit (z : Z.V) {m : M} (hm : m ≠ 0) :
    z ⊗ₜ[k] m ∈ momentInvariants σ Z ↔
      ∀ x : (locallyFinitePart k U).1, Z.ρ x z = (Coalgebra.counit (x : U) : k) • z := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hm
  refine forall_congr' fun x => ?_
  rw [momentAction_of_counit h, LinearMap.rTensor_tmul, smul_tmul']
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have e' := congrArg (fun s => (φ m)⁻¹ • TensorProduct.rid k Z.V (φ.lTensor Z.V s)) e
  simpa [smul_smul, inv_mul_cancel₀ hφ, ← mul_assoc] using e'

end Counit

/-- A left integral of a finite-dimensional `U` takes every vector to an invariant one, and the
invariants of `U ⊗ M` are not zero. -/
theorem momentAction_isLeftIntegral {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] {M : Type x} [AddCommGroup M] [Module k M]
    (σ : (locallyFinitePart k U).1 →ₐ[k] Module.End k M) {Λ : (locallyFinitePart k U).1}
    (hΛ : IsLeftIntegral k (Λ : U)) :
    (∀ (Z : FDRep k U) z, momentAction σ Z Λ z ∈ momentInvariants σ Z) ∧
      (Λ ≠ 0 → ∀ m : M, m ≠ 0 →
        momentAction σ ⟨U, Algebra.lmul k U⟩ Λ ((1 : U) ⊗ₜ[k] m) ≠ 0) := by
  refine ⟨fun Z z x => ?_, fun h0 m hm hz => ?_⟩
  · rw [← Module.End.mul_apply, ← map_mul, show x * Λ = (Coalgebra.counit (x : U) : k) • Λ from
      Subtype.ext (hΛ x), map_smul, LinearMap.smul_apply]
  · obtain ⟨φ, hφ0, hφ⟩ := exists_isRightIntegralOn_ne_zero k U
    let τ : U →ₐ[k] Module.End k M := σ.comp ((Subalgebra.topEquiv.symm.trans
      (Subalgebra.equivOfEq _ _ (locallyFinitePart_eq_top k).symm)).toAlgHom)
    have h : ∀ t : U ⊗[k] U, TensorProduct.lid k M (φ.rTensor M
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map (Algebra.lmul k U) τ t) ((1 : U) ⊗ₜ[k] m))) =
        τ (TensorProduct.lid k U (φ.rTensor U t)) m := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
      | tmul a b => simp [Module.endTensorEndAlgHom_apply]
    have h' := h (Coalgebra.comul (Λ : U))
    rw [hφ, map_smul, map_one, ← tensorRep_apply, ← momentAction_of_rep ⟨U, Algebra.lmul k U⟩ τ Λ,
      show τ.comp (locallyFinitePart k U).1.val = σ from rfl, hz] at h'
    refine smul_ne_zero (hφ.apply_isLeftIntegral_ne_zero hφ0 hΛ fun h => h0 (Subtype.ext h)) hm ?_
    simpa using h'.symm

/-- Where `U` acts faithfully on `M` by the matrices `B_W`, every vector of `1 ⊗ M` is invariant
only if `U` is commutative. -/
theorem commute_of_momentInvariants_eq_top {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] {𝓡 : RibbonCompletion k U} [𝓡.LOperators] (hF : 𝓡.IsFactorizable)
    {M : Type x} [AddCommGroup M] [Module k M] {α : 𝓡.EllipticDouble →ₐ[k] Module.End k M}
    {μ : (locallyFinitePart k U).1 →ₐ[k] 𝓡.EllipticDouble}
    (hμ : FurtherTheory.IsQuantumMomentMap (locallyFinitePart k U).2.1 (locallyFinitePart k U).2.2
      𝓡.EllipticDouble.2.1 μ) {j : U →ₐ[k] Module.End k M} (hj : Function.Injective j)
    (hB : ∀ W hW, Algebra.TensorProduct.map (AlgHom.id k _) α (EllipticDouble.matB 𝓡 W hW) =
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) j (𝓡.monodromy W hW))
    (htop : momentInvariants (α.comp μ) (FDRep.trivial k U) = ⊤) (x y : U) : x * y = y * x := by
  have h : ∀ x : (locallyFinitePart k U).1, α (μ x) = algebraMap k _ (Coalgebra.counit (x : U)) :=
    fun x => LinearMap.ext fun m => ((mem_momentInvariants_trivial _ m).1
      (htop ▸ Submodule.mem_top) x).trans (by simp [Algebra.algebraMap_eq_smul_one])
  obtain ⟨e, he⟩ := exists_rossoEquiv hF
  refine sub_eq_zero.1 (LOperators.hasEnoughModules (𝓡 := 𝓡) _ fun W hW => ?_)
  rw [map_sub, sub_eq_zero, map_mul, map_mul]
  have h₁ : Commute (W.ρ x ⊗ₜ[k] (1 : U)) (𝓡.monodromy W hW) := by
    have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) j) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := Module.End k W.V) j.toLinearMap hj
    refine hinj (endTensorEnd_injective ?_)
    have hc := (commute_momentAction α hμ W hW
      ⟨x, locallyFinitePart_eq_top k (U := U) ▸ Algebra.mem_top⟩).2
    rw [momentAction_of_counit (σ := α.comp μ) h] at hc
    have e₁ : Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map (AlgHom.id k _) j (W.ρ x ⊗ₜ[k] (1 : U))) =
          (W.ρ x).rTensor M :=
      TensorProduct.ext' fun w m => by simp [Module.endTensorEndAlgHom_apply]
    have e₂ : actOn k W.V 𝓡.EllipticDouble α (EllipticDouble.matB 𝓡 W hW) =
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map (AlgHom.id k _) j (𝓡.monodromy W hW)) :=
      congrArg (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (hB W hW)
    rw [map_mul, map_mul, map_mul, map_mul, e₁, ← e₂]
    exact hc.eq
  have h₂ : ∀ ω : Module.Dual k (Module.End k W.V),
      𝓡.coefficient W hW (ω ∘ₗ LinearMap.mulLeft k (W.ρ x)) =
        𝓡.coefficient W hW (ω ∘ₗ LinearMap.mulRight k (W.ρ x)) := fun ω => by
    refine e.injective ?_
    have e₃ : ∀ t : Module.End k W.V ⊗[k] U,
        entry U (ω ∘ₗ LinearMap.mulLeft k (W.ρ x)) t = entry U ω ((W.ρ x ⊗ₜ[k] 1) * t) ∧
          entry U (ω ∘ₗ LinearMap.mulRight k (W.ρ x)) t = entry U ω (t * (W.ρ x ⊗ₜ[k] 1)) :=
      fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [map_add, mul_add, add_mul, hp.1, hp.2, hq.1, hq.2, and_self]
        | tmul f u => simp [entry]
    rw [he, he, (e₃ _).1, (e₃ _).2, h₁.eq]
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ω => ?_)
  rw [map_sub, sub_eq_zero]
  exact congrArg (fun f : 𝓡.coefficientSpace => (f : Module.Dual k U) y) (h₂ ω)

/-- **Equivariant maps.** Let a finite group `G` act on the functions on `G` by conjugation, the
adjoint action of its group algebra with `R = 1`. For a representation `Z` the elements of `Z ⊗ M`
are the maps `F : G → Z`, and the invariants are those with `F(g p g⁻¹) = g F(p)`. -/
theorem exists_equivariantMaps {k : Type u} [Field k] {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] :
    ∃ α : (trivialCompletion k (MonoidAlgebra k G)).DiffOp →ₐ[k] Module.End k (G → k),
      (∀ g ψ p, α (DiffOp.ofU _ (MonoidAlgebra.of k G g)) ψ p = ψ (g⁻¹ * p)) ∧
      ∀ (Z : FDRep k (MonoidAlgebra k G)) (z : Z.V ⊗[k] (G → k)),
        z ∈ momentInvariants (α.comp (DiffOp.adjoint _)) Z ↔
          ∀ g p, piScalarRight k k Z.V G z (g * p * g⁻¹) =
            Z.ρ (MonoidAlgebra.of k G g) (piScalarRight k k Z.V G z p) := by
  obtain ⟨α, h₁, h⟩ := DiffOp.AdjointSanity.exists_conjugation (k := k) (G := G)
  refine ⟨α, h₁, fun Z z => ?_⟩
  have hU : ∀ y : MonoidAlgebra k G, y ∈ (locallyFinitePart k (MonoidAlgebra k G)).1 := fun y =>
    locallyFinitePart_eq_top k (U := MonoidAlgebra k G) ▸ Algebra.mem_top
  have e : ∀ g p (t : Z.V ⊗[k] (G → k)), piScalarRight k k Z.V G
      (momentAction (α.comp (DiffOp.adjoint _)) Z ⟨_, hU (MonoidAlgebra.of k G g)⟩ t) p =
        Z.ρ (MonoidAlgebra.of k G g) (piScalarRight k k Z.V G t (g⁻¹ * p * g)) := fun g p t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht]
    | tmul v ψ =>
      rw [momentAction_of_isGroupLikeElem _ Z (MonoidAlgebra.isGroupLikeElem_of g)]
      refine Eq.trans ?_ (map_smul _ _ _).symm
      exact congrArg (· • Z.ρ (MonoidAlgebra.of k G g) v) (h _ g rfl ψ p)
  refine ⟨fun H g p => ?_, fun H x => ?_⟩
  · have h2 := (e g (g * p * g⁻¹) z).symm
    rw [H, show g⁻¹ * (g * p * g⁻¹) * g = p by group] at h2
    refine Eq.trans ?_ h2.symm
    simp
  · obtain ⟨x, hx⟩ := x
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      refine (piScalarRight k k Z.V G).injective (funext fun p => (e g p z).trans ?_)
      rw [← H, show g * (g⁻¹ * p * g) * g⁻¹ = p by group]
      simp
    | add a b ha hb =>
      have h2 : (⟨a + b, hx⟩ : (locallyFinitePart k (MonoidAlgebra k G)).1) =
        ⟨a, hU a⟩ + ⟨b, hU b⟩ := rfl
      rw [h2, map_add, LinearMap.add_apply, ha, hb, ← add_smul, ← map_add]
      rfl
    | smul r a ha =>
      have h2 : (⟨r • a, hx⟩ : (locallyFinitePart k (MonoidAlgebra k G)).1) = r • ⟨a, hU a⟩ := rfl
      rw [h2, map_smul, LinearMap.smul_apply, ha, smul_smul]
      simp

/-- **The usual invariants**: where the algebra of an abelian group acts on `M` by the counit,
`z ⊗ m` is invariant exactly when the group fixes `z`. -/
theorem tmul_mem_momentInvariants_group {k : Type u} [Field k] {G : Type v} [CommGroup G]
    {M : Type x} [AddCommGroup M] [Module k M] (Z : FDRep k (MonoidAlgebra k G)) (z : Z.V) {m : M}
    (hm : m ≠ 0) :
    z ⊗ₜ[k] m ∈ momentInvariants (((Algebra.ofId k (Module.End k M)).comp
        (Bialgebra.counitAlgHom k (MonoidAlgebra k G))).comp (locallyFinitePart k _).1.val) Z ↔
      z ∈ Representation.invariants
        ((Z.ρ : MonoidAlgebra k G →* Module.End k Z.V).comp (MonoidAlgebra.of k G)) := by
  rw [tmul_mem_momentInvariants_of_counit (fun x => ?_) Z z hm]
  · refine ⟨fun h g => ?_, fun h x => ?_⟩
    · have hc := (Hopf.adjoint_eq_counit_smul_iff_central (R := k) (MonoidAlgebra.of k G g)).2
        fun y => mul_comm y _
      have hg : MonoidAlgebra.of k G g ∈ (locallyFinitePart k (MonoidAlgebra k G)).1 :=
        HopfAlgebra.mem_adLocallyFinitePart_of_forall (Submodule.span k {MonoidAlgebra.of k G g})
          fun x => hc x ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      exact (h ⟨_, hg⟩).trans (by
        rw [(MonoidAlgebra.isGroupLikeElem_of g).counit_eq_one, one_smul])
    · generalize (x : MonoidAlgebra k G) = y
      induction y using MonoidAlgebra.induction_on with
      | of g =>
        rw [(MonoidAlgebra.isGroupLikeElem_of g).counit_eq_one, one_smul]
        exact h g
      | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_smul]
      | smul r a ha => rw [map_smul, map_smul, LinearMap.smul_apply, ha, smul_assoc]
  · rfl

open Hopf.CyclicThree in
/-- The quantum D-module of functions on `ℤ/3`, for the R-matrix of a non-degenerate bicharacter.
The moment map acts on it by the counit, so every vector of `1 ⊗ M` is invariant, but only `0` in
`χ ⊗ M` for a character `χ ≠ 1`. -/
theorem momentInvariants_cyclicThree {k : Type} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    let 𝓡 := CyclicThree.completion hζ
    ∃ (μ : (locallyFinitePart k (MonoidAlgebra k (Multiplicative (ZMod 3)))).1 →ₐ[k]
        𝓡.EllipticDouble)
      (α : 𝓡.EllipticDouble →ₐ[k] Module.End k (Multiplicative (ZMod 3) → k)),
      FurtherTheory.IsQuantumMomentMap (locallyFinitePart k _).2.1 (locallyFinitePart k _).2.2
        𝓡.EllipticDouble.2.1 μ ∧
      (∀ W (t : Module.End k W.V ⊗[k] (locallyFinitePart k _).1),
        (locallyFinitePart k _).1.val.toLinearMap.lTensor _ t = 𝓡.monodromy W trivial →
          μ.toLinearMap.lTensor _ t = 𝓡.momentMatrix W trivial (EllipticDouble.matA 𝓡 W trivial)
            (EllipticDouble.matB 𝓡 W trivial)) ∧
        momentInvariants (α.comp μ) (CyclicThree.characterModule hζ) = ⊥ ∧
        momentInvariants (α.comp μ) (FDRep.trivial k _) = ⊤ := by
  intro 𝓡
  have hF : 𝓡.IsFactorizable :=
    (EllipticDouble.Sanity.isFactorizable_ofRibbonElement_iff_isFactorizable _).2
      (Hopf.CyclicThree.isFactorizable_rMatrix_gen hζ)
  obtain ⟨μ, hμ, hval⟩ := exists_momentMap_of_isFactorizable hF
  obtain ⟨α, hα⟩ := CyclicThree.exists_functionHom hζ
  have h : ∀ x : (locallyFinitePart k (MonoidAlgebra k (Multiplicative (ZMod 3)))).1,
      α (μ x) = algebraMap k _ (Coalgebra.counit
        (x : MonoidAlgebra k (Multiplicative (ZMod 3)))) := fun x => by
    obtain ⟨W, hW, ω, hx⟩ := exists_eq_entry_monodromy hF x
    rw [momentMap_entry hval hx, hx, counit_entry_monodromy]
    refine (lid_rTensor_lTensor ω α.toLinearMap _).symm.trans ?_
    rw [← map_id_eq_lTensor, map_momentMatrix 𝓡 α W hW
      ((EllipticDouble.isFusionFamily_matA 𝓡).isUnit W hW)
      ((EllipticDouble.isFusionFamily_matB 𝓡).isUnit W hW)]
    refine (congrArg (entry _ ω) (((congrArg₂ (𝓡.momentMatrix W hW) (hα W).1 (hα W).2).trans
      (CyclicThree.commutator_functions hζ W)))).trans ?_
    simp [entry, Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one]
  refine ⟨μ, α, hμ, fun W => hval W trivial, eq_bot_iff.2 fun t ht => ?_,
    eq_top_iff.2 fun t _ => ?_⟩ <;> obtain ⟨m, rfl⟩ : ∃ m, t = (1 : k) ⊗ₜ[k] m :=
      ⟨TensorProduct.lid k _ t, ((TensorProduct.lid k _).symm_apply_apply t).symm⟩
  · by_contra hm
    have h1 := (tmul_mem_momentInvariants_of_counit h (CyclicThree.characterModule hζ) (1 : k)
      (fun h0 => hm (by rw [h0, tmul_zero]; exact zero_mem _))).1 ht
      ⟨gen k, locallyFinitePart_eq_top k (U := MonoidAlgebra k (Multiplicative (ZMod 3))) ▸
        Algebra.mem_top⟩
    change MonoidAlgebra.lift k k _ (CyclicThree.character hζ) (gen k) * 1 =
      (Coalgebra.counit (gen k) : k) * 1 at h1
    rw [(CyclicThree.lift_character_gen hζ).1, (isGroupLikeElem_gen k).counit_eq_one, mul_one,
      mul_one] at h1
    refine Invertible.ne_zero (3 : k) ?_
    linear_combination hζ - (ζ + 2) * h1
  · exact (mem_momentInvariants_trivial _ m).2 fun x => LinearMap.congr_fun (h x) m

/-- A factorizable `U` of finite dimension is a module `M` over `D_U`.  If `U` is not commutative,
not every vector of `1 ⊗ M` is invariant. -/
theorem exists_momentInvariants_ne_top {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] (𝓡 : RibbonCompletion k U) [𝓡.LOperators] (hF : 𝓡.IsFactorizable) {x y : U}
    (hxy : x * y ≠ y * x) :
    ∃ α : 𝓡.DiffOp →ₐ[k] Module.End k U, ∀ {μ : (locallyFinitePart k U).1 →ₐ[k] 𝓡.EllipticDouble},
      FurtherTheory.IsQuantumMomentMap (locallyFinitePart k U).2.1 (locallyFinitePart k U).2.2
        𝓡.EllipticDouble.2.1 μ →
      momentInvariants ((DiffOp.restrict 𝓡 α).comp μ) (FDRep.trivial k U) ≠ ⊤ := by
  obtain ⟨ψ, hψ⟩ := DiffOp.exists_algHom_regular 𝓡
  refine ⟨ψ, fun hμ htop => hxy (commute_of_momentInvariants_eq_top hF hμ (j := Algebra.lmul k U)
    (fun p q e => by simpa using LinearMap.congr_fun e 1) (fun W hW => ?_) htop x y)⟩
  have h : Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (DiffOp.ofEllipticDouble 𝓡)
      (EllipticDouble.matB 𝓡 W hW) = DiffOp.matB 𝓡 W hW :=
    (Classical.choose_spec (p := fun φ : 𝓡.EllipticDouble →ₐ[k] 𝓡.DiffOp =>
      ∀ (W : FDRep k U) (hW : 𝓡.category W),
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ (EllipticDouble.matA 𝓡 W hW) =
            DiffOp.matA 𝓡 W hW ∧
          Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ
            (EllipticDouble.matB 𝓡 W hW) = DiffOp.matB 𝓡 W hW) _ W hW).2
  have e : Algebra.lmul k U = ψ.comp (DiffOp.ofU 𝓡) := AlgHom.ext fun x => (hψ x).symm
  rw [e, DiffOp.restrict, map_id_eq_lTensor, map_id_eq_lTensor, AlgHom.comp_toLinearMap,
    AlgHom.comp_toLinearMap, LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply,
    ← map_id_eq_lTensor (DiffOp.ofEllipticDouble 𝓡), h]
  rfl

/-- The double of the symmetric group on three letters, a factorizable ribbon Hopf algebra, is a
module over `D_U` for which the quantum moment map does not act by the counit. -/
theorem exists_momentInvariants_groupDouble_ne_top :
    let U := DrinfeldDouble ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
    ∃ (𝓡 : RibbonCompletion ℚ U) (_ : 𝓡.LOperators) (α : 𝓡.DiffOp →ₐ[ℚ] Module.End ℚ U)
      (μ : (locallyFinitePart ℚ U).1 →ₐ[ℚ] 𝓡.EllipticDouble),
      FurtherTheory.IsQuantumMomentMap (locallyFinitePart ℚ U).2.1 (locallyFinitePart ℚ U).2.2
        𝓡.EllipticDouble.2.1 μ ∧
      momentInvariants ((DiffOp.restrict 𝓡 α).comp μ) (FDRep.trivial ℚ U) ≠ ⊤ := by
  intro U
  have hv := DrinfeldDouble.isRibbonElement_drinfeldElement_rMatrix_group ℚ (Equiv.Perm (Fin 3))
  let _ := ofRibbonElement.lOperators hv (ofRibbonElement.hasEnoughModules hv)
  have hF := (EllipticDouble.Sanity.isFactorizable_ofRibbonElement_iff_isFactorizable hv).2
    (DrinfeldDouble.isFactorizable_rMatrix ℚ _)
  obtain ⟨μ, hμ, -⟩ := exists_momentMap_of_isFactorizable hF
  obtain ⟨α, hα⟩ := exists_momentInvariants_ne_top (ofRibbonElement hv) hF
    (x := DrinfeldDouble.inr ℚ _ (MonoidAlgebra.of ℚ _ (Equiv.swap 0 1)))
    (y := DrinfeldDouble.inr ℚ _ (MonoidAlgebra.of ℚ _ (Equiv.swap 1 2))) fun h => by
      rw [DrinfeldDouble.inr_mul_inr, DrinfeldDouble.inr_mul_inr, ← map_mul, ← map_mul] at h
      have h' := MonoidAlgebra.of_injective (R := ℚ) ((DrinfeldDouble.inrInv_inr _).symm.trans
        ((congrArg (DrinfeldDouble.inrInv ℚ _) h).trans (DrinfeldDouble.inrInv_inr _)))
      revert h'
      decide
  exact ⟨_, _, α, μ, hμ, hα hμ⟩

end Hopf.RibbonCompletion.OperatorsSanity

end
