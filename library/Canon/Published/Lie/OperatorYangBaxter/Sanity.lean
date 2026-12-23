/-
Tests for the operator form of the classical Yang–Baxter equation.
-/
import Canon.Algebra.Lie.YangBaxter.Spectral
import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.Lie.TensorPower
import Canon.Published.Lie.OperatorYangBaxter
import Canon.Published.Lie.TensorOperator

/-!
# The operator form of the classical Yang–Baxter equation: tests

* The adjoint for the Killing form is characterised by its defining identity.
* Yang's solution `u⁻¹` and, as an operator that is no solution, the constant family `1`.
* For a family with `R(v)* = -R(-v)` the equation has its usual form without adjoints.
* The equation holds for the family of a function `r` with values in `g ⊗ g` exactly when the
  commutators of `r₁₂(u)`, `r₁₃(u + v)` and `r₂₃(v)` have sum zero.
-/

namespace Published.Lie

open TensorProduct UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The endomorphism of `g` that the Killing form makes of a tensor: `a ⊗ b` becomes
`x ↦ κ(b, x) a`. -/
noncomputable def killingOperator : g ⊗[ℂ] g →ₗ[ℂ] Module.End ℂ g :=
  tensorOperator (killingForm ℂ g) ∘ₗ (TensorProduct.comm ℂ g g).toLinearMap

/-- The endomorphism of a pure tensor. -/
theorem killingOperator_tmul (a b x : g) :
    killingOperator (a ⊗ₜ[ℂ] b) x = killingForm ℂ g b x • a := by
  simp [killingOperator, tensorOperator, dualTensorHom_apply]

/-- The contraction `p ⊗ (q ⊗ s) ↦ κ(x, q) κ(y, s) p`. -/
noncomputable def contractTail (x y : g) : g ⊗[ℂ] (g ⊗[ℂ] g) →ₗ[ℂ] g :=
  (TensorProduct.rid ℂ g).toLinearMap ∘ₗ LinearMap.lTensor g
    (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (killingForm ℂ g x) (killingForm ℂ g y))

theorem contractTail_tmul (x y p q s : g) : contractTail x y (p ⊗ₜ[ℂ] (q ⊗ₜ[ℂ] s)) =
    (killingForm ℂ g x q * killingForm ℂ g y s) • p := by
  simp [contractTail]

/-- The element `p ⊗ (q ⊗ s)` placed in the third tensor power of the enveloping algebra. -/
noncomputable def threeFactors :
    g ⊗[ℂ] (g ⊗[ℂ] g) →ₗ[ℂ] ⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ g :=
  TensorProduct.lift (LinearMap.compl₂
    ((LinearMap.mul ℂ (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ g)).comp (legι ℂ g 3 0))
    (legPair ℂ g 3 1 2))

theorem threeFactors_tmul (p q s : g) : threeFactors (p ⊗ₜ[ℂ] (q ⊗ₜ[ℂ] s)) =
    legι ℂ g 3 0 p * (legι ℂ g 3 1 q * legι ℂ g 3 2 s) :=
  rfl

/-- The commutator of `a₁₂` and `b₁₃`. -/
theorem exists_commutator_one (a b : g ⊗[ℂ] g) : ∃ T : g ⊗[ℂ] (g ⊗[ℂ] g),
    threeFactors T = legPair ℂ g 3 0 1 a * legPair ℂ g 3 0 2 b -
      legPair ℂ g 3 0 2 b * legPair ℂ g 3 0 1 a ∧
    ∀ x y, contractTail x y T = ⁅killingOperator a x, killingOperator b y⁆ := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add a a' ha ha' =>
    obtain ⟨T, h, hT⟩ := ha
    obtain ⟨T', h', hT'⟩ := ha'
    exact ⟨T + T', by rw [map_add, h, h', map_add]; noncomm_ring, fun x y => by simp [hT, hT']⟩
  | tmul p q =>
    induction b using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a a' ha ha' =>
      obtain ⟨T, h, hT⟩ := ha
      obtain ⟨T', h', hT'⟩ := ha'
      exact ⟨T + T', by rw [map_add, h, h', map_add]; noncomm_ring, fun x y => by simp [hT, hT']⟩
    | tmul u v =>
      refine ⟨⁅p, u⁆ ⊗ₜ[ℂ] (q ⊗ₜ[ℂ] v), ?_, fun x y => ?_⟩
      · have h1 := legι_commute ℂ g 3 (i := 1) (j := 0) (by decide) q u
        have h2 := legι_commute ℂ g 3 (i := 2) (j := 0) (by decide) v p
        have h3 := legι_commute ℂ g 3 (i := 2) (j := 1) (by decide) v q
        change _ = legι ℂ g 3 0 p * legι ℂ g 3 1 q * (legι ℂ g 3 0 u * legι ℂ g 3 2 v) -
          legι ℂ g 3 0 u * legι ℂ g 3 2 v * (legι ℂ g 3 0 p * legι ℂ g 3 1 q)
        rw [threeFactors_tmul, legι_lie, mul_assoc, h1.left_comm, mul_assoc (legι ℂ g 3 0 u),
          h2.left_comm, h3.eq]
        noncomm_ring
      · rw [contractTail_tmul, killingOperator_tmul, killingOperator_tmul, smul_lie, lie_smul,
          smul_smul, LieModule.traceForm_comm ℂ g g x, LieModule.traceForm_comm ℂ g g y]

/-- The commutator of `a₁₂` and `b₂₃`. -/
theorem exists_commutator_two (a b : g ⊗[ℂ] g) : ∃ T : g ⊗[ℂ] (g ⊗[ℂ] g),
    threeFactors T = legPair ℂ g 3 0 1 a * legPair ℂ g 3 1 2 b -
      legPair ℂ g 3 1 2 b * legPair ℂ g 3 0 1 a ∧
    ∀ x y, contractTail x y T = killingOperator a ⁅killingOperator b y, x⁆ := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add a a' ha ha' =>
    obtain ⟨T, h, hT⟩ := ha
    obtain ⟨T', h', hT'⟩ := ha'
    exact ⟨T + T', by rw [map_add, h, h', map_add]; noncomm_ring, fun x y => by simp [hT, hT']⟩
  | tmul p q =>
    induction b using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a a' ha ha' =>
      obtain ⟨T, h, hT⟩ := ha
      obtain ⟨T', h', hT'⟩ := ha'
      exact ⟨T + T', by rw [map_add, h, h', map_add]; noncomm_ring, fun x y => by simp [hT, hT']⟩
    | tmul u v =>
      refine ⟨p ⊗ₜ[ℂ] (⁅q, u⁆ ⊗ₜ[ℂ] v), ?_, fun x y => ?_⟩
      · have h1 := legι_commute ℂ g 3 (i := 2) (j := 0) (by decide) v p
        have h2 := legι_commute ℂ g 3 (i := 1) (j := 0) (by decide) u p
        have h3 := legι_commute ℂ g 3 (i := 2) (j := 1) (by decide) v q
        change _ = legι ℂ g 3 0 p * legι ℂ g 3 1 q * (legι ℂ g 3 1 u * legι ℂ g 3 2 v) -
          legι ℂ g 3 1 u * legι ℂ g 3 2 v * (legι ℂ g 3 0 p * legι ℂ g 3 1 q)
        rw [threeFactors_tmul, legι_lie, mul_assoc (legι ℂ g 3 1 u), h1.left_comm, h3.eq,
          h2.left_comm]
        noncomm_ring
      · rw [contractTail_tmul, killingOperator_tmul, killingOperator_tmul, smul_lie, map_smul,
          smul_eq_mul, LieModule.traceForm_comm ℂ g g x, LieModule.traceForm_apply_lie_apply,
          LieModule.traceForm_comm ℂ g g y, mul_comm]

/-- The commutator of `a₁₃` and `b₂₃`. -/
theorem exists_commutator_three (a b : g ⊗[ℂ] g) : ∃ T : g ⊗[ℂ] (g ⊗[ℂ] g),
    threeFactors T = legPair ℂ g 3 0 2 a * legPair ℂ g 3 1 2 b -
      legPair ℂ g 3 1 2 b * legPair ℂ g 3 0 2 a ∧
    ∀ x y, contractTail x y T =
      killingOperator a ⁅killingOperator (TensorProduct.comm ℂ g g b) x, y⁆ := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add a a' ha ha' =>
    obtain ⟨T, h, hT⟩ := ha
    obtain ⟨T', h', hT'⟩ := ha'
    exact ⟨T + T', by rw [map_add, h, h', map_add]; noncomm_ring, fun x y => by simp [hT, hT']⟩
  | tmul p q =>
    induction b using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a a' ha ha' =>
      obtain ⟨T, h, hT⟩ := ha
      obtain ⟨T', h', hT'⟩ := ha'
      exact ⟨T + T', by rw [map_add, h, h', map_add]; noncomm_ring, fun x y => by simp [hT, hT']⟩
    | tmul u v =>
      refine ⟨p ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] ⁅q, v⁆), ?_, fun x y => ?_⟩
      · have h1 := legι_commute ℂ g 3 (i := 2) (j := 0) (by decide) v p
        have h2 := legι_commute ℂ g 3 (i := 1) (j := 0) (by decide) u p
        have h3 := legι_commute ℂ g 3 (i := 2) (j := 1) (by decide) q u
        change _ = legι ℂ g 3 0 p * legι ℂ g 3 2 q * (legι ℂ g 3 1 u * legι ℂ g 3 2 v) -
          legι ℂ g 3 1 u * legι ℂ g 3 2 v * (legι ℂ g 3 0 p * legι ℂ g 3 2 q)
        rw [threeFactors_tmul, legι_lie, mul_assoc (legι ℂ g 3 1 u), h1.left_comm,
          h2.left_comm, mul_assoc (legι ℂ g 3 0 p), h3.left_comm]
        noncomm_ring
      · rw [contractTail_tmul, TensorProduct.comm_tmul, killingOperator_tmul, killingOperator_tmul,
          smul_lie, map_smul, smul_eq_mul, LieModule.traceForm_comm ℂ g g x,
          LieModule.traceForm_comm ℂ g g y, LieModule.traceForm_apply_lie_apply]

variable [FiniteDimensional ℂ g] [LieAlgebra.IsKilling ℂ g]

/-- The adjoint is the endomorphism with `κ(f* x, y) = κ(x, f y)`. -/
theorem eq_killingAdjoint_iff (f f' : Module.End ℂ g) :
    f' = killingAdjoint f ↔ ∀ x y, killingForm ℂ g (f' x) y = killingForm ℂ g x (f y) :=
  (LinearMap.BilinForm.isAdjointPair_iff_eq_of_nondegenerate _ _ f' f).symm

/-- A multiple of the identity is its own adjoint. -/
theorem killingAdjoint_smul_one (c : ℂ) : killingAdjoint (c • (1 : Module.End ℂ g)) = c • 1 :=
  ((eq_killingAdjoint_iff _ _).2 fun x y => by simp).symm

/-- The families of multiples `f(u)` of the identity that satisfy the equation. -/
theorem operatorYangBaxterEquation_smul_one_iff (hg : ¬IsLieAbelian g) (f : ℂ → ℂ) (u v : ℂ) :
    OperatorYangBaxterEquation (fun z => f z • (1 : Module.End ℂ g)) u v ↔
      f u * f (u + v) + f (u + v) * f v = f u * f v := by
  have h (x y : g) : ⁅(f u • (1 : Module.End ℂ g)) x, (f (u + v) • (1 : Module.End ℂ g)) y⁆ +
      (f u • (1 : Module.End ℂ g)) ⁅(f v • (1 : Module.End ℂ g)) y, x⁆ +
      (f (u + v) • (1 : Module.End ℂ g)) ⁅killingAdjoint (f v • (1 : Module.End ℂ g)) x, y⁆ =
      (f u * f (u + v) + f (u + v) * f v - f u * f v) • ⁅x, y⁆ := by
    rw [killingAdjoint_smul_one]
    simp only [LinearMap.smul_apply, Module.End.one_apply, smul_lie, lie_smul, ← lie_skew y x]
    module
  simp only [OperatorYangBaxterEquation, h, smul_eq_zero, ← sub_eq_zero (b := f u * f v)]
  refine ⟨fun H => ?_, fun H x y => Or.inl H⟩
  by_contra hc
  exact hg ⟨fun x y => (H x y).resolve_left hc⟩

/-- Yang's solution `R(u) = u⁻¹`. -/
theorem operatorYangBaxterEquation_inv {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) :
    OperatorYangBaxterEquation (fun z => z⁻¹ • (1 : Module.End ℂ g)) u v := by
  by_cases hg : IsLieAbelian g
  · intro x y
    simp [hg.trivial]
  · rw [operatorYangBaxterEquation_smul_one_iff hg]
    field_simp
    ring

/-- The constant family `1` is not a solution, unless the Lie algebra is abelian. -/
theorem not_operatorYangBaxterEquation_one (hg : ¬IsLieAbelian g) (u v : ℂ) :
    ¬OperatorYangBaxterEquation (fun _ => (1 : Module.End ℂ g)) u v := by
  simpa using (operatorYangBaxterEquation_smul_one_iff hg (fun _ => 1) u v).not

/-- For a skew family, one with `R(-v)* = -R(v)`, the equation is
`[R(u) x, R(u + v) y] = R(u) [x, R(v) y] + R(u + v) [R(-v) x, y]`. -/
theorem operatorYangBaxterEquation_iff_of_skew {R : ℂ → Module.End ℂ g}
    (hR : ∀ z, killingAdjoint (R z) = -R (-z)) (u v : ℂ) :
    OperatorYangBaxterEquation R u v ↔
      ∀ x y, ⁅R u x, R (u + v) y⁆ = R u ⁅x, R v y⁆ + R (u + v) ⁅R (-v) x, y⁆ := by
  refine forall₂_congr fun x y => ?_
  rw [hR, LinearMap.neg_apply, neg_lie, map_neg, ← lie_skew (R v y) x, map_neg,
    add_assoc, ← neg_add, ← sub_eq_add_neg, sub_eq_zero]

/-- The adjoint of the endomorphism of a tensor is that of the tensor with its factors
exchanged. -/
theorem killingAdjoint_killingOperator (t : g ⊗[ℂ] g) :
    killingAdjoint (killingOperator t) = killingOperator (TensorProduct.comm ℂ g g t) := by
  refine ((eq_killingAdjoint_iff _ _).2 fun x y => ?_).symm
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | tmul a b =>
    rw [TensorProduct.comm_tmul, killingOperator_tmul, killingOperator_tmul]
    simp [LieModule.traceForm_comm ℂ g g x, mul_comm]

/-- A tensor of which all contractions vanish is zero. -/
theorem eq_zero_of_contractTail {T : g ⊗[ℂ] (g ⊗[ℂ] g)} (h : ∀ x y, contractTail x y T = 0) :
    T = 0 := by
  let b := Module.finBasis ℂ g
  let d := (killingForm ℂ g).dualBasis (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ g) b
  have hq (q : g) : ∑ j, killingForm ℂ g (b j) q • d j = q := by
    conv_rhs => rw [← d.sum_repr q]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, LieModule.traceForm_comm]
  have key (S : g ⊗[ℂ] (g ⊗[ℂ] g)) :
      ∑ j, ∑ k, contractTail (b j) (b k) S ⊗ₜ[ℂ] (d j ⊗ₜ[ℂ] d k) = S := by
    induction S using TensorProduct.induction_on with
    | zero => simp
    | add S S' hS hS' => simp only [map_add, add_tmul, Finset.sum_add_distrib, hS, hS']
    | tmul p t =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' =>
        simp only [tmul_add, map_add, add_tmul, Finset.sum_add_distrib, ht, ht']
      | tmul q s =>
        conv_rhs => rw [← hq q, ← hq s, sum_tmul, tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [tmul_sum, tmul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [contractTail_tmul, smul_tmul, smul_tmul_smul]
  rw [← key T]
  simp [h]

/-- `g ⊗ (g ⊗ g)` embeds into the third tensor power of the enveloping algebra. -/
theorem eq_zero_of_threeFactors {T : g ⊗[ℂ] (g ⊗[ℂ] g)} (h : threeFactors T = 0) : T = 0 := by
  let E := Module.End ℂ g
  let ρ := tensorRep₃ (UniversalEnvelopingAlgebra.lift ℂ (LieAlgebra.ad ℂ g))
  refine eq_zero_of_contractTail fun x y => ?_
  let D : E ⊗[ℂ] (E ⊗[ℂ] E) →ₗ[ℂ] E := (TensorProduct.rid ℂ E).toLinearMap ∘ₗ
    LinearMap.lTensor E (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map
      (LinearMap.trace ℂ g ∘ₗ LinearMap.mulLeft ℂ (LieAlgebra.ad ℂ g x))
      (LinearMap.trace ℂ g ∘ₗ LinearMap.mulLeft ℂ (LieAlgebra.ad ℂ g y)))
  have key (S : g ⊗[ℂ] (g ⊗[ℂ] g)) :
      D (ρ (threeFactors S)) = LieAlgebra.ad ℂ g (contractTail x y S) := by
    induction S using TensorProduct.induction_on with
    | zero => simp
    | add S S' hS hS' => simp only [map_add, hS, hS']
    | tmul p t =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [tmul_add, map_add, ht, ht']
      | tmul q s =>
        have hρ : ρ (threeFactors (p ⊗ₜ[ℂ] (q ⊗ₜ[ℂ] s))) =
            LieAlgebra.ad ℂ g p ⊗ₜ[ℂ] (LieAlgebra.ad ℂ g q ⊗ₜ[ℂ] LieAlgebra.ad ℂ g s) := by
          rw [threeFactors_tmul, map_mul, map_mul]
          simp [ρ, tensorRep₃_legι_zero, tensorRep₃_legι_one, tensorRep₃_legι_two]
        rw [hρ, contractTail_tmul]
        simp only [D, LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
          LinearMap.mul'_apply, LinearMap.mulLeft_apply, LinearEquiv.coe_coe,
          TensorProduct.rid_tmul, killingForm_apply_apply, map_smul]
        rfl
  have h0 := key T
  rw [h, map_zero, map_zero] at h0
  have hk : contractTail x y T ∈ (LieAlgebra.ad ℂ g).ker := LieHom.mem_ker.2 h0.symm
  rwa [LieAlgebra.ad_ker_eq_bot_of_hasTrivialRadical, LieSubmodule.mem_bot] at hk

/-- The family of endomorphisms of a function `r` with values in `g ⊗ g` satisfies the equation at
`u` and `v` exactly when `r` satisfies the classical Yang–Baxter equation there. -/
theorem operatorYangBaxterEquation_killingOperator_iff (r : ℂ → g ⊗[ℂ] g) (u v : ℂ) :
    OperatorYangBaxterEquation (fun z => killingOperator (r z)) u v ↔
      let r₁₂ := legPair ℂ g 3 0 1 (r u)
      let r₁₃ := legPair ℂ g 3 0 2 (r (u + v))
      let r₂₃ := legPair ℂ g 3 1 2 (r v)
      (r₁₂ * r₁₃ - r₁₃ * r₁₂) + (r₁₂ * r₂₃ - r₂₃ * r₁₂) + (r₁₃ * r₂₃ - r₂₃ * r₁₃) = 0 := by
  obtain ⟨T₁, h₁, h₁'⟩ := exists_commutator_one (r u) (r (u + v))
  obtain ⟨T₂, h₂, h₂'⟩ := exists_commutator_two (r u) (r v)
  obtain ⟨T₃, h₃, h₃'⟩ := exists_commutator_three (r (u + v)) (r v)
  have e : OperatorYangBaxterEquation (fun z => killingOperator (r z)) u v ↔
      ∀ x y, contractTail x y (T₁ + T₂ + T₃) = 0 := by
    simp only [OperatorYangBaxterEquation, killingAdjoint_killingOperator, map_add, h₁', h₂', h₃']
  change _ ↔ _ + _ + _ = 0
  rw [e, ← h₁, ← h₂, ← h₃, ← map_add, ← map_add]
  exact ⟨fun h => by rw [eq_zero_of_contractTail h, map_zero],
    fun h x y => by rw [eq_zero_of_threeFactors h, map_zero]⟩

/-- In terms of the families of endomorphisms, a solution in difference form on `U` is a
meromorphic function whose family satisfies the equation at all `u` and `v` such that `u`, `v` and
`u + v` are regular points in `U`. -/
theorem isDifferenceYangBaxterSolution_iff_operator (r : ℂ → g ⊗[ℂ] g) (U : Set ℂ) :
    LieAlgebra.IsDifferenceYangBaxterSolution r U ↔ LieAlgebra.IsMeromorphicMapOn r U ∧
      ∀ u v, u ∈ U → v ∈ U → u + v ∈ U → LieAlgebra.IsRegularAt r u → LieAlgebra.IsRegularAt r v →
        LieAlgebra.IsRegularAt r (u + v) →
        OperatorYangBaxterEquation (fun z => killingOperator (r z)) u v := by
  refine and_congr_right fun _ => ⟨fun H u v hu hv huv ru rv ruv => ?_, fun H a b c => ?_⟩
  · have := H (u + v) v 0
    simp only [add_sub_cancel_right, sub_zero] at this
    exact (operatorYangBaxterEquation_killingOperator_iff r u v).2 (this hu huv hv ru ruv rv)
  · intro h12 h13 h23 r12 r13 r23
    have e : a - c = (a - b) + (b - c) := by ring
    rw [e] at h13 r13 ⊢
    exact (operatorYangBaxterEquation_killingOperator_iff r _ _).1 (H _ _ h12 h23 h13 r12 r23 r13)

end Published.Lie
