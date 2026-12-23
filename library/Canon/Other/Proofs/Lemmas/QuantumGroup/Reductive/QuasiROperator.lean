import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix.Unique
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.GenericAction
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The quasi-R-matrix on pairs of integral representations

Over the field of fractions the product of the q-exponentials of a word of the longest element acts
on a pair of integral representations. Its terms are integral multiples of divided powers of root
vectors, so it preserves the representations, and so does its inverse, as each factor is `1` plus
a nilpotent operator.

## Main statements

* `Canon.RepQFd.exists_quasiROperator`: the operator and its commutation with the coproducts.
-/

open scoped TensorProduct LaurentPolynomial
open TensorProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Canon.RepQFd

open WeightRepresentation RootDatum.TriangularModel
open NegativeHalf (qVar_pow_ne_one)

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {d : ℕ} (hd : 0 < d) (V W : RepQFd R d)

/-- The tensor product of two extensions. -/
abbrev PairSpace : Type :=
  (FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]] V.obj.space) ⊗[FractionRing ℤ[T;T⁻¹]]
    (FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]] W.obj.space)

/-- A tensor product in that of the extensions. -/
def pairEmbedding : V.obj.space ⊗[ℤ[T;T⁻¹]] W.obj.space →ₗ[ℤ[T;T⁻¹]] PairSpace V W :=
  (AlgebraTensorModule.distribBaseChange ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) V.obj.space
      W.obj.space).toLinearMap.restrictScalars ℤ[T;T⁻¹] ∘ₗ
    TensorProduct.mk ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) _ 1

/-- The embedding on elementary tensors. -/
theorem pairEmbedding_tmul (v : V.obj.space) (w : W.obj.space) :
    pairEmbedding V W (v ⊗ₜ w) =
      ((1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] v) ⊗ₜ[FractionRing ℤ[T;T⁻¹]]
        ((1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] w) :=
  rfl

/-- The embedding is injective. -/
theorem pairEmbedding_injective : Function.Injective (pairEmbedding V W) := fun x y h =>
  (tmul_one_injective (K := FractionRing ℤ[T;T⁻¹]) (V := tensor V.obj W.obj))
    ((AlgebraTensorModule.distribBaseChange ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) V.obj.space
      W.obj.space).injective (a₁ := 1 ⊗ₜ x) (a₂ := 1 ⊗ₜ y) h)

/-- The operators that come from weight-preserving operators on the integral tensor product. -/
def integralOperators : Subring (Module.End (FractionRing ℤ[T;T⁻¹]) (PairSpace V W)) where
  carrier := {T' | ∃ T : Module.End ℤ[T;T⁻¹] (V.obj.space ⊗[ℤ[T;T⁻¹]] W.obj.space),
    (∀ x, T' (pairEmbedding V W x) = pairEmbedding V W (T x)) ∧
      ∀ l, ∀ x ∈ V.obj.tensorWeightSpace W.obj l, T x ∈ V.obj.tensorWeightSpace W.obj l}
  zero_mem' := ⟨0, fun x => by simp, fun l x _ => Submodule.zero_mem _⟩
  one_mem' := ⟨1, fun x => rfl, fun l x h => h⟩
  add_mem' := fun ⟨S, hS, hS'⟩ ⟨S₂, h₂, h₂'⟩ => ⟨S + S₂, fun x => by simp [hS, h₂],
    fun l x h => Submodule.add_mem _ (hS' l x h) (h₂' l x h)⟩
  neg_mem' := fun ⟨S, hS, hS'⟩ => ⟨-S, fun x => by simp [hS],
    fun l x h => Submodule.neg_mem _ (hS' l x h)⟩
  mul_mem' := fun ⟨S, hS, hS'⟩ ⟨S₂, h₂, h₂'⟩ => ⟨S * S₂, fun x => by simp [hS, h₂],
    fun l x h => hS' l _ (h₂' l x h)⟩

/-- An integral multiple of an operator that comes from the representations does so. -/
theorem smul_mem_integralOperators (a : ℤ[T;T⁻¹])
    {T' : Module.End (FractionRing ℤ[T;T⁻¹]) (PairSpace V W)}
    (h : T' ∈ integralOperators V W) :
    algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) a • T' ∈ integralOperators V W := by
  obtain ⟨S, hS, hS'⟩ := h
  exact ⟨a • S, fun x => by rw [LinearMap.smul_apply, hS, LinearMap.smul_apply, map_smul,
    algebraMap_smul], fun l x h => Submodule.smul_mem _ a (hS' l x h)⟩

/-- The quantum group over `ℚ(q)` on the left factor. -/
def leftAction : GenericQuantumGroup D →+* Module.End (FractionRing ℤ[T;T⁻¹]) (PairSpace V W) :=
  (Module.End.rTensorAlgHom (FractionRing ℤ[T;T⁻¹]) (extension V).space
    (extension W).space).toRingHom.comp (genericAction hd V)

/-- The quantum group over `ℚ(q)` on the right factor. -/
def rightAction : GenericQuantumGroup D →+* Module.End (FractionRing ℤ[T;T⁻¹]) (PairSpace V W) :=
  (Module.End.lTensorAlgHom (FractionRing ℤ[T;T⁻¹]) (extension W).space
    (extension V).space).toRingHom.comp (genericAction hd W)

/-- The left action on elementary tensors. -/
theorem leftAction_tmul (x : GenericQuantumGroup D) (v : (extension V).space)
    (w : (extension W).space) :
    leftAction hd V W x (v ⊗ₜ w) = genericAction hd V x v ⊗ₜ w :=
  rfl

/-- The right action on elementary tensors. -/
theorem rightAction_tmul (x : GenericQuantumGroup D) (v : (extension V).space)
    (w : (extension W).space) :
    rightAction hd V W x (v ⊗ₜ w) = v ⊗ₜ genericAction hd W x w :=
  rfl

/-- The actions on the two factors commute. -/
theorem commute_leftAction_rightAction (x y : GenericQuantumGroup D) :
    Commute (leftAction hd V W x) (rightAction hd V W y) :=
  TensorProduct.ext' fun _ _ => rfl

/-- An element that comes from the left representation acts on the embedded tensors through it. -/
theorem leftAction_pairEmbedding {x : GenericQuantumGroup D} {a : Module.End ℤ[T;T⁻¹] V.obj.space}
    (ha : ∀ v, genericAction hd V x (1 ⊗ₜ v) = 1 ⊗ₜ a v)
    (z : V.obj.space ⊗[ℤ[T;T⁻¹]] W.obj.space) :
    leftAction hd V W x (pairEmbedding V W z) = pairEmbedding V W (a.rTensor W.obj.space z) :=
  LinearMap.congr_fun (f := (leftAction hd V W x).restrictScalars ℤ[T;T⁻¹] ∘ₗ pairEmbedding V W)
    (g := pairEmbedding V W ∘ₗ a.rTensor W.obj.space)
    (TensorProduct.ext' fun v w => by
      simp [pairEmbedding_tmul, leftAction_tmul, ha]) z

/-- An element that comes from the right representation acts on the embedded tensors through it. -/
theorem rightAction_pairEmbedding {x : GenericQuantumGroup D}
    {a : Module.End ℤ[T;T⁻¹] W.obj.space} (ha : ∀ w, genericAction hd W x (1 ⊗ₜ w) = 1 ⊗ₜ a w)
    (z : V.obj.space ⊗[ℤ[T;T⁻¹]] W.obj.space) :
    rightAction hd V W x (pairEmbedding V W z) = pairEmbedding V W (a.lTensor V.obj.space z) :=
  LinearMap.congr_fun (f := (rightAction hd V W x).restrictScalars ℤ[T;T⁻¹] ∘ₗ pairEmbedding V W)
    (g := pairEmbedding V W ∘ₗ a.lTensor V.obj.space)
    (TensorProduct.ext' fun v w => by
      simp [pairEmbedding_tmul, rightAction_tmul, ha]) z

/-- Elements of Lusztig's form over `ℤ[q, q⁻¹]` of opposite degrees on the two factors come from
weight-preserving operators. -/
theorem mul_mem_integralOperators {x y : GenericQuantumGroup D} (hx : x ∈ integerForm D)
    (hy : y ∈ integerForm D) {δ : X}
    (hxδ : ∀ μ, ∀ z ∈ (extension V).weightSpace μ,
      genericAction hd V x z ∈ (extension V).weightSpace (μ + δ))
    (hyδ : ∀ μ, ∀ z ∈ (extension W).weightSpace μ,
      genericAction hd W y z ∈ (extension W).weightSpace (μ - δ)) :
    leftAction hd V W x * rightAction hd V W y ∈ integralOperators V W := by
  obtain ⟨a, ha⟩ := exists_genericAction_eq hd V hx
  obtain ⟨b, hb⟩ := exists_genericAction_eq hd W hy
  refine ⟨a.rTensor W.obj.space * b.lTensor V.obj.space, fun z => ?_, fun l => ?_⟩
  · rw [Module.End.mul_apply, rightAction_pairEmbedding hd V W hb,
      leftAction_pairEmbedding hd V W ha, Module.End.mul_apply]
  · refine V.obj.tensorWeightSpace_le W.obj
      (N := (V.obj.tensorWeightSpace W.obj l).comap _) fun μ ν h v hv w hw => ?_
    have e₁ : a v ∈ V.obj.weightSpace (μ + δ) := mem_weightSpace_of_tmul
      (ha v ▸ hxδ μ _ (V.obj.tmul_mem_baseChangeWeightSpace _ 1 hv))
    have e₂ : b w ∈ W.obj.weightSpace (ν - δ) := mem_weightSpace_of_tmul
      (hb w ▸ hyδ ν _ (W.obj.tmul_mem_baseChangeWeightSpace _ 1 hw))
    rw [← h, show μ + ν = μ + δ + (ν - δ) by abel]
    exact V.obj.tmul_mem_tensorWeightSpace W.obj e₁ e₂

/-- The image of a power of `q`. -/
theorem genericRatHom_zpow (z : ℤ) :
    genericRatHom hd ((qVar ^ z : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
        (((rootVariable ^ d : ℤ[T;T⁻¹]ˣ) ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
  rw [genericRatHom, map_qVar_zpow, ← map_zpow, Units.coe_map]
  rfl

/-- The coefficient of a term times two factorials is integral. -/
theorem exists_algebraMap_eq_coefficient (i : I) (n : ℕ) : ∃ a : ℤ[T;T⁻¹],
    algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) a =
      genericRatHom hd (QuantumGroup.quasiRCoefficient (qVar ^ D.d i : (RatFunc ℚ)ˣ) n *
        qFactorial (qVar ^ D.d i : (RatFunc ℚ)ˣ) n *
        qFactorial (qVar ^ D.d i : (RatFunc ℚ)ˣ) n) := by
  set p : ℤ[T;T⁻¹]ˣ := (rootVariable ^ d) ^ D.d i
  refine ⟨(p : ℤ[T;T⁻¹]) ^ (n * (n + 1) / 2) * (1 - (((p ^ 2)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ n *
    qFactorial p n, ?_⟩
  have hb := QuantumGroup.qFactorial_qi_ne_zero (D := D) qVar_pow_ne_one i n
  have hu : ∀ z : ℤ, genericRatHom hd
      (((qVar ^ D.d i : (RatFunc ℚ)ˣ) ^ z : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) ((p ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := fun z => by
    rw [← zpow_natCast qVar (D.d i), ← zpow_mul, genericRatHom_zpow, zpow_mul, zpow_natCast]
  have h1 := hu 1
  have h2 := hu (-2)
  rw [zpow_one, zpow_one] at h1
  rw [zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat] at h2
  rw [QuantumGroup.quasiRCoefficient]
  rw [mul_assoc _ (qFactorial (qVar ^ D.d i : (RatFunc ℚ)ˣ) n)⁻¹, inv_mul_cancel₀ hb, mul_one]
  simp only [map_mul, map_pow, map_sub, map_one, genericRatHom_qFactorial, h1, h2, p]

/-- A term of a q-exponential comes from a weight-preserving operator. -/
theorem term_mem_integralOperators (hD : D.IsFiniteType) {w : List I} (hw : D.IsReducedWord w)
    (r : Fin w.length) (n : ℕ) :
    genericRatHom hd (QuantumGroup.quasiRCoefficient (qVar ^ D.d (w.get r)) n) •
        (leftAction hd V W (QuantumGroup.rootVectorE D.rootLattice qVar w r ^ n) *
          rightAction hd V W (QuantumGroup.rootVectorF D.rootLattice qVar w r ^ n)) ∈
      integralOperators V W := by
  obtain ⟨P, Q, h⟩ := QuantumGroup.exists_halfRootVectors qVar_pow_ne_one hD hw
  set b : RatFunc ℚ := qFactorial (qVar ^ D.d (w.get r) : (RatFunc ℚ)ˣ) n
  have hb : b ≠ 0 := QuantumGroup.qFactorial_qi_ne_zero qVar_pow_ne_one _ n
  set x := b⁻¹ • QuantumGroup.rootVectorE D.rootLattice qVar w r ^ n with hx
  set y := b⁻¹ • QuantumGroup.rootVectorF D.rootLattice qVar w r ^ n with hy
  have hmem := mul_mem_integralOperators hd V W (δ := R.rootHom (n • D.wordRoot w r))
    (QuantumGroup.inv_qFactorial_smul_rootVectorE_pow_mem w r n)
    (QuantumGroup.inv_qFactorial_smul_rootVectorF_pow_mem w r n)
    (fun μ z hz => by
      rw [← (h r).2.2.1, ← map_pow, ← map_smul]
      exact genericAction_posHom_mem hd V
        (Submodule.smul_mem _ _ (QuantumGroup.pow_mem_degreePart (h r).1 n)) hz)
    (fun μ z hz => by
      rw [← (h r).2.2.2, ← map_pow, ← map_smul]
      exact genericAction_negHom_mem hd W
        (Submodule.smul_mem _ _ (QuantumGroup.pow_mem_degreePart (h r).2.1 n)) hz)
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_coefficient hd (w.get r) n
  have e := smul_mem_integralOperators V W a hmem
  have hl : ∀ z : GenericQuantumGroup D, leftAction hd V W (b⁻¹ • z) =
      genericRatHom hd b⁻¹ • leftAction hd V W z := fun z => by
    rw [leftAction, RingHom.comp_apply, genericAction_smul]
    exact map_smul (Module.End.rTensorAlgHom (FractionRing ℤ[T;T⁻¹]) _ _) _ _
  have hr : ∀ z : GenericQuantumGroup D, rightAction hd V W (b⁻¹ • z) =
      genericRatHom hd b⁻¹ • rightAction hd V W z := fun z => by
    rw [rightAction, RingHom.comp_apply, genericAction_smul]
    exact map_smul (Module.End.lTensorAlgHom (FractionRing ℤ[T;T⁻¹]) _ _) _ _
  rw [hl, hr, smul_mul_smul_comm, smul_smul, ha, ← map_mul, ← map_mul] at e
  convert e using 3
  field_simp
  rfl

/-- The root vectors of a reduced word act nilpotently on an extension. -/
theorem exists_genericAction_pow_eq_zero (hD : D.IsFiniteType) {δ : I →₀ ℤ} (hδ : δ ≠ 0)
    {T : Module.End (FractionRing ℤ[T;T⁻¹]) (extension V).space}
    (hT : ∀ μ, ∀ z ∈ (extension V).weightSpace μ,
      T z ∈ (extension V).weightSpace (μ + R.rootHom δ)) :
    ∃ N, ∀ n, N ≤ n → T ^ n = 0 := by
  classical
  obtain ⟨s, hs⟩ := (extension V).exists_weights
  have hfin : (⋃ μ ∈ (s : Set X), {n : ℕ | μ + R.rootHom (n • δ) ∈ s}).Finite :=
    s.finite_toSet.biUnion fun μ _ => s.finite_toSet.preimage fun a _ b _ e => by
      have e' : a • δ = b • δ := HighestVector.rootHom_injective hD (add_left_cancel e)
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hδ
      have := congrArg (fun f => f i) e'
      simp only [Finsupp.smul_apply, nsmul_eq_mul, mul_eq_mul_right_iff] at this
      exact_mod_cast this.resolve_right hi
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hpow : ∀ n μ, ∀ z ∈ (extension V).weightSpace μ,
      (T ^ n) z ∈ (extension V).weightSpace (μ + R.rootHom (n • δ)) := fun n => by
    induction n with
    | zero => intro μ z hz; simpa using hz
    | succ n ih =>
      intro μ z hz
      rw [pow_succ', Module.End.mul_apply, succ_nsmul, map_add, ← add_assoc]
      exact hT _ _ (ih μ z hz)
  refine ⟨N + 1, fun n hn => (extension V).ext_weight fun μ z hz => ?_⟩
  by_cases hμ : μ ∈ s
  · have hout : μ + R.rootHom (n • δ) ∉ s := fun h => by
      have := hN (Set.mem_biUnion hμ h)
      omega
    have h := hpow n μ z hz
    rw [hs _ hout, Submodule.mem_bot] at h
    rw [h, LinearMap.zero_apply]
  · rw [hs μ hμ, Submodule.mem_bot] at hz
    simp [hz]

/-- The endomorphisms of a pair of extensions as an algebra over `ℚ(q)`. -/
@[reducible]
def pairAlgebra : Algebra (RatFunc ℚ) (Module.End (FractionRing ℤ[T;T⁻¹]) (PairSpace V W)) :=
  ((algebraMap (FractionRing ℤ[T;T⁻¹]) _).comp (genericRatHom hd)).toAlgebra'
    fun _ x => Algebra.commutes _ x

/-- A scalar of `ℚ(q)` acts on a pair by its image. -/
theorem pairAlgebra_smul (c : RatFunc ℚ)
    (T : Module.End (FractionRing ℤ[T;T⁻¹]) (PairSpace V W)) :
    letI := pairAlgebra hd V W
    c • T = genericRatHom hd c • T :=
  letI := pairAlgebra hd V W
  (Algebra.smul_def c T).trans (Algebra.smul_def (genericRatHom hd c) T).symm

/-- The left action as a map of algebras over `ℚ(q)`. -/
def leftAlgHom :
    letI := pairAlgebra hd V W
    GenericQuantumGroup D →ₐ[RatFunc ℚ] Module.End (FractionRing ℤ[T;T⁻¹]) (PairSpace V W) :=
  letI := pairAlgebra hd V W
  AlgHom.mk' (leftAction hd V W) fun c x => by
    rw [pairAlgebra_smul, leftAction, RingHom.comp_apply, genericAction_smul]
    exact map_smul (Module.End.rTensorAlgHom (FractionRing ℤ[T;T⁻¹]) _ _) _ _

/-- The right action as a map of algebras over `ℚ(q)`. -/
def rightAlgHom :
    letI := pairAlgebra hd V W
    GenericQuantumGroup D →ₐ[RatFunc ℚ] Module.End (FractionRing ℤ[T;T⁻¹]) (PairSpace V W) :=
  letI := pairAlgebra hd V W
  AlgHom.mk' (rightAction hd V W) fun c x => by
    rw [pairAlgebra_smul, rightAction, RingHom.comp_apply, genericAction_smul]
    exact map_smul (Module.End.lTensorAlgHom (FractionRing ℤ[T;T⁻¹]) _ _) _ _

/-- The root vectors of a reduced word act nilpotently on a pair. -/
theorem exists_isRootNilpotent (hD : D.IsFiniteType) {w : List I} (hw : D.IsReducedWord w) :
    letI := pairAlgebra hd V W
    ∃ N, 0 < N ∧ QuantumGroup.IsRootNilpotent (leftAlgHom hd V W) (rightAlgHom hd V W) N w := by
  let := pairAlgebra hd V W
  obtain ⟨P, Q, hPQ⟩ := QuantumGroup.exists_halfRootVectors qVar_pow_ne_one hD hw
  have hP := fun r => exists_genericAction_pow_eq_zero V hD (CartanDatum.wordRoot_ne_zero w r)
    (T := genericAction hd V (QuantumGroup.rootVectorE D.rootLattice qVar w r)) fun μ z hz => by
      rw [← (hPQ r).2.2.1]; exact genericAction_posHom_mem hd V (hPQ r).1 hz
  have hQ := fun r => exists_genericAction_pow_eq_zero W hD
    (neg_ne_zero.2 (CartanDatum.wordRoot_ne_zero w r))
    (T := genericAction hd W (QuantumGroup.rootVectorF D.rootLattice qVar w r)) fun μ z hz => by
      rw [← (hPQ r).2.2.2, map_neg, ← sub_eq_add_neg]
      exact genericAction_negHom_mem hd W (hPQ r).2.1 hz
  choose a ha using hP
  choose b hb using hQ
  refine ⟨Finset.univ.sup a + Finset.univ.sup b + 1, by omega, fun r => ?_⟩
  have := Finset.le_sup (f := a) (Finset.mem_univ r)
  have := Finset.le_sup (f := b) (Finset.mem_univ r)
  constructor
  · refine (map_pow (leftAlgHom hd V W) _ _).trans ?_
    change (leftAction hd V W _) ^ _ = 0
    rw [leftAction, RingHom.comp_apply, ← map_pow, ha r _ (by omega), map_zero]
  · refine (map_pow (rightAlgHom hd V W) _ _).trans ?_
    change (rightAction hd V W _) ^ _ = 0
    rw [rightAction, RingHom.comp_apply, ← map_pow, hb r _ (by omega), map_zero]

/-- The truncated q-exponential of a position of a word. -/
def quasiRFactor (w : List I) (N : ℕ) (r : Fin w.length) :
    Module.End (FractionRing ℤ[T;T⁻¹]) (PairSpace V W) :=
  letI := pairAlgebra hd V W
  ∑ n ∈ Finset.range N,
    QuantumGroup.quasiRCoefficient (qVar ^ D.d (w.get r) : (RatFunc ℚ)ˣ) n •
      (leftAlgHom hd V W (QuantumGroup.rootVectorE D.rootLattice qVar w r ^ n) *
        rightAlgHom hd V W (QuantumGroup.rootVectorF D.rootLattice qVar w r ^ n))

/-- A truncated q-exponential is `1` plus multiples of the root vectors of both factors. -/
theorem exists_quasiRFactor_eq (w : List I) {N : ℕ} (hN : 0 < N) (r : Fin w.length) :
    ∃ y, quasiRFactor hd V W w N r =
        1 + leftAction hd V W (QuantumGroup.rootVectorE D.rootLattice qVar w r) *
          (y * rightAction hd V W (QuantumGroup.rootVectorF D.rootLattice qVar w r)) ∧
      Commute (leftAction hd V W (QuantumGroup.rootVectorE D.rootLattice qVar w r)) y := by
  let := pairAlgebra hd V W
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have h0 : ∀ p : (RatFunc ℚ)ˣ, QuantumGroup.quasiRCoefficient p 0 = 1 := fun p => by
    simp [QuantumGroup.quasiRCoefficient, qFactorial_zero]
  refine ⟨∑ n ∈ Finset.range M,
    QuantumGroup.quasiRCoefficient (qVar ^ D.d (w.get r) : (RatFunc ℚ)ˣ) (n + 1) •
      (leftAlgHom hd V W (QuantumGroup.rootVectorE D.rootLattice qVar w r ^ n) *
        rightAlgHom hd V W (QuantumGroup.rootVectorF D.rootLattice qVar w r ^ n)), ?_, ?_⟩
  · rw [quasiRFactor, Finset.sum_range_succ', add_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · rw [h0, one_smul, pow_zero, pow_zero, map_one, map_one, one_mul]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, pow_succ', pow_succ, map_mul, map_mul]
      simp only [mul_assoc]
      rfl
  · exact Commute.sum_right _ _ _ fun n _ =>
      ((((Commute.refl _).pow_right n).map (leftAlgHom hd V W)).mul_right
        (commute_leftAction_rightAction hd V W _ _)).smul_right _

/-- A truncated q-exponential is invertible among the operators that come from the
representations. -/
theorem exists_unit_eq_quasiRFactor (hD : D.IsFiniteType) {w : List I} (hw : D.IsReducedWord w)
    {N : ℕ} (hN₀ : 0 < N)
    (hN : letI := pairAlgebra hd V W
      QuantumGroup.IsRootNilpotent (leftAlgHom hd V W) (rightAlgHom hd V W) N w)
    (r : Fin w.length) :
    ∃ u : (integralOperators V W)ˣ, ((u : integralOperators V W) :
      Module.End (FractionRing ℤ[T;T⁻¹]) (PairSpace V W)) = quasiRFactor hd V W w N r := by
  let := pairAlgebra hd V W
  obtain ⟨y, hy, hc⟩ := exists_quasiRFactor_eq hd V W w hN₀ r
  set x := leftAction hd V W (QuantumGroup.rootVectorE D.rootLattice qVar w r)
  set z := rightAction hd V W (QuantumGroup.rootVectorF D.rootLattice qVar w r)
  have hmem : x * (y * z) ∈ integralOperators V W := by
    rw [← add_sub_cancel_left 1 (x * (y * z)), ← hy, quasiRFactor]
    refine sub_mem (sum_mem fun n _ => ?_) (one_mem _)
    rw [pairAlgebra_smul]
    exact term_mem_integralOperators hd V W hD hw r n
  have hnil : IsNilpotent (⟨_, hmem⟩ : integralOperators V W) := ⟨N, Subtype.ext (by
    rw [SubmonoidClass.coe_pow]
    change (x * (y * z)) ^ N = 0
    rw [(hc.mul_right (commute_leftAction_rightAction hd V W _ _)).mul_pow,
      show x ^ N = 0 from (map_pow (leftAlgHom hd V W) _ N).symm.trans (hN r).1, zero_mul])⟩
  obtain ⟨u, hu⟩ := hnil.isUnit_one_add
  exact ⟨u, by rw [hu, hy]; rfl⟩

/-- The product of the q-exponentials fixes what the root vectors of one factor kill. -/
theorem quasiRMatrix_apply_eq_self (w : List I) {N : ℕ} (hN : 0 < N) {z : PairSpace V W}
    (hz : ∀ r, leftAction hd V W (QuantumGroup.rootVectorE D.rootLattice qVar w r) z = 0 ∨
      rightAction hd V W (QuantumGroup.rootVectorF D.rootLattice qVar w r) z = 0) :
    letI := pairAlgebra hd V W
    QuantumGroup.quasiRMatrix (leftAlgHom hd V W) (rightAlgHom hd V W) N w z = z := by
  let := pairAlgebra hd V W
  refine List.prod_induction
    (fun T : Module.End (FractionRing ℤ[T;T⁻¹]) (PairSpace V W) => T z = z) (fun T₁ T₂ h₁ h₂ => by
    rw [Module.End.mul_apply, h₂, h₁]) rfl fun T hT => ?_
  obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hT
  change quasiRFactor hd V W w N r z = z
  obtain ⟨y, hy, hc⟩ := exists_quasiRFactor_eq hd V W w hN r
  rw [hy, LinearMap.add_apply, Module.End.one_apply]
  rcases hz r with h | h
  · rw [(hc.mul_right (commute_leftAction_rightAction hd V W _ _)).eq, Module.End.mul_apply, h,
      map_zero, add_zero]
  · rw [Module.End.mul_apply, Module.End.mul_apply, h, map_zero, map_zero, add_zero]

/-- The action of `K` at a simple root on the embedded vectors. -/
theorem genericAction_Ki_tmul (U : RepQFd R d) (i : I) (u : U.obj.space) :
    genericAction hd U (QuantumGroup.Ki i) (1 ⊗ₜ u) = 1 ⊗ₜ U.obj.K i u ∧
      genericAction hd U (QuantumGroup.K (-D.rootLattice.root i)) (1 ⊗ₜ u) =
        1 ⊗ₜ U.obj.Kinv i u := by
  rw [QuantumGroup.Ki_eq, genericAction_K, genericAction_K]
  constructor
  · refine LinearMap.congr_fun (f := ((extension U).toWeightLattice.KOp _).restrictScalars
        ℤ[T;T⁻¹] ∘ₗ TensorProduct.mk ℤ[T;T⁻¹] _ U.obj.space 1)
      (g := TensorProduct.mk ℤ[T;T⁻¹] _ U.obj.space 1 ∘ₗ U.obj.K i)
      (U.obj.ext_weight fun μ x hx => ?_) u
    have h := (extension U).toWeightLattice.KOp_apply (Finsupp.single i (1 : ℤ))
      ((extension U).weightSpace_le_corootSpace μ (U.obj.tmul_mem_baseChangeWeightSpace _ 1 hx))
    rw [D.weightPairing_single, one_mul, corootValues_apply, zpow_mul, zpow_natCast, ← map_pow,
      ← map_zpow, Units.coe_map] at h
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, TensorProduct.mk_apply,
      U.obj.K_apply i hx, TensorProduct.tmul_smul]
    exact h.trans (algebraMap_smul (FractionRing ℤ[T;T⁻¹]) _ _)
  · refine LinearMap.congr_fun (f := ((extension U).toWeightLattice.KOp _).restrictScalars
        ℤ[T;T⁻¹] ∘ₗ TensorProduct.mk ℤ[T;T⁻¹] _ U.obj.space 1)
      (g := TensorProduct.mk ℤ[T;T⁻¹] _ U.obj.space 1 ∘ₗ U.obj.Kinv i)
      (U.obj.ext_weight fun μ x hx => ?_) u
    have h := (extension U).toWeightLattice.KOp_apply (-Finsupp.single i (1 : ℤ))
      ((extension U).weightSpace_le_corootSpace μ (U.obj.tmul_mem_baseChangeWeightSpace _ 1 hx))
    rw [map_neg, D.weightPairing_single, one_mul, corootValues_apply, zpow_neg, zpow_mul,
      zpow_natCast, ← map_pow, ← map_zpow, ← map_inv, Units.coe_map] at h
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, TensorProduct.mk_apply,
      U.obj.Kinv_apply i hx, TensorProduct.tmul_smul]
    exact h.trans (algebraMap_smul (FractionRing ℤ[T;T⁻¹]) _ _)

/-- An operator of the representations that extends to the product of the q-exponentials carries
the coproduct of `E i` to its conjugate by the bar involution. -/
theorem quasiROperator_tensorE (hD : D.IsFiniteType) {w : List I} (hw : D.IsLongestWord w) {N : ℕ}
    (hN : letI := pairAlgebra hd V W
      QuantumGroup.IsRootNilpotent (leftAlgHom hd V W) (rightAlgHom hd V W) N w)
    {S : Module.End ℤ[T;T⁻¹] (V.obj.space ⊗[ℤ[T;T⁻¹]] W.obj.space)}
    (hS : letI := pairAlgebra hd V W
      ∀ x, QuantumGroup.quasiRMatrix (leftAlgHom hd V W) (rightAlgHom hd V W) N w
        (pairEmbedding V W x) = pairEmbedding V W (S x))
    (i : I) (x : V.obj.space ⊗[ℤ[T;T⁻¹]] W.obj.space) :
    S (V.obj.tensorE W.obj i x) =
      TensorProduct.map (V.obj.E i) (W.obj.Kinv i) (S x) + (W.obj.E i).lTensor _ (S x) := by
  let := pairAlgebra hd V W
  refine pairEmbedding_injective V W ?_
  have hE : ∀ (U : RepQFd R d) i u, genericAction hd U (QuantumGroup.E i) (1 ⊗ₜ u) =
      1 ⊗ₜ U.obj.E i u := fun U i u => by rw [genericAction_E]; rfl
  have key := LinearMap.congr_fun (QuantumGroup.quasiRMatrix_mul_E qVar_pow_ne_one hD hw
    (commute_leftAction_rightAction hd V W) hN i) (pairEmbedding V W x)
  have e₁ : ∀ z, pairEmbedding V W (V.obj.tensorE W.obj i z) =
      leftAction hd V W (QuantumGroup.E i) (rightAction hd V W (QuantumGroup.Ki i)
        (pairEmbedding V W z)) +
      rightAction hd V W (QuantumGroup.E i) (pairEmbedding V W z) := fun z => by
    rw [rightAction_pairEmbedding hd V W fun u => (genericAction_Ki_tmul hd W i u).1,
      leftAction_pairEmbedding hd V W (hE V i), rightAction_pairEmbedding hd V W (hE W i),
      ← map_add]
    exact congrArg _ (LinearMap.congr_fun (f := V.obj.tensorE W.obj i)
      (g := (V.obj.E i).rTensor _ ∘ₗ (W.obj.K i).lTensor _ + (W.obj.E i).lTensor _)
      (TensorProduct.ext' fun v w => by simp [tensorE_tmul]) z)
  rw [← hS, e₁]
  refine key.trans ?_
  rw [Module.End.mul_apply, LinearMap.add_apply, Module.End.mul_apply, hS]
  change leftAction hd V W _ (rightAction hd V W _ _) + rightAction hd V W _ _ = _
  rw [rightAction_pairEmbedding hd V W fun u => (genericAction_Ki_tmul hd W i u).2,
    leftAction_pairEmbedding hd V W (hE V i), rightAction_pairEmbedding hd V W (hE W i),
    ← map_add, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]

/-- An operator of the representations that extends to the product of the q-exponentials carries
the coproduct of `F i` to its conjugate by the bar involution. -/
theorem quasiROperator_tensorF (hD : D.IsFiniteType) {w : List I} (hw : D.IsLongestWord w) {N : ℕ}
    (hN : letI := pairAlgebra hd V W
      QuantumGroup.IsRootNilpotent (leftAlgHom hd V W) (rightAlgHom hd V W) N w)
    {S : Module.End ℤ[T;T⁻¹] (V.obj.space ⊗[ℤ[T;T⁻¹]] W.obj.space)}
    (hS : letI := pairAlgebra hd V W
      ∀ x, QuantumGroup.quasiRMatrix (leftAlgHom hd V W) (rightAlgHom hd V W) N w
        (pairEmbedding V W x) = pairEmbedding V W (S x))
    (i : I) (x : V.obj.space ⊗[ℤ[T;T⁻¹]] W.obj.space) :
    S (V.obj.tensorF W.obj i x) =
      (V.obj.F i).rTensor _ (S x) + TensorProduct.map (V.obj.K i) (W.obj.F i) (S x) := by
  let := pairAlgebra hd V W
  refine pairEmbedding_injective V W ?_
  have hE : ∀ (U : RepQFd R d) i u, genericAction hd U (QuantumGroup.F i) (1 ⊗ₜ u) =
      1 ⊗ₜ U.obj.F i u := fun U i u => by rw [genericAction_F]; rfl
  have key := LinearMap.congr_fun (QuantumGroup.quasiRMatrix_mul_F qVar_pow_ne_one hD hw
    (commute_leftAction_rightAction hd V W) hN i) (pairEmbedding V W x)
  have e₁ : ∀ z, pairEmbedding V W (V.obj.tensorF W.obj i z) =
      leftAction hd V W (QuantumGroup.F i) (pairEmbedding V W z) +
      leftAction hd V W (QuantumGroup.K (-D.rootLattice.root i))
        (rightAction hd V W (QuantumGroup.F i) (pairEmbedding V W z)) := fun z => by
    rw [rightAction_pairEmbedding hd V W (hE W i),
      leftAction_pairEmbedding hd V W fun u => (genericAction_Ki_tmul hd V i u).2,
      leftAction_pairEmbedding hd V W (hE V i), ← map_add]
    exact congrArg _ (LinearMap.congr_fun (f := V.obj.tensorF W.obj i)
      (g := (V.obj.F i).rTensor _ + (V.obj.Kinv i).rTensor _ ∘ₗ (W.obj.F i).lTensor _)
      (TensorProduct.ext' fun v w => by simp [tensorF_tmul]) z)
  rw [← hS, e₁]
  refine key.trans ?_
  rw [Module.End.mul_apply, LinearMap.add_apply, Module.End.mul_apply, hS]
  change leftAction hd V W _ _ + leftAction hd V W _ (rightAction hd V W _ _) = _
  rw [rightAction_pairEmbedding hd V W (hE W i),
    leftAction_pairEmbedding hd V W fun u => (genericAction_Ki_tmul hd V i u).1,
    leftAction_pairEmbedding hd V W (hE V i), ← map_add, ← LinearMap.rTensor_comp_lTensor]
  rfl

include hd in
/-- The quasi-R-matrix on two integral representations: an automorphism of their tensor product
that keeps the weights, fixes highest weight vectors in the first and lowest in the second factor
tensored with any vector, and carries the coproduct to its bar conjugate. -/
theorem exists_quasiROperator (hD : D.IsFiniteType) :
    ∃ Θ : (V.obj.space ⊗[ℤ[T;T⁻¹]] W.obj.space) ≃ₗ[ℤ[T;T⁻¹]]
        (V.obj.space ⊗[ℤ[T;T⁻¹]] W.obj.space),
      (∀ l, ∀ x ∈ V.obj.tensorWeightSpace W.obj l, Θ x ∈ V.obj.tensorWeightSpace W.obj l) ∧
      (∀ l, ∀ x ∈ V.obj.tensorWeightSpace W.obj l, Θ.symm x ∈ V.obj.tensorWeightSpace W.obj l) ∧
      (∀ v, (∀ i, V.obj.E i v = 0) → ∀ w, Θ (v ⊗ₜ w) = v ⊗ₜ w) ∧
      (∀ w, (∀ i, W.obj.F i w = 0) → ∀ v, Θ (v ⊗ₜ w) = v ⊗ₜ w) ∧
      (∀ i x, Θ (V.obj.tensorE W.obj i x) =
        TensorProduct.map (V.obj.E i) (W.obj.Kinv i) (Θ x) + (W.obj.E i).lTensor _ (Θ x)) ∧
      ∀ i x, Θ (V.obj.tensorF W.obj i x) =
        (V.obj.F i).rTensor _ (Θ x) + TensorProduct.map (V.obj.K i) (W.obj.F i) (Θ x) := by
  let := pairAlgebra hd V W
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  obtain ⟨P, Q, hPQ⟩ := QuantumGroup.exists_halfRootVectors qVar_pow_ne_one hD hw.1
  obtain ⟨N, hN₀, hN⟩ := exists_isRootNilpotent hd V W hD hw.1
  choose u hu using exists_unit_eq_quasiRFactor hd V W hD hw.1 hN₀ hN
  set Θu := (List.ofFn u).prod
  have hΘ : ((Θu : integralOperators V W) :
      Module.End (FractionRing ℤ[T;T⁻¹]) (PairSpace V W)) =
        QuantumGroup.quasiRMatrix (leftAlgHom hd V W) (rightAlgHom hd V W) N w := by
    change (Submonoid.subtype (integralOperators V W).toSubmonoid)
      (Units.coeHom (integralOperators V W) Θu) = _
    rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    exact congrArg (fun f => (List.ofFn f).prod) (funext hu)
  obtain ⟨S, hS, hSw⟩ := (Θu : integralOperators V W).2
  obtain ⟨S', hS', hS'w⟩ := ((Θu⁻¹ : (integralOperators V W)ˣ) : integralOperators V W).2
  have hSS' : S ∘ₗ S' = LinearMap.id := LinearMap.ext fun x => pairEmbedding_injective V W (by
    rw [LinearMap.comp_apply, ← hS, ← hS']
    exact LinearMap.congr_fun (congrArg Subtype.val Θu.mul_inv) _)
  have hS'S : S' ∘ₗ S = LinearMap.id := LinearMap.ext fun x => pairEmbedding_injective V W (by
    rw [LinearMap.comp_apply, ← hS', ← hS]
    exact LinearMap.congr_fun (congrArg Subtype.val Θu.inv_mul) _)
  rw [hΘ] at hS
  refine ⟨LinearEquiv.ofLinearMap S S' hSS' hS'S, hSw, hS'w, fun v hv x => ?_, fun x hx v => ?_,
    quasiROperator_tensorE hd V W hD hw hN hS, quasiROperator_tensorF hd V W hD hw hN hS⟩
  · refine pairEmbedding_injective V W ((hS _).symm.trans
      (quasiRMatrix_apply_eq_self hd V W w hN₀ fun r => Or.inl ?_))
    change leftAction hd V W _ (pairEmbedding V W (v ⊗ₜ x)) = 0
    rw [pairEmbedding_tmul, leftAction_tmul, ← (hPQ r).2.2.1,
      genericAction_posHom_eq_zero hd V (CartanDatum.wordRoot_ne_zero w r) (hPQ r).1
        (fun i => ?_), zero_tmul]
    change (V.obj.E i).baseChange _ ((1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ v) = 0
    rw [LinearMap.baseChange_tmul, hv, tmul_zero]
  · refine pairEmbedding_injective V W ((hS _).symm.trans
      (quasiRMatrix_apply_eq_self hd V W w hN₀ fun r => Or.inr ?_))
    change rightAction hd V W _ (pairEmbedding V W (v ⊗ₜ x)) = 0
    rw [pairEmbedding_tmul, rightAction_tmul, ← (hPQ r).2.2.2,
      genericAction_negHom_eq_zero hd W (CartanDatum.wordRoot_ne_zero w r) (hPQ r).2.1
        (fun i => ?_), tmul_zero]
    change (W.obj.F i).baseChange _ ((1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ x) = 0
    rw [LinearMap.baseChange_tmul, hx, tmul_zero]

end Canon.RepQFd

end
