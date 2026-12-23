/-
Tests for the Casimir operator of a weight representation.
-/
import Canon.Algebra.Lie.Metrized.Casimir
import Canon.Lemmas.Links3.QuantumGroup.CasimirExamples
import Canon.Lemmas.Links3.QuantumGroup.CasimirOperatorLemmas
import Canon.Lemmas.Links3.QuantumGroup.ReductiveInvariantForm
import Canon.Lemmas.Links3.QuantumGroup.SlTwoForm
import Canon.Lemmas.FurtherNotions.FusionRing.NormTwo
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Published2.CasimirNumber
import Canon.Published3.QuantumGroup.CasimirOperator
import Canon.Published3.QuantumGroup.RibbonExponent
import Canon.Published3.QuantumGroup.StandardPivotal
import Canon.Published3.RootSystem.TwistExponent
import Mathlib.Tactic

/-!
# Tests for the Casimir operator

* The Casimir operator is the sum of the products of the members of a basis and of its dual basis.
  There is exactly one such operator for each nondegenerate invariant symmetric form, and none for
  other forms.
* The Casimir operator commutes with the Lie algebra and is the number `(μ, μ + 2ρ)` on the highest
  weight vectors of weight `μ`.
* For `SL₂` with the trace form it is `E F + F E + H² / 2` on every representation, and the Casimir
  tensor acts on a tensor product as `E ⊗ F + F ⊗ E + H ⊗ H / 2`.
* For `GL₂` with the trace form it is the number `2` on the column vectors, and on a tensor product
  of column vectors `4` plus twice the exchange of the factors.
* The exponents of the ribbon element and of the twists are multiples of the number `(μ, μ + 2ρ)`.
-/

namespace Published3.QuantumGroup.CasimirSanity

universe u

open _root_.QuantumGroup _root_.QuantumGroup.ReductiveDatum TensorProduct WeightRep
open _root_.QuantumGroup.ReductiveDatum.lieAlgebra (sl2Rep gl2Rep)

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {k : Type*} [Field k] [CharZero k] {S : Type u} [CommRing S]
  [Algebra k S] {κ : LinearMap.BilinForm k (G.lieAlgebra k)} {M N : WeightRep G.coroot_root S 1}

/-- The Casimir tensor of a symmetric form is the sum of the tensor products of dual bases. -/
theorem casimirTensor_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (hs : κ.IsSymm)
    (hn : κ.Nondegenerate) (b : Module.Basis ι k (G.lieAlgebra k)) {b' : ι → G.lieAlgebra k}
    (hb : ∀ i j, κ (b i) (b' j) = if i = j then 1 else 0) :
    LieAlgebra.casimirTensor κ = ∑ i, b i ⊗ₜ[k] b' i := by
  have h1 := LieAlgebra.casimirTensor_eq_sum_tmul κ (κ.toDual hn).bijective b b' fun i j => by
    rw [hs.eq, hb]
    exact if_congr eq_comm rfl rfl
  have h2 : κ.flip = κ := LinearMap.ext₂ fun x y => hs.eq y x
  rw [← h2, LieAlgebra.casimirTensor_flip_eq_comm, h1, map_sum]
  rfl

/-- **The Casimir operator** is the sum of the products of the members of a basis and of its dual
basis. -/
theorem isCasimirOperator_iff_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (hs : κ.IsSymm)
    (hn : κ.Nondegenerate) (hi : κ.lieInvariant (G.lieAlgebra k))
    (b : Module.Basis ι k (G.lieAlgebra k)) {b' : ι → G.lieAlgebra k}
    (hb : ∀ i j, κ (b i) (b' j) = if i = j then 1 else 0) {T : Module.End S M.V} :
    IsCasimirOperator κ M T ↔ T = ∑ i, M.lieAction k (b i) * M.lieAction k (b' i) := by
  have h1 : LinearMap.mul' S (Module.End S M.V) (TensorProduct.map (M.lieAction k) (M.lieAction k)
      (LieAlgebra.casimirTensor κ)) = ∑ i, M.lieAction k (b i) * M.lieAction k (b' i) := by
    rw [casimirTensor_eq_sum hs hn b hb, map_sum, map_sum]
    rfl
  exact ⟨fun h => h.eq_casimir.trans h1, fun h => ⟨hs, hn, hi, h.trans h1.symm⟩⟩

/-- For every nondegenerate invariant symmetric form there is exactly one Casimir operator. -/
theorem existsUnique_isCasimirOperator (hs : κ.IsSymm) (hn : κ.Nondegenerate)
    (hi : κ.lieInvariant (G.lieAlgebra k)) (M : WeightRep G.coroot_root S 1) :
    ∃! T, IsCasimirOperator κ M T :=
  ⟨_, ⟨hs, hn, hi, rfl⟩, fun _ h => h.eq_casimir⟩

/-- The Casimir operator commutes with the Lie algebra. -/
theorem isCasimirOperator_commute {T : Module.End S M.V} (hT : IsCasimirOperator κ M T)
    (x : G.lieAlgebra k) : Commute T (M.lieAction k x) :=
  hT.commute x

/-- The Casimir operator on a tensor product is `Ω ⊗ 1 + 1 ⊗ Ω + 2 t`, for the action of the Casimir
tensor `t`. -/
theorem isCasimirOperator_tensorObj {A : Module.End S M.V} (hA : IsCasimirOperator κ M A)
    {B : Module.End S N.V} (hB : IsCasimirOperator κ N B) :
    IsCasimirOperator κ (tensorObj M N) (A.rTensor N.V + B.lTensor M.V +
      (2 : S) • TensorProduct.homTensorHomMap (RingHom.id S) M.V N.V M.V N.V
        (TensorProduct.map (M.lieAction k) (N.lieAction k) (LieAlgebra.casimirTensor κ))) :=
  hA.tensorObj hB

/-- A symmetric form that is alternating is zero. -/
private theorem eq_zero_of_isAlt (hs : κ.IsSymm) (hκ : κ.IsAlt) : κ = 0 := by
  refine LinearMap.ext₂ fun x y => ?_
  have h1 : -κ x y = κ y x := hκ.neg_eq x y
  rw [hs.eq y x, neg_eq_iff_add_eq_zero, ← two_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

/-- An alternating form has no Casimir operator. -/
theorem not_isCasimirOperator_of_isAlt (hκ : κ.IsAlt) (h0 : κ ≠ 0) (T : Module.End S M.V) :
    ¬ IsCasimirOperator κ M T := fun hT => h0 (eq_zero_of_isAlt hT.isSymm hκ)

end General

section Highest

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {k : Type u} [Field k] [CharZero k]

/-- For every nondegenerate form on the weights that is invariant under the Weyl group there is a
form on the Lie algebra whose Casimir operators are the number `(μ, μ + 2ρ)` on the highest weight
vectors of weight `μ`. -/
theorem exists_isCasimirOperator_apply_highest {B : Λ →ₗ[ℤ] Λ →ₗ[ℤ] k} (hs : ∀ x y, B x y = B y x)
    (hn : Function.Injective (B.liftBaseChange k))
    (hi : ∀ i x y, B (x - G.coroot i x • G.root i) (y - G.coroot i y • G.root i) = B x y)
    {B' : Λ →+ Λ →+ k} (hB : ∀ x y, B' x y = B x y) :
    ∃ κ : LinearMap.BilinForm k (G.lieAlgebra k), ∀ M : WeightRep G.coroot_root k 1,
      ∃ T, IsCasimirOperator κ M T ∧ ∀ μ, ∀ v ∈ M.weight μ, (∀ i, M.E i v = 0) →
        T v = casimirValue G.cartan G.root B' μ • v := by
  obtain ⟨κ, hκ, hκi, hκn, w, hw, hwμ, hwB⟩ := ReductiveLie.exists_invariantForm hs hn hi
  refine ⟨κ, fun M => ⟨_, ⟨hκ, hκn, hκi, rfl⟩, fun μ v hv h0 => ?_⟩⟩
  exact IsCasimirOperator.apply_highest ⟨hκ, hκn, hκi, rfl⟩ hw hwμ
    (fun x y => (hB x y).trans (hwB x y).symm) hv h0

/-- On a representation of the Lie algebra that is spanned by weight vectors, the Casimir operator
is the Casimir element of the library. -/
theorem isCasimirOperator_casimirElement {κ : LinearMap.BilinForm k (G.lieAlgebra k)}
    (hs : κ.IsSymm) (hn : κ.Nondegenerate) (hi : κ.lieInvariant (G.lieAlgebra k))
    {V : Type u} [AddCommGroup V] [Module k V] [LieRingModule (G.lieAlgebra k) V]
    [LieModule k (G.lieAlgebra k) V]
    (hV : ⨆ x, lieWeightSpace (LieModule.toEnd k (G.lieAlgebra k) V) x = ⊤) :
    IsCasimirOperator κ (ofLieHom (LieModule.toEnd k (G.lieAlgebra k) V) hV)
      (LieModule.casimirElement κ hn V) := by
  refine (isCasimirOperator_iff_sum hs hn hi (Module.finBasis k (G.lieAlgebra k))
    fun i j => κ.apply_dualBasis_right hn hs _ i j).2 ?_
  simp only [lieAction_ofLieHom]
  rw [LieModule.casimirElement, LinearMap.BilinForm.casimirTensor, map_sum]
  rfl

end Highest

section SlTwo

variable {k : Type u} [Field k] [CharZero k] {κ : LinearMap.BilinForm k (sl2.lieAlgebra k)}
  (hκ : ∀ x y, κ x y = (sl2Rep k x * sl2Rep k y).trace) {M N : WeightRep sl2.coroot_root k 1}
include hκ

/-- **The Casimir operator of `SL₂`** for the trace form is `E F + F E + H² / 2`, for
`H = E F - F E`. -/
theorem isCasimirOperator_slTwo_iff {T : Module.End k M.V} : IsCasimirOperator κ M T ↔
    T = M.E 0 * M.F 0 + M.F 0 * M.E 0 + (2⁻¹ : k) • (M.E 0 * M.F 0 - M.F 0 * M.E 0) ^ 2 :=
  ⟨fun h => h.eq_casimir.trans (casimir_slTwo hκ M), fun h => ⟨isSymm_of_trace hκ,
    nondegenerate_slTwo hκ, lieInvariant_of_trace hκ, h.trans (casimir_slTwo hκ M).symm⟩⟩

/-- The Casimir operator of `SL₂` on a tensor product, for the trace form: the Casimir tensor acts
as `E ⊗ F + F ⊗ E + H ⊗ H / 2`. -/
theorem isCasimirOperator_slTwo_tensorObj {A : Module.End k M.V} (hA : IsCasimirOperator κ M A)
    {B : Module.End k N.V} (hB : IsCasimirOperator κ N B) :
    IsCasimirOperator κ (tensorObj M N) (A.rTensor N.V + B.lTensor M.V +
      (2 : k) • (TensorProduct.map (M.E 0) (N.F 0) + TensorProduct.map (M.F 0) (N.E 0) +
        (2⁻¹ : k) • TensorProduct.map (M.E 0 * M.F 0 - M.F 0 * M.E 0)
          (N.E 0 * N.F 0 - N.F 0 * N.E 0))) := by
  rw [← casimirTensor_slTwo_apply hκ M N]
  exact hA.tensorObj hB

/-- On the highest weight vectors of weight `m` the Casimir operator of `SL₂` is `m (m + 2) / 2`. -/
theorem isCasimirOperator_slTwo_apply_highest {T : Module.End k M.V} (hT : IsCasimirOperator κ M T)
    {m : ℤ} {v : M.V} (hv : v ∈ M.weight m) (h0 : M.E 0 v = 0) :
    T v = (2⁻¹ * (m * (m + 2)) : k) • v := by
  have h1 : (M.E 0 * M.F 0 - M.F 0 * M.E 0) v = (m : k) • v := by
    rw [← Ring.lie_def, M.lie_E_F, M.coweight_apply _ hv]
    rfl
  have h2 : M.E 0 (M.F 0 v) = (m : k) • v := by
    rwa [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h0, map_zero,
      sub_zero] at h1
  rw [(isCasimirOperator_slTwo_iff hκ).1 hT, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, sq, Module.End.mul_apply (_ - _), h1, map_smul, h1, Module.End.mul_apply,
    h2, Module.End.mul_apply, h0, map_zero, add_zero, smul_smul, smul_smul, ← add_smul]
  congr 1
  field_simp
  ring

end SlTwo

section GlTwo

variable {k : Type u} [Field k] [CharZero k]

/-- For the trace form of `GL₂` the Casimir operator is the number `2` on the column vectors. -/
theorem isCasimirOperator_glTwoVector_iff {κ : LinearMap.BilinForm k (gl2.lieAlgebra k)}
    (hκ : ∀ x y, κ x y = (gl2Rep k x * gl2Rep k y).trace) {T : Module.End k (glTwoVector k).V} :
    IsCasimirOperator κ (glTwoVector k) T ↔ T = (2 : k) • 1 :=
  ⟨fun h => h.eq_casimir.trans (casimir_glTwoVector hκ), fun h => ⟨isSymm_of_trace hκ,
    nondegenerate_glTwo hκ, lieInvariant_of_trace hκ, h.trans (casimir_glTwoVector hκ).symm⟩⟩

/-- For the trace form of `GL₂` the Casimir operator on a tensor product of column vectors is `4`
plus twice the exchange of the factors. -/
theorem isCasimirOperator_glTwoVector_tensorObj_iff {κ : LinearMap.BilinForm k (gl2.lieAlgebra k)}
    (hκ : ∀ x y, κ x y = (gl2Rep k x * gl2Rep k y).trace)
    {T : Module.End k ((glTwoVector k).V ⊗[k] (glTwoVector k).V)} :
    IsCasimirOperator κ (tensorObj (glTwoVector k) (glTwoVector k)) T ↔
      ∀ v w, T (v ⊗ₜ w) = (4 : k) • v ⊗ₜ w + (2 : k) • w ⊗ₜ v := by
  have h1 := (isCasimirOperator_glTwoVector_iff hκ).2 rfl
  have h2 := h1.tensorObj h1
  rw [casimirTensor_glTwoVector hκ] at h2
  have h3 (v w : (glTwoVector k).V) : ((2 : k) • v) ⊗ₜ[k] w + v ⊗ₜ[k] ((2 : k) • w) +
      (2 : k) • w ⊗ₜ[k] v = (4 : k) • v ⊗ₜ w + (2 : k) • w ⊗ₜ v := by
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← add_smul]
    norm_num
  refine ⟨fun h v w => ?_, fun h => ?_⟩
  · rw [h.eq_casimir, ← h2.eq_casimir, ← h3]
    rfl
  · exact ⟨h2.isSymm, h2.nondegenerate, h2.lieInvariant, (h2.eq_casimir.symm.trans
      (TensorProduct.ext' fun v w => (h3 v w).trans (h v w).symm)).symm⟩

/-- The Killing form of `GL₂` is degenerate, so it has no Casimir operator. -/
theorem not_isCasimirOperator_killingForm (M : WeightRep gl2.coroot_root k 1)
    (T : Module.End k M.V) : ¬ IsCasimirOperator (killingForm k (gl2.lieAlgebra k)) M T := fun hT =>
  not_nondegenerate_killingForm k hT.nondegenerate

end GlTwo

section Exponents

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- For the form on the weights with `(α_i, α_j) = d_i a_ij` the exponent of the ribbon element is
minus half of the number `(μ, μ + 2ρ)`. -/
theorem ribbonExponent_eq_casimirValue [DecidableEq I] (hC : C.IsFiniteType)
    {B : (I → ℤ) →+ (I → ℤ) →+ ℚ} (hB : ∀ x y, B x y = C.scaledWeightForm x y / C.index)
    (μ : I → ℤ) : ribbonExponent C μ = -casimirValue C C.simpleRoot B μ / 2 := by
  have h : (C.twoRho.sum fun i n => n • C.simpleRoot i) = 2 • C.rho := by
    rw [← hC.toWeight_twoRho, Finsupp.sum_fintype _ _ fun i => zero_smul ℤ (C.simpleRoot i)]
    rfl
  rw [casimirValue, h, hB, ribbonExponent, ← neg_div, div_div, mul_comm (2 : ℚ)]

/-- For the form on the root lattice with `(α_i, α_j) = d_i a_ij` the twist exponent is half of the
number `(β, β + 2ρ)`. -/
theorem two_mul_twistExponent_eq_casimirValue [DecidableEq I] (hC : C.IsFiniteType)
    {B : (I → ℤ) →+ (I → ℤ) →+ ℤ} (hB : ∀ x y, B x y = C.form x (C.toWeight y)) (β : I → ℤ) :
    2 * Published3.twistExponent C β = casimirValue C (fun i => Pi.single i 1) B β := by
  have h : (C.twoRho.sum fun i n => n • (Pi.single i 1 : I → ℤ)) = C.twoRho := by
    rw [Finsupp.sum_fintype _ _ fun i => zero_smul ℤ (Pi.single i 1 : I → ℤ)]
    exact (pi_eq_sum_univ' _).symm
  rw [casimirValue, h, hB, CartanDatum.toWeight_add, hC.toWeight_twoRho]
  refine Int.mul_ediv_cancel' ?_
  rw [CartanDatum.form_add_right, ← natCast_zsmul, CartanDatum.form_smul_right]
  exact dvd_add (FurtherNotions.FusionRing.two_dvd_rootNorm C β) (dvd_mul_right 2 _)

/-- The exponent of the twist for a connected reductive group is the number `(x, x + 2ρ)`. -/
theorem twistExponent_eq_casimirValue {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type*} [CommRing k] {q : kˣ}
    (D : RibbonDatum G k q) (x : Λ) :
    twistExponent D x = casimirValue G.cartan G.root D.form x := by
  rw [twistExponent, casimirValue,
    Finsupp.sum_fintype _ _ fun i => zero_smul ℤ (G.root i)]
  rfl

/-- For the form on the linear functions on the Cartan subalgebra with `(α_i, α_j) = d_i a_ij` the
number is the quadratic Casimir number. -/
theorem casimirNumber_eq_casimirValue [DecidableEq I] (hC : C.IsFiniteType)
    {k : Type u} [Field k] [CharZero k] {B : (I → k) →+ (I → k) →+ k}
    (hB : ∀ x y, B x y = Published2.CasimirNumber.form C x y) (μ : I → k) :
    Published2.CasimirNumber.casimirNumber C μ =
      casimirValue C (fun j i => (C.cartan i j : k)) B μ := by
  rw [Published2.CasimirNumber.casimirNumber, casimirValue, hB]
  congr 2
  rw [Finsupp.sum_fintype _ _ fun j => zero_smul ℤ fun i => (C.cartan i j : k)]
  funext i
  have h1 := congrArg (Int.cast : ℤ → k) (hC.toWeight_twoRho_apply i)
  rw [CartanDatum.toWeight, Finset.sum_apply] at h1
  simp only [Pi.smul_apply, CartanDatum.simpleRoot, smul_eq_mul, Int.cast_sum, Int.cast_mul] at h1
  have h2 : ∑ j, (C.twoRho j : k) * (C.cartan i j : k) = 2 := by exact_mod_cast h1
  simp [CartanDatum.rho, h2]

end Exponents

/-- For `sl₂` the number of the weight `m` is `m (m + 2) / 2`. -/
theorem casimirValue_slTwo (k : Type u) [CommRing k] [Invertible (2 : k)] (m : ℤ) :
    casimirValue (CartanDatum.rankOne 1 Nat.one_pos) (fun _ => (2 : ℤ)) (slTwoForm k) m =
      ⅟2 * m * (m + 2) := by
  rw [casimirValue, twoRho_slTwo, Finsupp.sum_single_index (zero_smul ℤ (2 : ℤ)), one_smul,
    slTwoForm_apply]
  push_cast
  rfl

/-- For the vector representation of `sl₂` the number is `3 / 2`. -/
theorem casimirValue_one :
    casimirValue (CartanDatum.rankOne 1 Nat.one_pos) (fun _ => (2 : ℤ)) (slTwoForm ℚ) 1 =
      3 / 2 := by
  rw [casimirValue_slTwo, invOf_eq_inv]
  norm_num


end Published3.QuantumGroup.CasimirSanity
