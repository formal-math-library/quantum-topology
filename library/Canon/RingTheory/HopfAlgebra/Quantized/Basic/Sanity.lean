import Canon.RingTheory.HopfAlgebra.Quantized.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic

open TensorProduct CompletedTensorProduct PowerSeries

universe u v

noncomputable section

namespace QuantizedBasicSanity

variable {k : Type u} [Field k]

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}
local notation "ι" => AdicCompletion.of 𝔥

section Helpers

variable {M N P Q : Type*} [AddCommGroup M] [Module (PowerSeries k) M] [AddCommGroup N]
  [Module (PowerSeries k) N] [AddCommGroup P] [Module (PowerSeries k) P] [AddCommGroup Q]
  [Module (PowerSeries k) Q]

@[simp] lemma map_of (f : M →ₗ[PowerSeries k] N) (x : M) :
    CompletedTensorProduct.map f (ι M x) = ι N (f x) := rfl

@[simp] lemma extend_of (f : M →ₗ[PowerSeries k] AdicCompletion 𝔥 N) (x : M) :
    extend f (ι M x) = f x := by
  have := AdicCompletion.isAdicComplete (M := N)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k))
  exact AdicCompletion.ofLinearEquiv_symm_of 𝔥 (f x)

@[simp] lemma tensorRight_of_tmul (x : M) (n : N) :
    tensorRight M N (ι M x ⊗ₜ n) = ι _ (x ⊗ₜ n) := rfl

@[simp] lemma tensorLeft_tmul_of (m : M) (y : N) :
    tensorLeft M N (m ⊗ₜ ι N y) = ι _ (m ⊗ₜ y) := rfl

/-- `x̂ ⊗̂ ŷ` of `x ∈ M`, `y ∈ N` is the image of `x ⊗ y`. Catches a swapped commutator in
`tensorLeft`, or an extension that does not restrict to the ordinary tensor product.
Catalogue: qt-def-completed-tensor-product. -/
@[simp] theorem tensor_of_tmul_of (x : M) (y : N) :
    tensor M N (ι M x ⊗ₜ ι N y) = ι _ (x ⊗ₜ y) := by
  simp only [tensor, LinearMap.comp_apply, tensorRight_of_tmul, extend_of, tensorLeft_tmul_of]

/-- `f ⊗̂ g` sends `ι (x ⊗ y)` to `f x ⊗̂ g y`. Catches `tensorMap` applying `f`, `g` to the
wrong factors or not extending `f ⊗ g`. Catalogue: qt-def-completed-tensor-product. -/
@[simp] theorem tensorMap_of (f : M →ₗ[PowerSeries k] AdicCompletion 𝔥 P)
    (g : N →ₗ[PowerSeries k] AdicCompletion 𝔥 Q) (x : M) (y : N) :
    tensorMap f g (ι _ (x ⊗ₜ y)) = tensor P Q (f x ⊗ₜ g y) := by
  simp only [tensorMap, extend_of, LinearMap.comp_apply, TensorProduct.map_tmul]

/-- `V ⊗̂ W` is h-adically complete and Hausdorff. Catches taking `V ⊗̂ W` to be the uncompleted
`V ⊗ W`. Catalogue: qt-def-completed-tensor-product. -/
theorem isAdicComplete_completedTensorProduct :
    IsAdicComplete 𝔥 (M ⊗̂[k] N) :=
  AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k))

end Helpers

def selfEquiv : PowerSeriesModule k k ≃ₗ[PowerSeries k] PowerSeries k where
  toFun x := HahnSeries.toPowerSeries ((HahnModule.of k).symm x)
  invFun p := HahnModule.of k (HahnSeries.toPowerSeries.symm p)
  left_inv x := by
    change HahnModule.of k (HahnSeries.toPowerSeries.symm
      (HahnSeries.toPowerSeries ((HahnModule.of k).symm x))) = x
    rw [RingEquiv.symm_apply_apply]
    rfl
  right_inv p := by simp only [Equiv.symm_apply_apply, RingEquiv.apply_symm_apply]
  map_add' x y := map_add HahnSeries.toPowerSeries ((HahnModule.of k).symm x) _
  map_smul' c x := by
    have hc : HahnSeries.toPowerSeries (HahnSeries.ofPowerSeries ℕ k c) = c := by
      ext n
      rw [HahnSeries.coeff_toPowerSeries]
      simpa only [Nat.cast_id] using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℕ) c n
    change HahnSeries.toPowerSeries
        (HahnSeries.ofPowerSeries ℕ k c * (HahnModule.of k).symm x) = _
    rw [map_mul, hc]
    rfl

lemma isTopologicalBasis_one :
    Module.IsTopologicalBasis (k := k) (fun _ : PUnit.{u + 1} => (1 : PowerSeries k)) := by
  refine ⟨k, inferInstance, inferInstance, Module.Basis.singleton PUnit k, selfEquiv,
    fun i => ?_⟩
  change HahnSeries.toPowerSeries ((HahnModule.of k).symm (HahnModule.of k
    (HahnSeries.single 0 (Module.Basis.singleton PUnit k i)))) = 1
  rw [Equiv.symm_apply_apply, Module.Basis.singleton_apply, HahnSeries.single_zero_one, map_one]

def trivialComul : PowerSeries k →ₗ[PowerSeries k] PowerSeries k ⊗̂[k] PowerSeries k :=
  ι _ ∘ₗ (TensorProduct.lid _ _).symm.toLinearMap

lemma trivialComul_apply (x : PowerSeries k) : trivialComul x = ι _ (1 ⊗ₜ x) := by
  simp only [trivialComul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.lid_symm_apply]

lemma exists_trivialHopf : ∃ 𝓗 : TopologicalHopfAlgebra k (PowerSeries k),
    𝓗.comul = trivialComul ∧ 𝓗.counit = AlgHom.id _ _ ∧ 𝓗.antipode = LinearMap.id := by
  refine ⟨{
    topologicallyFree := ⟨k, inferInstance, inferInstance, ⟨selfEquiv⟩⟩
    topologicalRank_le :=
      (csInf_le' (s := {c | ∃ (J : Type u) (e : J → PowerSeries k),
        Module.IsTopologicalBasis (k := k) e ∧ Cardinal.mk J = c})
        ⟨PUnit, _, isTopologicalBasis_one, rfl⟩).trans Cardinal.mk_le_aleph0
    isAdicComplete := inferInstance
    comul := trivialComul
    counit := AlgHom.id _ _
    antipode := LinearMap.id
    coassoc := fun x => by
      simp only [trivialComul_apply, tensorMap_of, tensor_of_tmul_of, map_of,
        LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
    comul_one := trivialComul_apply 1
    comul_mul := fun x y => by
      simp only [trivialComul_apply, tensor_of_tmul_of, map_of, LinearMap.mul'_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    counit_left := fun x => by
      simp only [trivialComul_apply, tensorMap_of, tensor_of_tmul_of, map_of,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.id_apply, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul, one_smul]
    counit_right := fun x => by
      simp only [trivialComul_apply, tensorMap_of, tensor_of_tmul_of, map_of,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.id_apply, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul, smul_eq_mul, mul_one]
    antipode_left := fun x => by
      simp only [trivialComul_apply, tensorMap_of, tensor_of_tmul_of, map_of,
        LinearMap.comp_apply, LinearMap.id_apply, LinearMap.mul'_apply, AlgHom.id_apply,
        Algebra.algebraMap_self, RingHom.id_apply, one_mul]
    antipode_right := fun x => by
      simp only [trivialComul_apply, tensorMap_of, tensor_of_tmul_of, map_of,
        LinearMap.comp_apply, LinearMap.id_apply, LinearMap.mul'_apply, AlgHom.id_apply,
        Algebra.algebraMap_self, RingHom.id_apply, one_mul]
    antipode_bijective := Function.bijective_id }, rfl, rfl, rfl⟩

def trivialHopf : TopologicalHopfAlgebra k (PowerSeries k) :=
  (exists_trivialHopf (k := k)).choose

lemma trivialHopf_comul (x : PowerSeries k) :
    (trivialHopf (k := k)).comul x = ι _ (1 ⊗ₜ x) := by
  rw [trivialHopf, (exists_trivialHopf (k := k)).choose_spec.1, trivialComul_apply]

lemma trivialHopf_counit : (trivialHopf (k := k)).counit = AlgHom.id _ _ :=
  (exists_trivialHopf (k := k)).choose_spec.2.1

lemma not_X_dvd_one : ¬ (X : PowerSeries k) ∣ 1 := by
  rw [X_dvd_iff]; simp

/-- Every linear map between coordinate modules with finite index set is continuous. -/
lemma isCoordContinuous_of_fintype {I K : Type*} [Fintype I] [DecidableEq I]
    (f : (I → PowerSeries k) →ₗ[PowerSeries k] (K → PowerSeries k)) : IsCoordContinuous f := by
  intro c n
  refine ⟨Finset.univ, fun x hx => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ f x, Finset.sum_apply]
  exact Finset.dvd_sum fun i _ => by
    rw [Pi.smul_apply, smul_eq_mul]; exact Dvd.dvd.mul_right (hx i (Finset.mem_univ i)) _

section QFSH

variable {B : Type*} [Ring B] [Algebra (PowerSeries k) B] {J : Type*}

/-- In a QFSH algebra every idempotent is `0` or `1` mod `h` (`B/hB ≅ k[[u]]` is local). Catches
condition (2) dropped or its kernel `hB` weakened.
Catalogue: qt-def-quantized-formal-series-hopf-algebra. -/
theorem qfsh_idempotent (𝓑 : QFSHAlgebra k B J) {e : B} (he : IsIdempotentElem e) :
    (∃ b, e = (X : PowerSeries k) • b) ∨ ∃ b, 1 - e = (X : PowerSeries k) • b := by
  obtain ⟨σ, π, -, hker, -, -, -⟩ := 𝓑.classicalLimit
  have h1 : π e * (1 - π e) = 0 := by rw [mul_sub, mul_one, ← map_mul, he.eq, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (π e) with hu | hu
  · right; rw [← hker, map_sub, map_one]; exact (IsUnit.mul_right_eq_zero hu).mp h1
  · left; rw [← hker]; exact (IsUnit.mul_left_eq_zero hu).mp h1

lemma fin_two_single_idem :
    IsIdempotentElem (Pi.single 0 1 : Fin 2 → PowerSeries k) := by
  unfold IsIdempotentElem; ext i : 1; by_cases h : i = 0 <;> simp [h]

lemma fin_two_not_dvd (s : Fin 2 → PowerSeries k) (i : Fin 2) (hs : s i = 1)
    (b : Fin 2 → PowerSeries k) (hb : s = (X : PowerSeries k) • b) : False :=
  not_X_dvd_one ⟨b i, by rw [← hs, hb, Pi.smul_apply, smul_eq_mul]⟩

/-- The functions `k⟦h⟧ × k⟦h⟧` on the group of order two satisfy condition (1) but are not a
QFSH algebra (`B/hB = k × k` is not local). Catches condition (2) dropped.
Catalogue: qt-def-quantized-formal-series-hopf-algebra. -/
theorem isEmpty_qfsh_fin_two (J : Type*) : IsEmpty (QFSHAlgebra k (Fin 2 → PowerSeries k) J) := by
  refine ⟨fun 𝓑 => ?_⟩
  rcases qfsh_idempotent 𝓑 fin_two_single_idem with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact fin_two_not_dvd (Pi.single 0 1) 0 (by simp) b hb
  · exact fin_two_not_dvd (1 - Pi.single 0 1) 1 (by simp) b hb

/-- `k⟦h⟧ ≅ k⟦h⟧^{pt}`. -/
def unitCoord : PowerSeries k ≃ₗ[PowerSeries k] (PUnit.{u + 1} → PowerSeries k) where
  toFun x := fun _ => x
  invFun f := f PUnit.unit
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `t ↦ t(pt, pt)` as a constant family. -/
def evalPt {K : Type*} : (PUnit.{u + 1} × PUnit.{u + 1} → PowerSeries k) →ₗ[PowerSeries k]
    (K → PowerSeries k) := LinearMap.pi fun _ => LinearMap.proj (PUnit.unit, PUnit.unit)

/-- The function algebra `k⟦h⟧` of the trivial h-formal group, as a QFSH algebra (`J = pt`,
`B/hB = k = k[[u_∅]]`): the degenerate (one-point) object.
Catalogue: qt-def-quantized-formal-series-hopf-algebra. -/
def trivialQFSH : QFSHAlgebra k (PowerSeries k) PUnit.{u + 1} := by
  refine {
    coord := unitCoord
    comul := LinearMap.pi fun _ => LinearMap.id
    counit := AlgHom.id _ _
    antipode := LinearMap.id
    continuous_mul := ⟨evalPt, isCoordContinuous_of_fintype _, fun _ _ => rfl⟩
    continuous_comul := isCoordContinuous_of_fintype _
    continuous_counit := isCoordContinuous_of_fintype _
    continuous_antipode := isCoordContinuous_of_fintype _
    coassoc := ⟨evalPt, evalPt, isCoordContinuous_of_fintype _, isCoordContinuous_of_fintype _,
      fun _ _ => rfl, fun _ _ => rfl, rfl⟩
    comul_mul := ⟨LinearMap.mk₂ (PowerSeries k)
        (fun t t' => fun _ => t (PUnit.unit, PUnit.unit) * t' (PUnit.unit, PUnit.unit))
        (fun _ _ _ => by funext; simp [add_mul]) (fun _ _ _ => by funext; simp [mul_assoc])
        (fun _ _ _ => by funext; simp [mul_add]) (fun _ _ _ => by funext; simp [mul_left_comm]),
      fun _ => isCoordContinuous_of_fintype _, fun _ => isCoordContinuous_of_fintype _,
      fun a b c d => funext fun _ => show a * b * (c * d) = a * c * (b * d) by ring,
      fun _ _ => rfl⟩
    comul_one := funext fun _ => (mul_one 1).symm
    counit_comul := ⟨evalPt, evalPt, isCoordContinuous_of_fintype _, isCoordContinuous_of_fintype _,
      fun _ _ => rfl, fun _ _ => funext fun _ => mul_comm _ _, fun _ => ⟨rfl, rfl⟩⟩
    antipode_comul := ⟨evalPt, evalPt, isCoordContinuous_of_fintype _,
      isCoordContinuous_of_fintype _, fun _ _ => rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
    classicalLimit := ⟨Empty, (MvPowerSeries.C).comp constantCoeff,
      fun f => ⟨C (MvPowerSeries.constantCoeff f), by
        ext d
        obtain rfl : d = 0 := Subsingleton.elim _ _
        simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]⟩,
      fun b => ⟨fun h => X_dvd_iff.mpr (by simpa using congrArg (MvPowerSeries.coeff 0) h),
        by rintro ⟨b', rfl⟩; simp⟩,
      fun c b => by simp,
      fun d => ⟨Finset.univ, fun b hb => by
        have := X_dvd_iff.mp (show X ∣ b from hb PUnit.unit (Finset.mem_univ _))
        simp [this]⟩,
      fun _ => ⟨{0}, fun b hb => show X ∣ b from
        X_dvd_iff.mpr (by simpa using hb 0 (Finset.mem_singleton_self _))⟩⟩ }

/-- The function algebra `k⟦h⟧` of the trivial h-formal group is a QFSH algebra (`J = pt`,
`B/hB = k = k[[u_∅]]`). Catches unsatisfiable laws (misbracketed coassociativity, swapped counit
legs, a topology condition the one-point basis fails).
Catalogue: qt-def-quantized-formal-series-hopf-algebra. -/
theorem nonempty_qfsh_powerSeries :
    Nonempty (QFSHAlgebra k (PowerSeries k) PUnit.{u + 1}) :=
  ⟨trivialQFSH⟩

/-- The trivial h-formal group `Spec k⟦h⟧` exists. Catches a carrier requiring more than a QFSH
algebra of functions (a nonempty index of generators, commutativity failing for `k⟦h⟧`).
Catalogue: qt-def-h-formal-group. -/
theorem nonempty_hFormalGroup : Nonempty (HFormalGroup.{u, u} k) :=
  ⟨{ Functions := PowerSeries k, Index := PUnit.{u + 1}, qfsh := nonempty_qfsh_powerSeries.some }⟩

/-- The trivial h-formal group `Spec k⟦h⟧` (the one-point group), with its QFSH structure
`trivialQFSH`: the degenerate object.
Catalogue: qt-def-h-formal-group. -/
abbrev trivialHFormalGroup : HFormalGroup.{u, u} k where
  Functions := PowerSeries k
  Index := PUnit.{u + 1}
  qfsh := trivialQFSH

/-- No h-formal group is the finite group of order two: its functions are never
`k⟦h⟧ × k⟦h⟧`. Catches an h-formal group carried by an arbitrary Hopf algebra over `k⟦h⟧`.
Catalogue: qt-def-h-formal-group. -/
theorem isEmpty_hFormalGroup_fin_two (G : HFormalGroup.{u, u} k) :
    IsEmpty (G.Functions ≃ₐ[PowerSeries k] (Fin 2 → PowerSeries k)) := by
  refine ⟨fun e => ?_⟩
  rcases qfsh_idempotent G.qfsh (fin_two_single_idem.map e.symm) with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact fin_two_not_dvd (Pi.single 0 1) 0 (by simp) (e b)
      (by rw [← map_smul, ← hb]; try simp)
  · exact fin_two_not_dvd (1 - Pi.single 0 1) 1 (by simp) (e b)
      (by rw [← map_smul, ← hb]; try simp)

/-- Every QFSH algebra `B`, commutative or not, is the algebra of functions of an h-formal group
(`Spec B`, the statement for every `B`). Catches an h-formal group whose functions are asked
to be commutative (a classical formal group).
Catalogue: qt-def-h-formal-group. -/
theorem exists_hFormalGroup_of_qfsh (B J : Type v) [Ring B] [Algebra (PowerSeries k) B]
    (𝓑 : QFSHAlgebra k B J) :
    ∃ G : HFormalGroup.{u, v} k, Nonempty (G.Functions ≃ₐ[PowerSeries k] B) :=
  ⟨{ Functions := B, Index := J, qfsh := 𝓑 }, ⟨AlgEquiv.refl⟩⟩

/-- `h ∈ m`: the maximal ideal contains `h`. Catches `m = ker ε` (the augmentation ideal).
Catalogue: qt-con-mutually-inverse-que-qfsh-constructions. -/
theorem X_smul_one_mem_maximalIdeal (𝓑 : QFSHAlgebra k B J) :
    (X : PowerSeries k) • (1 : B) ∈ 𝓑.maximalIdeal := by
  change 𝓑.counit ((X : PowerSeries k) • 1) ∈ 𝔥
  rw [map_smul, map_one, smul_eq_mul, mul_one]
  exact Ideal.mem_span_singleton_self _

/-- `h⁻¹ m ⊂ Σₙ h⁻ⁿ mⁿ`. Catches the rescaling `hⁿ mⁿ` (sign of the exponent).
Catalogue: qt-con-mutually-inverse-que-qfsh-constructions. -/
theorem single_neg_one_tmul_mem_rescaledSpan (𝓑 : QFSHAlgebra k B J) {b : B}
    (hb : b ∈ 𝓑.maximalIdeal) :
    HahnSeries.single (-1 : ℤ) (1 : k) ⊗ₜ[PowerSeries k] b ∈ 𝓑.rescaledSpan := by
  have h := Submodule.mem_map_of_mem (p := 𝓑.maximalIdeal ^ (1 : ℕ))
    (f := TensorProduct.mk (PowerSeries k) (LaurentSeries k) B
      (HahnSeries.single (-((1 : ℕ) : ℤ)) 1))
    (by rwa [pow_one])
  exact Submodule.mem_iSup_of_mem (1 : ℕ) h

/-- `1 ⊗ 1 ∈ Σₙ h⁻ⁿ mⁿ` (the term `n = 0`, `m⁰ = k⟦h⟧ 1`). Catches the sum started at `n = 1`
or `mⁿ` replaced by `mⁿ⁺¹`.
Catalogue: qt-con-mutually-inverse-que-qfsh-constructions. -/
theorem single_zero_tmul_one_mem_rescaledSpan (𝓑 : QFSHAlgebra k B J) :
    HahnSeries.single (0 : ℤ) (1 : k) ⊗ₜ[PowerSeries k] (1 : B) ∈ 𝓑.rescaledSpan := by
  have h := Submodule.mem_map_of_mem (p := 𝓑.maximalIdeal ^ (0 : ℕ))
    (f := TensorProduct.mk (PowerSeries k) (LaurentSeries k) B
      (HahnSeries.single (-((0 : ℕ) : ℤ)) 1))
    (r := 1) (by rw [pow_zero]; exact Submodule.one_le.mp le_rfl)
  exact Submodule.mem_iSup_of_mem (0 : ℕ) h

end QFSH

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The zero Lie algebra. -/
local instance : LieRing PUnit.{u + 1} where
  add_lie _ _ _ := rfl
  lie_add _ _ _ := rfl
  lie_self _ := rfl
  leibniz_lie _ _ _ := rfl

/-- The zero Lie algebra over `k`. -/
local instance : LieAlgebra k PUnit.{u + 1} where
  lie_smul _ _ _ := rfl

lemma algebraMap_counit_punit (x : UniversalEnvelopingAlgebra k PUnit.{u + 1}) :
    algebraMap k _ (Coalgebra.counit (R := k) x) = x := by
  have : (Algebra.ofId k _).comp (UniversalEnvelopingAlgebra.counitAlgHom k PUnit.{u + 1}) =
      AlgHom.id k _ := UniversalEnvelopingAlgebra.hom_ext k <| LieHom.ext fun y => by
    rw [Subsingleton.elim y 0, map_zero, map_zero]
  exact DFunLike.congr_fun this x

/-- The trivial deformation `k⟦h⟧ = U(0)⟦h⟧` is a QUE algebra quantizing the zero Lie algebra
(the trivial deformation `U(g)⟦h⟧` is a QUE algebra, at `g = 0`). Catches a kernel other
than `hA` and a classical limit taken without reducing mod `h`.
Catalogue: qt-def-quantized-universal-enveloping-algebra. -/
theorem trivialHopf_isQuantizationOf_punit :
    (trivialHopf (k := k)).IsQuantizationOf PUnit.{u + 1} := by
  refine ⟨(algebraMap k _).comp constantCoeff, fun x => ⟨C (Coalgebra.counit (R := k) x), by
      simp [algebraMap_counit_punit]⟩, fun a => ⟨fun h => ?_, ?_⟩, fun c a => ?_, fun a => ?_,
    fun a => ⟨[(1, a)], ?_, ?_⟩⟩
  · have := congrArg (Coalgebra.counit (R := k)) h
    simp only [RingHom.comp_apply, Bialgebra.counit_algebraMap, map_zero] at this
    exact X_dvd_iff.mpr this
  · rintro ⟨b, rfl⟩; simp
  · simp [Algebra.smul_def]
  · simp [trivialHopf_counit]
  · rw [trivialHopf_comul, AdicCompletion.eval_of]; simp
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_one,
      RingHom.comp_apply]
    rw [Bialgebra.comul_algebraMap, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- `trivialHopf` is not a quantization of the abelian Lie algebra `k`: `k⟦h⟧/h = k ≠ U(k) = k[x]`.
Catches the classical limit asked only to map into `U(g)` (surjectivity dropped).
Catalogue: qt-def-quantized-universal-enveloping-algebra. -/
theorem not_trivialHopf_isQuantizationOf_self :
    ¬ (trivialHopf (k := k)).IsQuantizationOf k := by
  rintro ⟨π, hsurj, hker, hsmul, -, -⟩
  obtain ⟨a, ha⟩ := hsurj (UniversalEnvelopingAlgebra.ι k (1 : k))
  have h0 : π (a - C (constantCoeff a)) = 0 :=
    (hker _).mpr (X_dvd_iff.mpr (by simp))
  have h1 : π (C (constantCoeff a)) = algebraMap k _ (constantCoeff a) := by
    rw [← mul_one (C (constantCoeff a)), ← smul_eq_mul, hsmul, map_one, constantCoeff_C,
      Algebra.algebraMap_eq_smul_one]
  rw [map_sub, sub_eq_zero, h1, ha] at h0
  have e1 := congrArg (UniversalEnvelopingAlgebra.lift k (LieHom.id : k →ₗ⁅k⁆ k)) h0
  have e0 := congrArg (UniversalEnvelopingAlgebra.lift k (0 : k →ₗ⁅k⁆ k)) h0
  simp only [UniversalEnvelopingAlgebra.lift_ι_apply, AlgHom.commutes, LieHom.id_apply,
    LieHom.zero_apply, Algebra.algebraMap_self, RingHom.id_apply] at e1 e0
  exact one_ne_zero (e1.trans e0.symm)

section Undeformed

variable {U : Type u} [Ring U] [HopfAlgebra k U]

/-- `k⟦h⟧` acts on `U⟦h⟧` coefficientwise through `k → U` (`U` need not commute). -/
@[reducible] def seriesAlgebra : Algebra (PowerSeries k) (PowerSeries U) :=
  RingHom.toAlgebra' (PowerSeries.map (algebraMap k U)) fun c a => by
    ext n
    rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Prod.fst_swap, Prod.snd_swap, coeff_map]
    exact Algebra.commutes _ _

attribute [local instance] seriesAlgebra

lemma series_smul (c : PowerSeries k) (a : PowerSeries U) :
    c • a = PowerSeries.map (algebraMap k U) c * a := rfl

lemma X_smul_series (a : PowerSeries U) : (X : PowerSeries k) • a = X * a := by
  rw [series_smul, map_X]

lemma C_smul_C (r : k) (x : U) :
    (C r : PowerSeries k) • (C x : PowerSeries U) = C (r • x) := by
  rw [series_smul, map_C, ← map_mul, Algebra.smul_def]

lemma mem_pow_smul_top {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M] (n : ℕ)
    (x : M) : x ∈ (𝔥 ^ n • ⊤ : Submodule (PowerSeries k) M) ↔
      ∃ y, x = (X ^ n : PowerSeries k) • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp [eq_comm]

lemma X_smul_mem_pow_succ {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M] {n : ℕ}
    {x : M} (hx : x ∈ (𝔥 ^ n • ⊤ : Submodule (PowerSeries k) M)) :
    (X : PowerSeries k) • x ∈ (𝔥 ^ (n + 1) • ⊤ : Submodule (PowerSeries k) M) := by
  obtain ⟨y, rfl⟩ := (mem_pow_smul_top n x).mp hx
  exact (mem_pow_smul_top _ _).mpr ⟨y, by rw [smul_smul, pow_succ']⟩

lemma series_mem_pow_smul_top (n : ℕ) (a : PowerSeries U) :
    a ∈ (𝔥 ^ n • ⊤ : Submodule (PowerSeries k) (PowerSeries U)) ↔
      ∀ m < n, coeff m a = 0 := by
  rw [mem_pow_smul_top, ← X_pow_dvd_iff]
  constructor
  · rintro ⟨y, rfl⟩
    rw [series_smul, map_pow, map_X]
    exact dvd_mul_right _ _
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [series_smul, map_pow, map_X]⟩

lemma isAdicComplete_series : IsAdicComplete 𝔥 (PowerSeries U) where
  haus' x hx := by
    ext m
    simpa using (series_mem_pow_smul_top (m + 1) x).mp (SModEq.zero.mp (hx (m + 1))) m
      (Nat.lt_succ_self m)
  prec' f hf := by
    refine ⟨PowerSeries.mk fun m => coeff m (f (m + 1)), fun n => ?_⟩
    rw [SModEq.sub_mem, series_mem_pow_smul_top]
    intro m hm
    have h := (series_mem_pow_smul_top (m + 1) _).mp
      (SModEq.sub_mem.mp (hf (Nat.succ_le_of_lt hm))) m (Nat.lt_succ_self m)
    rw [map_sub, sub_eq_zero] at h
    rw [map_sub, coeff_mk, ← h, sub_self]

/-- `U[[h]] ≅ U⟦h⟧`. -/
def seriesEquiv : PowerSeriesModule k U ≃ₗ[PowerSeries k] PowerSeries U where
  toFun x := PowerSeries.mk fun n => ((HahnModule.of k).symm x).coeff n
  invFun a := HahnModule.of k (HahnSeries.toPowerSeries.symm a)
  left_inv x := by
    have : (PowerSeries.mk fun n => ((HahnModule.of k).symm x).coeff n) =
        HahnSeries.toPowerSeries ((HahnModule.of k).symm x) := by
      ext n
      rw [coeff_mk, HahnSeries.coeff_toPowerSeries]
    simp only [this, RingEquiv.symm_apply_apply]
    exact (HahnModule.of k).apply_symm_apply x
  right_inv a := by
    ext n
    simp
  map_add' x y := by
    ext n
    simp only [map_add, coeff_mk]
    rfl
  map_smul' c x := by
    ext n
    simp only [coeff_mk, RingHom.id_apply, series_smul, coeff_mul, coeff_map,
      ← Algebra.smul_def]
    change ((HahnModule.of k).symm
        (HahnSeries.ofPowerSeries ℕ k c • (id x : HahnModule ℕ k U))).coeff n = _
    rw [HahnModule.coeff_smul]
    refine (Finset.sum_subset (fun p hp => ?_) (fun p hp hp' => ?_)).trans
      (Finset.sum_congr rfl fun p _ => ?_)
    · obtain ⟨-, -, h⟩ := (Finset.mem_vaddAntidiagonal _ _).mp hp
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr h
    · by_cases h1 : (HahnSeries.ofPowerSeries ℕ k c).coeff p.1 = 0
      · rw [h1, zero_smul]
      · have h2 : ((HahnModule.of k).symm x).coeff p.2 = 0 := by
          by_contra h2
          exact hp' ((Finset.mem_vaddAntidiagonal _ _).mpr ⟨(HahnSeries.mem_support _ _).mpr h1,
            (HahnSeries.mem_support _ _).mpr h2, Finset.HasAntidiagonal.mem_antidiagonal.mp hp⟩)
        change _ • ((HahnModule.of k).symm x).coeff p.2 = 0
        rw [h2, smul_zero]
    · congr 1
      simpa only [Nat.cast_id] using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℕ) c p.1

lemma isTopologicalBasis_series {J : Type u} (b : Module.Basis J k U) :
    Module.IsTopologicalBasis (k := k) (fun i => (C (b i) : PowerSeries U)) :=
  ⟨U, inferInstance, inferInstance, b, seriesEquiv, fun i => by
    ext n
    show coeff n (PowerSeries.mk fun m =>
      ((HahnModule.of k).symm (HahnModule.of k (HahnSeries.single 0 (b i)))).coeff m) = _
    rw [coeff_mk, Equiv.symm_apply_apply, HahnSeries.coeff_single, coeff_C]
    split_ifs <;> rfl⟩

/-- `u ⊗ v ↦ C u ⊗ C v`, `U ⊗[k] U → U⟦h⟧ ⊗[k⟦h⟧] U⟦h⟧`. -/
def constTensor : U ⊗[k] U →+ PowerSeries U ⊗[PowerSeries k] PowerSeries U :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun x : U => AddMonoidHom.mk' (fun y : U =>
        (C x : PowerSeries U) ⊗ₜ[PowerSeries k] (C y : PowerSeries U))
      fun _ _ => by rw [map_add, tmul_add])
      fun _ _ => AddMonoidHom.ext fun _ => by simp [add_tmul])
    fun r x y => by
      simp only [AddMonoidHom.mk'_apply]
      rw [← C_smul_C, ← C_smul_C, smul_tmul]

@[simp] lemma constTensor_tmul (x y : U) :
    constTensor (x ⊗ₜ[k] y) = (C x : PowerSeries U) ⊗ₜ[PowerSeries k] (C y : PowerSeries U) := by
  rw [constTensor, TensorProduct.liftAddHom_tmul]
  rfl

lemma constTensor_smul (r : k) (w : U ⊗[k] U) :
    constTensor (r • w) = (C r : PowerSeries k) • constTensor w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [smul_tmul', constTensor_tmul, constTensor_tmul, ← C_smul_C, smul_tmul']
  | add v w hv hw => rw [smul_add, map_add, map_add, hv, hw, smul_add]

lemma constTensor_mul (v w : U ⊗[k] U) : constTensor (v * w) = constTensor v * constTensor w := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add v v' hv hv' => rw [add_mul, map_add, map_add, hv, hv', add_mul]
  | tmul x y =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => rw [mul_add, map_add, map_add, hw, hw', mul_add]
    | tmul x' y' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, constTensor_tmul, map_mul]

/-- `u ⊗ (v ⊗ w) ↦ C u ⊗ (C v ⊗ C w)`. -/
def constTensor3 :
    U ⊗[k] (U ⊗[k] U) →+ PowerSeries U ⊗[PowerSeries k] (PowerSeries U ⊗[PowerSeries k]
      PowerSeries U) :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun x : U => ((TensorProduct.mk (PowerSeries k) (PowerSeries U)
        (PowerSeries U ⊗[PowerSeries k] PowerSeries U) (C x)).toAddMonoidHom.comp constTensor :
          U ⊗[k] U →+ _))
      fun _ _ => AddMonoidHom.ext fun _ => by simp)
    fun r x w => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply,
        LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply]
      rw [constTensor_smul, ← C_smul_C, smul_tmul]

lemma constTensor3_tmul (x : U) (w : U ⊗[k] U) :
    constTensor3 (x ⊗ₜ[k] w) = (C x : PowerSeries U) ⊗ₜ[PowerSeries k] constTensor w := by
  rw [constTensor3, TensorProduct.liftAddHom_tmul]
  rfl

lemma assoc_constTensor (w : U ⊗[k] U) (y : U) :
    TensorProduct.assoc _ _ _ _ (constTensor w ⊗ₜ (C y : PowerSeries U)) =
      constTensor3 (TensorProduct.assoc k U U U (w ⊗ₜ y)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => rw [map_add, add_tmul, map_add, hv, hw, add_tmul, map_add, map_add]
  | tmul x x' => simp [constTensor3_tmul]

variable (k U) in
/-- The `n`-th partial sum `Σ_{j < n} hʲ Δ(aⱼ)` of `Δ(a)`. -/
def partialComul (n : ℕ) (a : PowerSeries U) : PowerSeries U ⊗[PowerSeries k] PowerSeries U :=
  ∑ j ∈ Finset.range n, (X : PowerSeries k) ^ j •
    constTensor (Coalgebra.comul (R := k) (coeff j a))

lemma partialComul_add (n : ℕ) (a b : PowerSeries U) :
    partialComul k U n (a + b) = partialComul k U n a + partialComul k U n b := by
  simp only [partialComul, map_add, smul_add, Finset.sum_add_distrib]

lemma partialComul_C_smul (n : ℕ) (r : k) (a : PowerSeries U) :
    partialComul k U n ((C r : PowerSeries k) • a) =
      (C r : PowerSeries k) • partialComul k U n a := by
  simp only [partialComul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [series_smul, map_C, coeff_C_mul, ← Algebra.smul_def, map_smul, constTensor_smul,
    smul_comm]

lemma partialComul_X_smul (n : ℕ) (a : PowerSeries U) :
    partialComul k U (n + 1) ((X : PowerSeries k) • a) =
      (X : PowerSeries k) • partialComul k U n a := by
  simp only [partialComul, Finset.sum_range_succ', X_smul_series, coeff_succ_X_mul,
    coeff_zero_X_mul, map_zero, smul_zero, add_zero, Finset.smul_sum, smul_smul, pow_succ']

lemma partialComul_sub_mem {m n : ℕ} (h : m ≤ n) (a : PowerSeries U) :
    partialComul k U n a - partialComul k U m a ∈
      (𝔥 ^ m • ⊤ : Submodule (PowerSeries k) (PowerSeries U ⊗[PowerSeries k] PowerSeries U)) := by
  rw [partialComul, partialComul, ← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j hj => (mem_pow_smul_top _ _).mpr
    ⟨(X : PowerSeries k) ^ (j - m) • constTensor (Coalgebra.comul (R := k) (coeff j a)), ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.mp hj).1]

lemma partialComul_smul_sub_mem (n : ℕ) (c : PowerSeries k) (a : PowerSeries U) :
    partialComul k U n (c • a) - c • partialComul k U n a ∈
      (𝔥 ^ n • ⊤ : Submodule (PowerSeries k) (PowerSeries U ⊗[PowerSeries k] PowerSeries U)) := by
  induction n generalizing c a with
  | zero => exact (mem_pow_smul_top _ _).mpr ⟨_, (one_smul _ _).symm⟩
  | succ n ih =>
    have hc := eq_X_mul_shift_add_const c
    set c' := PowerSeries.mk fun p => coeff (p + 1) c
    have e : c • a = (C (constantCoeff c) : PowerSeries k) • a + (X : PowerSeries k) • (c' • a) :=
      by rw [smul_smul, ← add_smul, add_comm (C (constantCoeff c) : PowerSeries k), ← hc]
    have e' : c • partialComul k U (n + 1) a =
        (C (constantCoeff c) : PowerSeries k) • partialComul k U (n + 1) a +
          (X : PowerSeries k) • (c' • partialComul k U (n + 1) a) := by
      rw [smul_smul, ← add_smul, add_comm (C (constantCoeff c) : PowerSeries k), ← hc]
    rw [e, e', partialComul_add, partialComul_C_smul, partialComul_X_smul,
      add_sub_add_left_eq_sub]
    have h2 := Submodule.smul_mem _ c' (partialComul_sub_mem (Nat.le_succ n) a)
    rw [smul_sub] at h2
    have := Submodule.sub_mem _ (ih c' a) h2
    rw [sub_sub_sub_cancel_right] at this
    simpa only [smul_sub] using X_smul_mem_pow_succ this

variable (k U) in
/-- `a ↦ Σ_{j < n} hʲ Δ(aⱼ)` mod `hⁿ`, a `k⟦h⟧`-linear map. -/
def partialComulMod (n : ℕ) : PowerSeries U →ₗ[PowerSeries k]
    (PowerSeries U ⊗[PowerSeries k] PowerSeries U) ⧸
      (𝔥 ^ n • ⊤ : Submodule (PowerSeries k) (PowerSeries U ⊗[PowerSeries k] PowerSeries U)) where
  toFun a := Submodule.Quotient.mk (partialComul k U n a)
  map_add' a b := by rw [partialComul_add, Submodule.Quotient.mk_add]
  map_smul' c a := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    exact partialComul_smul_sub_mem n c a

variable (k U) in
/-- The undeformed comultiplication of `U⟦h⟧`: `Δ(Σ aⱼ hʲ) = Σ Δ(aⱼ) hʲ`. -/
def seriesComul : PowerSeries U →ₗ[PowerSeries k] PowerSeries U ⊗̂[k] PowerSeries U :=
  AdicCompletion.lift 𝔥 (partialComulMod k U) fun {m n} hle => by
    ext a
    simp only [LinearMap.comp_apply, partialComulMod, LinearMap.coe_mk, AddHom.coe_mk]
    change Submodule.factor _ (Submodule.mkQ _ _) = Submodule.mkQ _ _
    rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.mkQ_apply]
    exact (Submodule.Quotient.eq _).mpr (partialComul_sub_mem hle a)

lemma seriesComul_C (x : U) :
    seriesComul k U (C x) = ι _ (constTensor (Coalgebra.comul (R := k) x)) := by
  refine AdicCompletion.ext fun n => ?_
  change Submodule.Quotient.mk (partialComul k U n (C x)) = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  cases n with
  | zero => exact (mem_pow_smul_top _ _).mpr ⟨_, (one_smul _ _).symm⟩
  | succ n =>
    rw [partialComul, Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
      rw [coeff_C, if_neg (Nat.succ_ne_zero j), map_zero, map_zero, smul_zero]]
    simp

lemma isHausdorff_completion (M : Type*) [AddCommGroup M] [Module (PowerSeries k) M] :
    IsHausdorff 𝔥 (AdicCompletion 𝔥 M) :=
  (AdicCompletion.isAdicComplete (M := M)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k))).toIsHausdorff

attribute [local instance] isHausdorff_completion

lemma series_ext {N : Type*} [AddCommGroup N] [Module (PowerSeries k) N] [IsHausdorff 𝔥 N]
    {L₁ L₂ : PowerSeries U →ₗ[PowerSeries k] N} (h : ∀ x, L₁ (C x) = L₂ (C x)) : L₁ = L₂ := by
  have key : ∀ n a, L₁ a - L₂ a ∈ (𝔥 ^ n • ⊤ : Submodule (PowerSeries k) N) := by
    intro n
    induction n with
    | zero => exact fun _ => (mem_pow_smul_top _ _).mpr ⟨_, (one_smul _ _).symm⟩
    | succ n ih =>
      intro a
      rw [eq_X_mul_shift_add_const a, ← X_smul_series (k := k), map_add, map_add, map_smul,
        map_smul, h, add_sub_add_right_eq_sub, ← smul_sub]
      exact X_smul_mem_pow_succ (ih _)
  ext a
  exact sub_eq_zero.mp (IsHausdorff.haus' (I := 𝔥) _ fun n => SModEq.zero.mpr (key n a))

lemma tensorMap_of_apply {M N P Q : Type*} [AddCommGroup M] [Module (PowerSeries k) M]
    [AddCommGroup N] [Module (PowerSeries k) N] [AddCommGroup P] [Module (PowerSeries k) P]
    [AddCommGroup Q] [Module (PowerSeries k) Q] (f : M →ₗ[PowerSeries k] AdicCompletion 𝔥 P)
    (g : N →ₗ[PowerSeries k] AdicCompletion 𝔥 Q) (t : M ⊗[PowerSeries k] N) :
    tensorMap f g (ι _ t) = tensor P Q (TensorProduct.map f g t) := by
  simp only [tensorMap, extend_of, LinearMap.comp_apply]

variable (k U) in
/-- The counit `ε(Σ aⱼ hʲ) = Σ ε(aⱼ) hʲ` of `U⟦h⟧`. -/
def seriesCounit : PowerSeries U →ₐ[PowerSeries k] PowerSeries k :=
  { PowerSeries.map (Bialgebra.counitAlgHom k U).toRingHom with
    commutes' c := by
      change PowerSeries.map _ (PowerSeries.map (algebraMap k U) c) = c
      ext n
      simp only [coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply] }

lemma seriesCounit_C (x : U) :
    seriesCounit k U (C x) = C (Coalgebra.counit (R := k) x) := by
  change PowerSeries.map _ (C x) = _
  rw [map_C]
  rfl

variable (k U) in
/-- The antipode `S(Σ aⱼ hʲ) = Σ S(aⱼ) hʲ` of `U⟦h⟧`. -/
def seriesAntipode : PowerSeries U →ₗ[PowerSeries k] PowerSeries U where
  toFun a := PowerSeries.mk fun n => HopfAlgebra.antipode k (coeff n a)
  map_add' a b := by ext n; simp
  map_smul' c a := by
    ext n
    simp only [coeff_mk, RingHom.id_apply, series_smul, coeff_mul, coeff_map, map_sum,
      ← Algebra.smul_def, map_smul]

lemma seriesAntipode_C (x : U) :
    seriesAntipode k U (C x) = C (HopfAlgebra.antipode k x) := by
  ext n
  simp only [seriesAntipode, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_C]
  split_ifs <;> simp

lemma map_lid_counit (w : U ⊗[k] U) :
    CompletedTensorProduct.map (TensorProduct.lid _ (PowerSeries U)).toLinearMap
      (tensor _ _ (TensorProduct.map (ι _ ∘ₗ (seriesCounit k U).toLinearMap) (ι (PowerSeries U))
        (constTensor w))) =
      ι _ (C (TensorProduct.lid k U (LinearMap.rTensor U (Coalgebra.counit (R := k)) w))) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul x y =>
    simp only [constTensor_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, seriesCounit_C, tensor_of_tmul_of, map_of, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, LinearMap.rTensor_tmul, C_smul_C]

lemma map_rid_counit (w : U ⊗[k] U) :
    CompletedTensorProduct.map (TensorProduct.rid _ (PowerSeries U)).toLinearMap
      (tensor _ _ (TensorProduct.map (ι (PowerSeries U)) (ι _ ∘ₗ (seriesCounit k U).toLinearMap)
        (constTensor w))) =
      ι _ (C (TensorProduct.rid k U (LinearMap.lTensor U (Coalgebra.counit (R := k)) w))) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul x y =>
    simp only [constTensor_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, seriesCounit_C, tensor_of_tmul_of, map_of, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, LinearMap.lTensor_tmul, C_smul_C]

lemma map_mul_antipode_left (w : U ⊗[k] U) :
    CompletedTensorProduct.map (LinearMap.mul' _ (PowerSeries U))
      (tensor _ _ (TensorProduct.map (ι _ ∘ₗ seriesAntipode k U) (ι (PowerSeries U))
        (constTensor w))) =
      ι _ (C (LinearMap.mul' k U (LinearMap.rTensor U (HopfAlgebra.antipode k) w))) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul x y =>
    simp only [constTensor_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
      seriesAntipode_C, tensor_of_tmul_of, map_of, LinearMap.mul'_apply,
      LinearMap.rTensor_tmul, map_mul]

lemma map_mul_antipode_right (w : U ⊗[k] U) :
    CompletedTensorProduct.map (LinearMap.mul' _ (PowerSeries U))
      (tensor _ _ (TensorProduct.map (ι (PowerSeries U)) (ι _ ∘ₗ seriesAntipode k U)
        (constTensor w))) =
      ι _ (C (LinearMap.mul' k U (LinearMap.lTensor U (HopfAlgebra.antipode k) w))) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul x y =>
    simp only [constTensor_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
      seriesAntipode_C, tensor_of_tmul_of, map_of, LinearMap.mul'_apply,
      LinearMap.lTensor_tmul, map_mul]

lemma map_assoc_comul_left (w : U ⊗[k] U) :
    CompletedTensorProduct.map (TensorProduct.assoc _ _ _ _).toLinearMap
      (tensor _ _ (TensorProduct.map (seriesComul k U) (ι (PowerSeries U)) (constTensor w))) =
      ι _ (constTensor3 (TensorProduct.assoc k U U U
        (LinearMap.rTensor U (Coalgebra.comul (R := k)) w))) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul x y =>
    simp only [constTensor_tmul, TensorProduct.map_tmul, seriesComul_C, tensor_of_tmul_of,
      map_of, LinearEquiv.coe_coe, assoc_constTensor, LinearMap.rTensor_tmul]

lemma comul_right (w : U ⊗[k] U) :
    tensor _ _ (TensorProduct.map (ι (PowerSeries U)) (seriesComul k U) (constTensor w)) =
      ι _ (constTensor3 (LinearMap.lTensor U (Coalgebra.comul (R := k)) w)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul x y =>
    simp only [constTensor_tmul, TensorProduct.map_tmul, seriesComul_C, tensor_of_tmul_of,
      LinearMap.lTensor_tmul, constTensor3_tmul]

lemma seriesAntipode_bijective (hS : Function.Bijective (HopfAlgebra.antipode k : U →ₗ[k] U)) :
    Function.Bijective (seriesAntipode k U) :=
  ⟨fun a b h => by
    ext n
    exact hS.1 (by simpa [seriesAntipode] using congrArg (coeff n) h),
   fun b => ⟨PowerSeries.mk fun n => Function.surjInv hS.2 (coeff n b), by
     ext n
     simp [seriesAntipode, Function.surjInv_eq hS.2]⟩⟩

local notation "𝕌" => PowerSeries U

lemma seriesComul_coassoc (x : 𝕌) :
    CompletedTensorProduct.map (TensorProduct.assoc (PowerSeries k) 𝕌 𝕌 𝕌).toLinearMap
      (tensorMap (seriesComul k U) (ι 𝕌) (seriesComul k U x)) =
      tensorMap (ι 𝕌) (seriesComul k U) (seriesComul k U x) := by
  have key : (CompletedTensorProduct.map (TensorProduct.assoc (PowerSeries k) 𝕌 𝕌 𝕌).toLinearMap
      ∘ₗ tensorMap (seriesComul k U) (ι 𝕌)) ∘ₗ seriesComul k U =
      tensorMap (ι 𝕌) (seriesComul k U) ∘ₗ seriesComul k U := series_ext fun y => by
    simp only [LinearMap.comp_apply, seriesComul_C, tensorMap_of_apply, map_assoc_comul_left,
      comul_right, Coalgebra.coassoc_apply]
  exact LinearMap.congr_fun key x

lemma seriesComul_one : seriesComul k U 1 = ι _ ((1 : 𝕌) ⊗ₜ (1 : 𝕌)) := by
  rw [← map_one C, seriesComul_C, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    constTensor_tmul]

lemma seriesComul_mul (x y : 𝕌) : seriesComul k U (x * y) =
    CompletedTensorProduct.map (LinearMap.mul' (PowerSeries k) (𝕌 ⊗[PowerSeries k] 𝕌))
      (tensor _ _ (seriesComul k U x ⊗ₜ seriesComul k U y)) := by
  have hmul : ∀ v w : U, seriesComul k U (C v * C w) = CompletedTensorProduct.map
      (LinearMap.mul' (PowerSeries k) (𝕌 ⊗[PowerSeries k] 𝕌))
      (tensor _ _ (seriesComul k U (C v) ⊗ₜ seriesComul k U (C w))) := fun v w => by
    rw [← map_mul, seriesComul_C, seriesComul_C, seriesComul_C, tensor_of_tmul_of, map_of,
      LinearMap.mul'_apply, ← constTensor_mul,
      show Coalgebra.comul (R := k) (v * w) =
        Coalgebra.comul (R := k) v * Coalgebra.comul (R := k) w from
        map_mul (Bialgebra.comulAlgHom k U) v w]
  have hx : ∀ w : U, seriesComul k U (x * C w) = CompletedTensorProduct.map
      (LinearMap.mul' (PowerSeries k) (𝕌 ⊗[PowerSeries k] 𝕌))
      (tensor _ _ (seriesComul k U x ⊗ₜ seriesComul k U (C w))) := fun w => by
    have key : seriesComul k U ∘ₗ LinearMap.mulRight (PowerSeries k) (C w) =
        CompletedTensorProduct.map (LinearMap.mul' (PowerSeries k) (𝕌 ⊗[PowerSeries k] 𝕌))
          ∘ₗ tensor (𝕌 ⊗[PowerSeries k] 𝕌) (𝕌 ⊗[PowerSeries k] 𝕌)
          ∘ₗ (TensorProduct.mk (PowerSeries k) _ _).flip (seriesComul k U (C w))
          ∘ₗ seriesComul k U := series_ext fun v => hmul v w
    exact LinearMap.congr_fun key x
  have key : seriesComul k U ∘ₗ LinearMap.mulLeft (PowerSeries k) x =
      CompletedTensorProduct.map (LinearMap.mul' (PowerSeries k) (𝕌 ⊗[PowerSeries k] 𝕌))
        ∘ₗ tensor (𝕌 ⊗[PowerSeries k] 𝕌) (𝕌 ⊗[PowerSeries k] 𝕌)
        ∘ₗ TensorProduct.mk (PowerSeries k) _ _ (seriesComul k U x)
        ∘ₗ seriesComul k U := series_ext fun w => hx w
  exact LinearMap.congr_fun key y

lemma seriesCounit_left (x : 𝕌) : CompletedTensorProduct.map
    (TensorProduct.lid (PowerSeries k) 𝕌).toLinearMap
    (tensorMap (ι _ ∘ₗ (seriesCounit k U).toLinearMap) (ι 𝕌) (seriesComul k U x)) = ι 𝕌 x := by
  refine LinearMap.congr_fun (series_ext (L₁ := CompletedTensorProduct.map
    (TensorProduct.lid (PowerSeries k) 𝕌).toLinearMap ∘ₗ tensorMap
      (ι _ ∘ₗ (seriesCounit k U).toLinearMap) (ι 𝕌) ∘ₗ seriesComul k U)
    (L₂ := ι 𝕌) fun y => ?_) x
  simp only [LinearMap.comp_apply, seriesComul_C, tensorMap_of_apply, map_lid_counit,
    Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

lemma seriesCounit_right (x : 𝕌) : CompletedTensorProduct.map
    (TensorProduct.rid (PowerSeries k) 𝕌).toLinearMap
    (tensorMap (ι 𝕌) (ι _ ∘ₗ (seriesCounit k U).toLinearMap) (seriesComul k U x)) = ι 𝕌 x := by
  refine LinearMap.congr_fun (series_ext (L₁ := CompletedTensorProduct.map
    (TensorProduct.rid (PowerSeries k) 𝕌).toLinearMap ∘ₗ tensorMap (ι 𝕌)
      (ι _ ∘ₗ (seriesCounit k U).toLinearMap) ∘ₗ seriesComul k U)
    (L₂ := ι 𝕌) fun y => ?_) x
  simp only [LinearMap.comp_apply, seriesComul_C, tensorMap_of_apply, map_rid_counit,
    Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

lemma seriesAntipode_left (x : 𝕌) : CompletedTensorProduct.map
    (LinearMap.mul' (PowerSeries k) 𝕌)
    (tensorMap (ι 𝕌 ∘ₗ seriesAntipode k U) (ι 𝕌) (seriesComul k U x)) =
      ι 𝕌 (algebraMap (PowerSeries k) 𝕌 (seriesCounit k U x)) := by
  refine LinearMap.congr_fun (series_ext (L₁ := CompletedTensorProduct.map
    (LinearMap.mul' (PowerSeries k) 𝕌) ∘ₗ tensorMap (ι 𝕌 ∘ₗ seriesAntipode k U)
      (ι 𝕌) ∘ₗ seriesComul k U)
    (L₂ := ι 𝕌 ∘ₗ Algebra.linearMap _ _ ∘ₗ (seriesCounit k U).toLinearMap)
    fun y => ?_) x
  simp only [LinearMap.comp_apply, seriesComul_C, tensorMap_of_apply, map_mul_antipode_left,
    HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.linearMap_apply,
    AlgHom.toLinearMap_apply, seriesCounit_C]
  exact congrArg (ι 𝕌) (map_C (algebraMap k U) _).symm

lemma seriesAntipode_right (x : 𝕌) : CompletedTensorProduct.map
    (LinearMap.mul' (PowerSeries k) 𝕌)
    (tensorMap (ι 𝕌) (ι 𝕌 ∘ₗ seriesAntipode k U) (seriesComul k U x)) =
      ι 𝕌 (algebraMap (PowerSeries k) 𝕌 (seriesCounit k U x)) := by
  refine LinearMap.congr_fun (series_ext (L₁ := CompletedTensorProduct.map
    (LinearMap.mul' (PowerSeries k) 𝕌) ∘ₗ tensorMap (ι 𝕌)
      (ι 𝕌 ∘ₗ seriesAntipode k U) ∘ₗ seriesComul k U)
    (L₂ := ι 𝕌 ∘ₗ Algebra.linearMap _ _ ∘ₗ (seriesCounit k U).toLinearMap)
    fun y => ?_) x
  simp only [LinearMap.comp_apply, seriesComul_C, tensorMap_of_apply, map_mul_antipode_right,
    HopfAlgebra.mul_antipode_lTensor_comul_apply, Algebra.linearMap_apply,
    AlgHom.toLinearMap_apply, seriesCounit_C]
  exact congrArg (ι 𝕌) (map_C (algebraMap k U) _).symm

/-- The undeformed topological Hopf algebra `U⟦h⟧` of a Hopf algebra `U` with a countable basis
and a bijective antipode: `Δ`, `ε`, `S` extended coefficientwise. -/
def undeformedHopf {J : Type u} [Countable J] (b : Module.Basis J k U)
    (hS : Function.Bijective (HopfAlgebra.antipode k : U →ₗ[k] U)) :
    TopologicalHopfAlgebra k (PowerSeries U) where
  topologicallyFree := ⟨U, inferInstance, inferInstance, ⟨seriesEquiv⟩⟩
  topologicalRank_le :=
    (csInf_le' (s := {c | ∃ (J : Type u) (e : J → PowerSeries U),
      Module.IsTopologicalBasis (k := k) e ∧ Cardinal.mk J = c})
      ⟨J, _, isTopologicalBasis_series b, rfl⟩).trans Cardinal.mk_le_aleph0
  isAdicComplete := isAdicComplete_series
  comul := seriesComul k U
  counit := seriesCounit k U
  antipode := seriesAntipode k U
  coassoc := seriesComul_coassoc
  comul_one := seriesComul_one
  comul_mul := seriesComul_mul
  counit_left := seriesCounit_left
  counit_right := seriesCounit_right
  antipode_left := seriesAntipode_left
  antipode_right := seriesAntipode_right
  antipode_bijective := seriesAntipode_bijective hS

lemma exists_list_tmul {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (w : M ⊗[k] N) : ∃ l : List (M × N), w = (l.map fun p => p.1 ⊗ₜ[k] p.2).sum := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨[], rfl⟩
  | tmul x y => exact ⟨[(x, y)], by simp⟩
  | add v w hv hw =>
    obtain ⟨l, rfl⟩ := hv
    obtain ⟨l', rfl⟩ := hw
    exact ⟨l ++ l', by simp⟩

/-- The undeformed `U(g)⟦h⟧` is a QUE algebra quantizing `g` (`π` = reduction mod `h`). -/
theorem undeformedHopf_isQuantizationOf {g : Type u} [LieRing g] [LieAlgebra k g] {J : Type u}
    [Countable J] (b : Module.Basis J k (UniversalEnvelopingAlgebra k g))
    (hS : Function.Bijective
      (HopfAlgebra.antipode k : UniversalEnvelopingAlgebra k g →ₗ[k] _)) :
    (undeformedHopf b hS).IsQuantizationOf g := by
  refine ⟨constantCoeff, fun x => ⟨C x, constantCoeff_C x⟩, fun a => ⟨fun h => ?_, ?_⟩,
    fun c a => ?_, fun a => ?_, fun a => ?_⟩
  · obtain ⟨b', hb⟩ := X_dvd_iff.mpr h
    exact ⟨b', by rw [X_smul_series, hb]⟩
  · rintro ⟨b', rfl⟩
    rw [X_smul_series, map_mul, constantCoeff_X, zero_mul]
  · simp only [map_mul, ← coeff_zero_eq_constantCoeff_apply, Algebra.smul_def]
    change coeff 0 (PowerSeries.map (algebraMap k _) c) * _ = _
    rw [coeff_map]
  · change _ = constantCoeff (PowerSeries.map _ a)
    rw [show ∀ p : PowerSeries k, constantCoeff p = coeff 0 p from
      fun p => (coeff_zero_eq_constantCoeff_apply p).symm, coeff_map,
      coeff_zero_eq_constantCoeff_apply]
    rfl
  · obtain ⟨l, hl⟩ := exists_list_tmul (Coalgebra.comul (R := k) (constantCoeff a))
    refine ⟨l.map fun p => (C p.1, C p.2), ?_, ?_⟩
    · change Submodule.Quotient.mk (partialComul k _ 1 a) = _
      rw [partialComul, Finset.sum_range_one, pow_zero, one_smul,
        coeff_zero_eq_constantCoeff_apply, hl]
      simp only [map_list_sum, List.map_map, Function.comp_def, constTensor_tmul]
    · simp only [List.map_map, Function.comp_def, constantCoeff_C, hl]

end Undeformed

section SelfUEA

attribute [local instance] seriesAlgebra

variable (k) in
/-- `c ↦ c x`, the abelian Lie algebra `k` into `k[x]`. -/
def polyLieHom : k →ₗ⁅k⁆ Polynomial k :=
  { LinearMap.toSpanSingleton k (Polynomial k) Polynomial.X with
    map_lie' := fun {a b} => by
      simp only [Ring.lie_def, mul_comm, sub_self]
      exact map_zero (LinearMap.toSpanSingleton k (Polynomial k) Polynomial.X) }

variable (k) in
/-- `k[x] ≅ U(k)`, `x ↦ ι 1`. -/
def polyEquivUEA : Polynomial k ≃ₐ[k] UniversalEnvelopingAlgebra k k :=
  AlgEquiv.ofAlgHom (Polynomial.aeval (UniversalEnvelopingAlgebra.ι k (1 : k)))
    (UniversalEnvelopingAlgebra.lift k (polyLieHom k))
    (UniversalEnvelopingAlgebra.hom_ext k <| LieHom.ext fun c => by
      change Polynomial.aeval _ (UniversalEnvelopingAlgebra.lift k (polyLieHom k)
        (UniversalEnvelopingAlgebra.ι k c)) = UniversalEnvelopingAlgebra.ι k c
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      change Polynomial.aeval (UniversalEnvelopingAlgebra.ι k (1 : k))
        (c • (Polynomial.X : Polynomial k)) = _
      rw [map_smul, Polynomial.aeval_X, ← map_smul, smul_eq_mul, mul_one])
    (Polynomial.algHom_ext <| by
      rw [AlgHom.comp_apply, Polynomial.aeval_X, UniversalEnvelopingAlgebra.lift_ι_apply]
      exact one_smul k Polynomial.X)

lemma uea_mul_comm (a b : UniversalEnvelopingAlgebra k k) : a * b = b * a := by
  obtain ⟨p, rfl⟩ := (polyEquivUEA k).surjective a
  obtain ⟨q, rfl⟩ := (polyEquivUEA k).surjective b
  rw [← map_mul, mul_comm, map_mul]

variable (k) in
/-- The antipode of `U(k)`, multiplicative since `U(k)` is commutative. -/
def ueaAntipodeAlgHom : UniversalEnvelopingAlgebra k k →ₐ[k] UniversalEnvelopingAlgebra k k :=
  AlgHom.ofLinearMap (HopfAlgebra.antipode k)
    (by simp [HopfAlgebra.antipode, UniversalEnvelopingAlgebra.antipode])
    fun a b => by
      change UniversalEnvelopingAlgebra.antipode k k (a * b) =
        UniversalEnvelopingAlgebra.antipode k k a * UniversalEnvelopingAlgebra.antipode k k b
      simp only [UniversalEnvelopingAlgebra.antipode, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, map_mul, LinearEquiv.coe_coe,
        MulOpposite.coe_opLinearEquiv_symm, MulOpposite.unop_mul]
      exact uea_mul_comm _ _

lemma ueaAntipode_bijective : Function.Bijective
    (HopfAlgebra.antipode k : UniversalEnvelopingAlgebra k k →ₗ[k] _) := by
  have h : (ueaAntipodeAlgHom k).comp (ueaAntipodeAlgHom k) = AlgHom.id k _ :=
    UniversalEnvelopingAlgebra.hom_ext k <| LieHom.ext fun c => by
      simp [ueaAntipodeAlgHom, HopfAlgebra.antipode, UniversalEnvelopingAlgebra.antipode,
        UniversalEnvelopingAlgebra.antipodeLieHom]
  exact Function.Involutive.bijective fun x => DFunLike.congr_fun h x

/-- The basis `ι(1)ⁿ` of `U(k) ≅ k[x]`. -/
def ueaBasis : Module.Basis (ULift.{u} ℕ) k (UniversalEnvelopingAlgebra k k) :=
  ((Polynomial.basisMonomials k).map (polyEquivUEA k).toLinearEquiv).reindex Equiv.ulift.symm

/-- The undeformed `U(k)⟦h⟧ ≅ k[x]⟦h⟧` of the one-dimensional abelian Lie algebra `k`, with
`Δ x = x ⊗ 1 + 1 ⊗ x`, `ε x = 0`, `S x = -x` extended coefficientwise. -/
def ueaSelfHopf : TopologicalHopfAlgebra k (PowerSeries (UniversalEnvelopingAlgebra k k)) :=
  undeformedHopf ueaBasis ueaAntipode_bijective

/-- The trivial deformation `U(k)⟦h⟧` of the one-dimensional abelian Lie algebra `k` (a nonzero
`g`) is a QUE algebra quantizing `k` (`U(g)⟦h⟧` undeformed is a QUE algebra). Catches a
kernel other than `hA`, counits or coproducts not reducing to those of `U(g)` mod `h`.
Catalogue: qt-def-quantized-universal-enveloping-algebra. -/
theorem ueaSelfHopf_isQuantizationOf_self : (ueaSelfHopf (k := k)).IsQuantizationOf k :=
  undeformedHopf_isQuantizationOf _ _

end SelfUEA

/-- `δ₁(a) = a - ε(a)1`. Catches `δₙ = Δ[n]` (the counit not subtracted).
Catalogue: qt-con-mutually-inverse-que-qfsh-constructions. -/
theorem reducedComul_one {H : Type*} [Ring H] [Algebra (PowerSeries k) H]
    (𝓗 : TopologicalHopfAlgebra k H) (a : H) : 𝓗.reducedComul 1 a =
      ι _ (PiTensorProduct.tprod _ fun _ => a - algebraMap _ H (𝓗.counit a)) := by
  change CompletedTensorProduct.map _ (ι _ ((PiTensorProduct.subsingletonEquiv
    (s := fun _ : Fin 1 => H) 0).symm a)) = _
  rw [PiTensorProduct.subsingletonEquiv_symm_apply']
  change ι _ (PiTensorProduct.map _ (PiTensorProduct.tprod _ fun _ => a)) = _
  rw [PiTensorProduct.map_tprod]
  rfl

/-- Elements of `A'` satisfy `δ₁(a) ∈ hA`, i.e. `a ≡ ε(a) (mod h)`. Catches the bound `hⁿ⁻¹`.
Catalogue: qt-con-mutually-inverse-que-qfsh-constructions. -/
theorem reducedComul_one_mem {H : Type*} [Ring H] [Algebra (PowerSeries k) H]
    (𝓗 : TopologicalHopfAlgebra k H) {a : H} (ha : a ∈ 𝓗.drinfeldSubmodule) :
    𝓗.reducedComul 1 a ∈ (𝔥 ^ 1 • ⊤ : Submodule (PowerSeries k) _) :=
  Submodule.mem_comap.mp (Submodule.mem_iInf _ |>.mp ha 1)

lemma pow_le_span_X_pow (M : Submodule (PowerSeries k) (PowerSeries k))
    (hM : M ≤ Submodule.span _ {X}) (N : ℕ) :
    M ^ N ≤ Submodule.span _ {(X : PowerSeries k) ^ N} := by
  induction N with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ N ih =>
    rw [pow_succ, pow_succ]
    refine (mul_le_mul' ih hM).trans ?_
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

/-- The QUE-dual of the trivial QUE algebra `k⟦h⟧` contains the inclusion `A' → k⟦h⟧`, which is
continuous because `m = h k⟦h⟧`. Catches `m` taken to be all of `A'` (then only `0` is continuous).
Catalogue: qt-def-que-dual. -/
theorem subtype_mem_queDual :
    (trivialHopf (k := k)).drinfeldSubmodule.subtype ∈ (trivialHopf (k := k)).queDual := by
  intro n
  refine Filter.eventually_atTop.mpr ⟨n, fun N hN a ha => ?_⟩
  have hM : (trivialHopf (k := k)).drinfeldMaxIdeal ≤ Submodule.span _ {X} := fun x hx => by
    have := hx.2
    simpa [trivialHopf_counit] using this
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (pow_le_span_X_pow _ hM N ha)
  exact (pow_dvd_pow X hN).trans ⟨c, by rw [Submodule.subtype_apply, ← hc, smul_eq_mul, mul_comm]⟩

/-- The counit of `A`, restricted to `A'`, lies in the QUE-dual of every `A`: `ε(mᴺ) ⊂ hᴺ`.
Catches `m` taken to be all of `A'` and continuity asked at every `N` (`ε(m⁰) = ε(A') ∋ 1`).
Catalogue: qt-def-que-dual. -/
theorem counit_mem_queDual {H : Type*} [Ring H] [Algebra (PowerSeries k) H]
    (𝓗 : TopologicalHopfAlgebra k H) :
    𝓗.counit.toLinearMap ∘ₗ 𝓗.drinfeldSubmodule.subtype ∈ 𝓗.queDual := by
  intro n
  refine Filter.eventually_atTop.mpr ⟨n, fun N hN a ha => ?_⟩
  have hM : 𝓗.drinfeldMaxIdeal.map 𝓗.counit.toLinearMap ≤ Submodule.span _ {X} :=
    Submodule.map_le_iff_le_comap.mpr inf_le_right
  have hmem : 𝓗.counit (a : H) ∈ Submodule.span (PowerSeries k) {(X : PowerSeries k) ^ N} :=
    pow_le_span_X_pow _ hM N (by
      rw [← Submodule.map_pow]
      exact Submodule.mem_map_of_mem ha)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact (pow_dvd_pow X hN).trans ⟨c, by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply, ← hc,
      smul_eq_mul, mul_comm]⟩

/-- A functional in the QUE-dual vanishes on `⋂ₙ mᴺ`: it is `m`-adically continuous. Catches the
continuity condition dropped (every functional on `A'` admitted).
Catalogue: qt-def-que-dual. -/
theorem eq_zero_of_mem_iInf_pow {H : Type*} [Ring H] [Algebra (PowerSeries k) H]
    (𝓗 : TopologicalHopfAlgebra k H) {φ : Module.Dual (PowerSeries k) 𝓗.drinfeldSubmodule}
    (hφ : φ ∈ 𝓗.queDual) (a : 𝓗.drinfeldSubmodule)
    (ha : ∀ N, (a : H) ∈ 𝓗.drinfeldMaxIdeal ^ N) : φ a = 0 := by
  ext m
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hφ (m + 1))
  exact X_pow_dvd_iff.mp (hN N le_rfl a (ha N)) m (Nat.lt_succ_self m)

/-- A functional equal to `1` on a sequence `x N ∈ mᴺ` (tending to `0` `m`-adically) is not in the
QUE-dual: it is not `m`-adically continuous. The hypotheses hold in `U(k)⟦h⟧'` (`x N = (hx)ᴺ`).
Catches the continuity condition dropped (every functional on `A'` admitted).
Catalogue: qt-def-que-dual. -/
theorem not_mem_queDual_of_eq_one {H : Type v} [Ring H] [Algebra (PowerSeries k) H]
    (𝓗 : TopologicalHopfAlgebra k H) (φ : Module.Dual (PowerSeries k) 𝓗.drinfeldSubmodule)
    (x : ℕ → 𝓗.drinfeldSubmodule) (hx : ∀ N, (x N : H) ∈ 𝓗.drinfeldMaxIdeal ^ N)
    (hφ : ∀ N, φ (x N) = 1) : φ ∉ 𝓗.queDual := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h 1)
  have := hN N le_rfl (x N) (hx N)
  rw [hφ, pow_one, PowerSeries.X_dvd_iff] at this
  simp at this

/-- For `A = k⟦h⟧` with `Δ a = 1 ⊗ a`, the product of `Spec(A*)` is the convolution
`(φψ)(a) = φ(1) ψ(a)`. Catches the pointwise product `φ(a) ψ(a)` and the opposite convolution.
Catalogue: qt-def-quantized-formal-sl-n. -/
theorem dualFormalGroup_trivial_mul (D : (trivialHopf (k := k)).DualFormalGroup)
    (b b' : D.toHFormalGroup.Functions) (a : PowerSeries k) :
    D.toDual (b * b') a = D.toDual b 1 * D.toDual b' a := by
  have key : ∀ n, X ^ n ∣ D.toDual (b * b') a - D.toDual b 1 * D.toDual b' a := fun n => by
    simpa using D.toDual_mul b b' a n [(1, a)]
      (by rw [trivialHopf_comul, AdicCompletion.eval_of]; simp)
  rw [← sub_eq_zero]
  ext m
  simpa using (X_pow_dvd_iff.mp (key (m + 1))) m (Nat.lt_succ_self m)

/-- The unit of `Spec(A*)` is the counit of `A`: for `A = k⟦h⟧`, `1 ↦ id`.
Catalogue: qt-def-quantized-formal-sl-n. -/
theorem dualFormalGroup_trivial_one (D : (trivialHopf (k := k)).DualFormalGroup)
    (a : PowerSeries k) : D.toDual 1 a = a := by
  rw [D.toDual_one, trivialHopf_counit]; rfl

lemma X_pow_dvd_sub_of_eval (a : PowerSeries k) (n : ℕ) (l : List (PowerSeries k × PowerSeries k))
    (h : AdicCompletion.eval 𝔥 _ n ((trivialHopf (k := k)).comul a) =
      Submodule.Quotient.mk (l.map fun p => p.1 ⊗ₜ[PowerSeries k] p.2).sum) :
    (X : PowerSeries k) ^ n ∣ a - (l.map fun p => p.1 * p.2).sum := by
  rw [trivialHopf_comul, AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.eq] at h
  have hm := Submodule.mem_map_of_mem (f := LinearMap.mul' (PowerSeries k) (PowerSeries k)) h
  rw [Submodule.map_smul''] at hm
  have hm' := Submodule.smul_mono le_rfl le_top hm
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hm'
  simpa [map_sub, map_list_sum, List.map_map, Function.comp_def] using hm'

lemma ringLmapEquivSelf_symm_apply' (b a : PowerSeries k) :
    (LinearMap.ringLmapEquivSelf (PowerSeries k) (PowerSeries k) (PowerSeries k)).symm b a =
      a * b := by
  simp

/-- The h-formal group `Spec(A*)` dual to the trivial QUE algebra `A = k⟦h⟧` (`g = 0`): the
trivial h-formal group, `A* = k⟦h⟧` with `φ_b(a) = a b`. The degenerate object.
Catalogue: qt-def-quantized-formal-sl-n. -/
def dualFormalGroupTrivial : (trivialHopf (k := k)).DualFormalGroup where
  toHFormalGroup := trivialHFormalGroup
  toDual := (LinearMap.ringLmapEquivSelf (PowerSeries k) (PowerSeries k) (PowerSeries k)).symm
  toDual_one := LinearMap.ext_ring (by
    rw [ringLmapEquivSelf_symm_apply', trivialHopf_counit, mul_one]; rfl)
  toDual_mul b b' a n l h := by
    obtain ⟨c, hc⟩ := X_pow_dvd_sub_of_eval a n l h
    refine ⟨c * (b * b'), ?_⟩
    have e : ((l.map fun p => p.1 * p.2).sum) * (b * b') =
        (l.map fun p => p.1 * b * (p.2 * b')).sum := by
      rw [← List.sum_map_mul_right]
      exact congrArg List.sum (List.map_congr_left fun p _ => by ring)
    simp only [ringLmapEquivSelf_symm_apply']
    rw [mul_comm _ (b * b'), ← e, mul_comm (b * b'), ← sub_mul, hc, mul_assoc]
  toDual_comul a a' := ⟨(a * a') • evalPt, isCoordContinuous_of_fintype _,
    fun b b' => by
      funext _
      simp only [LinearMap.smul_apply, Pi.smul_apply, evalPt, LinearMap.pi_apply,
        LinearMap.proj_apply, trivialQFSH, unitCoord, PowerSeries.outerProduct,
        ringLmapEquivSelf_symm_apply', smul_eq_mul]
      show a * a' * (b * b') = a * b * (a' * b')
      ring,
    fun b => by
      funext _
      simp only [LinearMap.smul_apply, Pi.smul_apply, evalPt, LinearMap.pi_apply,
        LinearMap.proj_apply, trivialQFSH, LinearMap.id_apply, ringLmapEquivSelf_symm_apply',
        smul_eq_mul]⟩

/-- `dualFormalGroupTrivial` at `k = ℚ`: the degenerate witness (`A = ℚ⟦h⟧`, `g = 0`,
`Spec(A*)` the one-point h-formal group).
Catalogue: qt-def-quantized-formal-sl-n. -/
def dualFormalGroupTrivialRat : (trivialHopf (k := ℚ)).DualFormalGroup :=
  dualFormalGroupTrivial

/-- The library's quantum Serre element agrees with the source's quantum Serre relation
`Σ_{r=0}^{n} (-1)^r [n choose r]_q X_i^{n-r} X_j X_i^r`, `n = 1 - a_ij`, at a simply-laced pair
(`(α_i, α_i) = 2`, `(α_i, α_j) = -1`, so `n = 2`, `q = v`, `[2 choose 1]_v = v + v⁻¹`):
`X_i² X_j - (v + v⁻¹) X_i X_j X_i + X_j X_i²`.
Catalogue: qt-con-quantized-universal-enveloping-algebra-drinfeld-jimbo-quantu. -/
theorem serre_agreement {I : Type*} {B : Type*} [Ring B] [Algebra (RatFunc k) B]
    (A : Matrix I I ℤ) (X : I → B) (i j : I) (hii : A i i = 2) (hij : A i j = -1) :
    QuantumGroup.DrinfeldJimbo.serre k A X i j = X i ^ 2 * X j -
      (((QuantumGroup.ratParam k : RatFunc k) + ((QuantumGroup.ratParam k)⁻¹ : (RatFunc k)ˣ)) •
        (X i * X j * X i)) + X j * X i ^ 2 := by
  have hn : (1 - 2 * A i j / A i i).toNat = 2 := by rw [hii, hij]; rfl
  have hv : ((QuantumGroup.ratParam k : RatFunc k))⁻¹ * (1 + (QuantumGroup.ratParam k) ^ 2) =
      (QuantumGroup.ratParam k : RatFunc k) + (QuantumGroup.ratParam k : RatFunc k)⁻¹ := by
    have h0 : (QuantumGroup.ratParam k : RatFunc k) ≠ 0 := Units.ne_zero _
    field_simp
    ring
  simp only [QuantumGroup.DrinfeldJimbo.serre, hn]
  norm_num [Finset.sum_range_succ, balancedBinomial, qBinomial, qBinomialNat, hii]
  rw [hv, sub_eq_add_neg]

/-- The library's Hopf structure on `U_q(g)`, read through the Mathlib `HopfAlgebra` it defines
(`HopfStructure.toHopfAlgebra`), has the source's comultiplication and counit on generators:
`Δ(E_i) = E_i ⊗ 1 + K_{α_i} ⊗ E_i`, `Δ(F_i) = F_i ⊗ K_{-α_i} + 1 ⊗ F_i`,
`Δ(K_λ) = K_λ ⊗ K_λ`, `ε(E_i) = ε(F_i) = 0`, `ε(K_λ) = 1`.
Catalogue: qt-def-comultiplication-and-counit-on-a-quantized-enveloping-algebr. -/
theorem hopfStructure_agreement {I : Type*} [Fintype I] [DecidableEq I]
    {A P C : Matrix I I ℤ} (H : QuantumGroup.DrinfeldJimbo.HopfStructure k A P C) (i : I)
    (μ : I → ℤ) :
    letI := H.toHopfAlgebra
    Coalgebra.comul (R := RatFunc k) (QuantumGroup.DrinfeldJimbo.E (k := k) (P := P) (C := C)
        (A := A) i) =
      QuantumGroup.DrinfeldJimbo.E i ⊗ₜ 1 + QuantumGroup.DrinfeldJimbo.K (C i) ⊗ₜ
        QuantumGroup.DrinfeldJimbo.E i ∧
    Coalgebra.comul (R := RatFunc k) (QuantumGroup.DrinfeldJimbo.F (k := k) (P := P) (C := C)
        (A := A) i) =
      QuantumGroup.DrinfeldJimbo.F i ⊗ₜ QuantumGroup.DrinfeldJimbo.K (-C i) + 1 ⊗ₜ
        QuantumGroup.DrinfeldJimbo.F i ∧
    Coalgebra.comul (R := RatFunc k) (QuantumGroup.DrinfeldJimbo.K (k := k) (P := P) (C := C)
        (A := A) μ) = QuantumGroup.DrinfeldJimbo.K μ ⊗ₜ QuantumGroup.DrinfeldJimbo.K μ ∧
    Coalgebra.counit (R := RatFunc k) (QuantumGroup.DrinfeldJimbo.E (k := k) (P := P) (C := C)
        (A := A) i) = 0 ∧
    Coalgebra.counit (R := RatFunc k) (QuantumGroup.DrinfeldJimbo.F (k := k) (P := P) (C := C)
        (A := A) i) = 0 ∧
    Coalgebra.counit (R := RatFunc k) (QuantumGroup.DrinfeldJimbo.K (k := k) (P := P) (C := C)
        (A := A) μ) = 1 :=
  ⟨H.comul_E i, H.comul_F i, H.comul_K μ, H.counit_E i, H.counit_F i, H.counit_K μ⟩

namespace GaDual

open Finset

local notation "𝕜" => PowerSeries k

/-- `k⟦h⟧` acting on `k⟦h⟧[[u]]` coefficientwise (Mathlib's `algebraPowerSeries` instead sends
`h ↦ u`). -/
@[instance_reducible]
def coeffAlgebra : Algebra 𝕜 (PowerSeries 𝕜) :=
  letI : Algebra 𝕜 𝕜 := Algebra.id 𝕜
  MvPowerSeries.instAlgebra (σ := Unit) (R := 𝕜) (A := 𝕜)

attribute [local instance 2000] coeffAlgebra

lemma coeffAlgebra_algebraMap (c : 𝕜) : algebraMap 𝕜 (PowerSeries 𝕜) c = C c :=
  MvPowerSeries.algebraMap_apply (R := 𝕜) (A := 𝕜) (σ := Unit)

/-- The `k⟦h⟧`-module structure of `k⟦h⟧[[u]]` is the one of its algebra structure. -/
local instance (priority := high) : Module 𝕜 (PowerSeries 𝕜) := Algebra.toModule

lemma coeff_smul' (n : ℕ) (c : 𝕜) (f : PowerSeries 𝕜) : coeff n (c • f) = c * coeff n f := by
  rw [Algebra.smul_def, coeffAlgebra_algebraMap, coeff_C_mul]

lemma choose_mul_choose (i j l : ℕ) :
    (i + j).choose i * (i + j + l).choose (i + j) = (j + l).choose j * (i + j + l).choose i := by
  have h := Nat.choose_mul (n := i + j + l) (k := i + j) (s := i) (by omega)
  rw [show i + j + l - i = j + l by omega, show i + j - i = j by omega] at h
  rw [mul_comm, h, mul_comm]

lemma alternating_choose (n : ℕ) :
    ∑ p ∈ antidiagonal n, ((-1 : 𝕜) ^ p.1 * (n.choose p.1 : 𝕜)) = if n = 0 then 1 else 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have := congrArg (Int.cast : ℤ → 𝕜) (Int.alternating_sum_range_choose (n := n))
  push_cast at this
  rw [this]

lemma mvCoeff_eq (g : PowerSeries k) (d : Unit →₀ ℕ) :
    MvPowerSeries.coeff d g = coeff (d ()) g := by
  rw [coeff_def rfl]

lemma sum_antidiagonal_three {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → ℕ → M) :
    ∑ p ∈ antidiagonal N, ∑ q ∈ antidiagonal p.2, f q.1 p.1 q.2 =
      ∑ r ∈ antidiagonal N, ∑ s ∈ antidiagonal r.2, f r.1 s.1 s.2 := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩)
    (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal,
      Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, and_true, true_and, imp_true_iff]
  all_goals omega

/-- Index of the formal basis `uⁿ`. -/
abbrev Idx : Type u := ULift.{u} ℕ

/-- A linear map between coordinate modules is continuous when each output coordinate vanishes
as soon as finitely many input coordinates do. -/
lemma isCoordContinuous_of_vanish {I K : Type*} (f : (I → 𝕜) →ₗ[𝕜] (K → 𝕜))
    (h : ∀ c, ∃ s : Finset I, ∀ x, (∀ i ∈ s, x i = 0) → f x c = 0) : IsCoordContinuous f := by
  classical
  intro c n
  obtain ⟨s, hs⟩ := h c
  refine ⟨s, fun x hx => ?_⟩
  choose y hy using hx
  let y' : I → 𝕜 := fun i => if hi : i ∈ s then y i hi else 0
  have h0 : f (x - (X ^ n : 𝕜) • y') c = 0 := hs _ fun i hi => by
    simp [y', hi, hy i hi]
  rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, sub_eq_zero, smul_eq_mul] at h0
  exact ⟨f y' c, h0⟩

/-- Coordinates of `f ∈ k⟦h⟧[[u]]`: its coefficients. -/
def gaCoord : PowerSeries 𝕜 ≃ₗ[𝕜] (Idx → 𝕜) where
  toFun f i := coeff i.down f
  invFun g := PowerSeries.mk fun n => g ⟨n⟩
  map_add' f g := by funext i; simp
  map_smul' c f := by funext i; simp
  left_inv f := by ext n; simp
  right_inv g := by funext i; simp

@[simp] lemma gaCoord_apply (f : PowerSeries 𝕜) (i : Idx) : gaCoord f i = coeff i.down f := rfl

@[simp] lemma gaCoord_symm_apply (g : Idx → 𝕜) :
    (gaCoord (k := k)).symm g = PowerSeries.mk fun n => g ⟨n⟩ := rfl

/-- `Δ f = f(u + v)`: `Δ(f)(i, j) = C(i+j, i) fᵢ₊ⱼ`. -/
def gaComul : PowerSeries 𝕜 →ₗ[𝕜] (Idx × Idx → 𝕜) where
  toFun f p := ((p.1.down + p.2.down).choose p.1.down : 𝕜) * coeff (p.1.down + p.2.down) f
  map_add' f g := by funext p; simp [mul_add]
  map_smul' c f := by funext p; simp; ring

@[simp] lemma gaComul_apply (f : PowerSeries 𝕜) (p : Idx × Idx) : gaComul f p =
    ((p.1.down + p.2.down).choose p.1.down : 𝕜) * coeff (p.1.down + p.2.down) f := rfl

/-- `ε f = f(0)`. -/
def gaCounit : PowerSeries 𝕜 →ₐ[𝕜] 𝕜 :=
  { (constantCoeff : PowerSeries 𝕜 →+* 𝕜) with
    commutes' := fun c => by
      change constantCoeff (algebraMap 𝕜 (PowerSeries 𝕜) c) = c
      rw [coeffAlgebra_algebraMap, constantCoeff_C] }

@[simp] lemma gaCounit_apply (f : PowerSeries 𝕜) : gaCounit f = coeff 0 f := by
  simp [gaCounit]

/-- `S f = f(-u)`. -/
def gaAntipode : PowerSeries 𝕜 →ₗ[𝕜] PowerSeries 𝕜 where
  toFun f := rescale (-1) f
  map_add' := map_add _
  map_smul' c f := by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_smul', RingHom.id_apply, coeff_rescale, coeff_rescale, coeff_smul']; ring

@[simp] lemma gaAntipode_apply (f : PowerSeries 𝕜) : gaAntipode f = rescale (-1) f := rfl

/-- Product on coordinates: `m(t)ₙ = Σ_{i+j=n} t(i, j)`. -/
def gaMul : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx → 𝕜) :=
  LinearMap.pi fun n => ∑ p ∈ antidiagonal n.down, LinearMap.proj (⟨p.1⟩, ⟨p.2⟩)

@[simp] lemma gaMul_apply (t : Idx × Idx → 𝕜) (n : Idx) :
    gaMul t n = ∑ p ∈ antidiagonal n.down, t (⟨p.1⟩, ⟨p.2⟩) := by
  simp [gaMul]

/-- Product on `B ⊗̂ B = k⟦h⟧^{J × J}`: `(t t')(i, j) = Σ t(i₁, j₁) t'(i₂, j₂)`. -/
def gaMulTwo : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx × Idx → 𝕜) :=
  LinearMap.mk₂ 𝕜 (fun t t' q => ∑ p ∈ antidiagonal q.1.down ×ˢ antidiagonal q.2.down,
      t (⟨p.1.1⟩, ⟨p.2.1⟩) * t' (⟨p.1.2⟩, ⟨p.2.2⟩))
    (fun _ _ _ => by funext; simp [add_mul, sum_add_distrib])
    (fun _ _ _ => by funext; simp [mul_sum, mul_assoc])
    (fun _ _ _ => by funext; simp [mul_add, sum_add_distrib])
    (fun _ _ _ => by funext; simp [mul_sum, mul_left_comm])

@[simp] lemma gaMulTwo_apply (t t' : Idx × Idx → 𝕜) (q : Idx × Idx) :
    gaMulTwo t t' q = ∑ p ∈ antidiagonal q.1.down ×ˢ antidiagonal q.2.down,
      t (⟨p.1.1⟩, ⟨p.2.1⟩) * t' (⟨p.1.2⟩, ⟨p.2.2⟩) := rfl

/-- `Δ ⊗ id` on coordinates. -/
def gaComulLeft : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx × (Idx × Idx) → 𝕜) :=
  LinearMap.pi fun q => ((q.1.down + q.2.1.down).choose q.1.down : 𝕜) •
    LinearMap.proj (⟨q.1.down + q.2.1.down⟩, q.2.2)

@[simp] lemma gaComulLeft_apply (t : Idx × Idx → 𝕜) (q : Idx × (Idx × Idx)) :
    gaComulLeft t q = ((q.1.down + q.2.1.down).choose q.1.down : 𝕜) *
      t (⟨q.1.down + q.2.1.down⟩, q.2.2) := rfl

/-- `id ⊗ Δ` on coordinates. -/
def gaComulRight : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx × (Idx × Idx) → 𝕜) :=
  LinearMap.pi fun q => ((q.2.1.down + q.2.2.down).choose q.2.1.down : 𝕜) •
    LinearMap.proj (q.1, ⟨q.2.1.down + q.2.2.down⟩)

@[simp] lemma gaComulRight_apply (t : Idx × Idx → 𝕜) (q : Idx × (Idx × Idx)) :
    gaComulRight t q = ((q.2.1.down + q.2.2.down).choose q.2.1.down : 𝕜) *
      t (q.1, ⟨q.2.1.down + q.2.2.down⟩) := rfl

/-- `ε ⊗ id` on coordinates. -/
def gaCounitLeft : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx → 𝕜) :=
  LinearMap.pi fun n => LinearMap.proj (⟨0⟩, n)

/-- `id ⊗ ε` on coordinates. -/
def gaCounitRight : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx → 𝕜) :=
  LinearMap.pi fun n => LinearMap.proj (n, ⟨0⟩)

/-- `μ(S ⊗ id)` on coordinates. -/
def gaAntipodeLeft : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx → 𝕜) :=
  LinearMap.pi fun n => ∑ p ∈ antidiagonal n.down, ((-1) ^ p.1 : 𝕜) • LinearMap.proj (⟨p.1⟩, ⟨p.2⟩)

/-- `μ(id ⊗ S)` on coordinates. -/
def gaAntipodeRight : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx → 𝕜) :=
  LinearMap.pi fun n => ∑ p ∈ antidiagonal n.down, ((-1) ^ p.2 : 𝕜) • LinearMap.proj (⟨p.1⟩, ⟨p.2⟩)

@[simp] lemma gaAntipodeLeft_apply (t : Idx × Idx → 𝕜) (n : Idx) : gaAntipodeLeft t n =
    ∑ p ∈ antidiagonal n.down, (-1) ^ p.1 * t (⟨p.1⟩, ⟨p.2⟩) := by
  simp [gaAntipodeLeft]

@[simp] lemma gaAntipodeRight_apply (t : Idx × Idx → 𝕜) (n : Idx) : gaAntipodeRight t n =
    ∑ p ∈ antidiagonal n.down, (-1) ^ p.2 * t (⟨p.1⟩, ⟨p.2⟩) := by
  simp [gaAntipodeRight]

/-- Vandermonde in two variables: `Δ(ab) = Δ(a) Δ(b)` coordinatewise. -/
lemma gaComul_mul (a b : PowerSeries 𝕜) (i j : ℕ) :
    ((i + j).choose i : 𝕜) * coeff (i + j) (a * b) =
      ∑ p ∈ antidiagonal i ×ˢ antidiagonal j,
        ((p.1.1 + p.2.1).choose p.1.1 : 𝕜) * coeff (p.1.1 + p.2.1) a *
          (((p.1.2 + p.2.2).choose p.1.2 : 𝕜) * coeff (p.1.2 + p.2.2) b) := by
  rw [coeff_mul, mul_sum, sum_product]
  have hl : ∀ q ∈ antidiagonal (i + j), ((i + j).choose i : 𝕜) * (coeff q.1 a * coeff q.2 b) =
      ∑ r ∈ antidiagonal i, (q.1.choose r.1 : 𝕜) * (q.2.choose r.2 : 𝕜) *
        (coeff q.1 a * coeff q.2 b) := fun q hq => by
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    rw [← sum_mul, ← hq, Nat.add_choose_eq]; push_cast; rfl
  rw [sum_congr rfl hl, sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hr
  let e : ℕ × ℕ → ℕ × ℕ := fun s => (r.1 + s.1, r.2 + s.2)
  have he : Set.InjOn e (antidiagonal j) := fun s _ s' _ h => by
    simp only [e, Prod.mk.injEq] at h; ext <;> omega
  have hsub : (antidiagonal j).image e ⊆ antidiagonal (i + j) := fun q hq => by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hq
    rw [HasAntidiagonal.mem_antidiagonal] at hs ⊢; simp only [e]; omega
  rw [← sum_subset hsub, sum_image he]
  · refine sum_congr rfl fun s _ => ?_
    simp only [e]; ring
  · intro q hq hq'
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    have : q.1 < r.1 ∨ q.2 < r.2 := by
      by_contra hc; push Not at hc
      exact hq' (mem_image.mpr ⟨(q.1 - r.1, q.2 - r.2),
        by rw [HasAntidiagonal.mem_antidiagonal]; omega,
        by simp only [e]; ext <;> simp <;> omega⟩)
    rcases this with h | h <;> simp [Nat.choose_eq_zero_of_lt h]

lemma antipodeLeft_comul (a : PowerSeries 𝕜) (n : ℕ) : ∑ p ∈ antidiagonal n,
    (-1 : 𝕜) ^ p.1 * (((p.1 + p.2).choose p.1 : 𝕜) * coeff (p.1 + p.2) a) =
      coeff n (C (coeff 0 a)) := by
  have h : ∀ p ∈ antidiagonal n,
      (-1 : 𝕜) ^ p.1 * (((p.1 + p.2).choose p.1 : 𝕜) * coeff (p.1 + p.2) a) =
        (-1 : 𝕜) ^ p.1 * (n.choose p.1 : 𝕜) * coeff n a := fun p hp => by
    rw [HasAntidiagonal.mem_antidiagonal] at hp; rw [hp]; ring
  rw [sum_congr rfl h, ← sum_mul, alternating_choose, coeff_C]
  split_ifs with hn <;> simp [hn]

lemma antipodeRight_comul (a : PowerSeries 𝕜) (n : ℕ) : ∑ p ∈ antidiagonal n,
    (-1 : 𝕜) ^ p.2 * (((p.1 + p.2).choose p.1 : 𝕜) * coeff (p.1 + p.2) a) =
      coeff n (C (coeff 0 a)) := by
  rw [← antipodeLeft_comul a n]
  refine Eq.trans ?_ (Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ =>
    (-1 : 𝕜) ^ p.1 * (((p.1 + p.2).choose p.1 : 𝕜) * coeff (p.1 + p.2) a)))
  refine sum_congr rfl fun p _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [add_comm p.2 p.1, Nat.choose_symm_add]

/-- The classical limit `B → B/hB = k[[u]]`: reduce every coefficient mod `h`. -/
def gaLimit : PowerSeries 𝕜 →+* PowerSeries k := PowerSeries.map constantCoeff

lemma gaLimit_coeff (b : PowerSeries 𝕜) (n : ℕ) :
    coeff n (gaLimit b) = constantCoeff (coeff n b) := coeff_map _ _ _

lemma gaLimit_surjective : Function.Surjective (gaLimit (k := k)) := fun g =>
  ⟨PowerSeries.map C g, PowerSeries.ext fun n => by simp [gaLimit_coeff, coeff_map]⟩

lemma gaLimit_eq_zero (b : PowerSeries 𝕜) : gaLimit b = 0 ↔ ∃ b', b = (X : 𝕜) • b' := by
  constructor
  · intro h
    have hd : ∀ n, (X : 𝕜) ∣ coeff n b := fun n => X_dvd_iff.mpr (by
      rw [← gaLimit_coeff, h, map_zero])
    choose c hc using hd
    exact ⟨PowerSeries.mk c, PowerSeries.ext fun n => by rw [coeff_smul', coeff_mk, hc]⟩
  · rintro ⟨b', rfl⟩
    refine PowerSeries.ext fun n => ?_
    rw [gaLimit_coeff, coeff_smul', map_mul, constantCoeff_X, zero_mul, map_zero]

lemma gaLimit_smul (c : 𝕜) (b : PowerSeries 𝕜) :
    gaLimit (c • b) = C (constantCoeff c) * gaLimit b := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_C_mul, gaLimit_coeff, gaLimit_coeff, coeff_smul', map_mul]

/-- The formal additive group `Ĝₐ = Spf k⟦h⟧[[u]]` (undeformed, `Δ u = u ⊗ 1 + 1 ⊗ u`): its
algebra of functions `k⟦h⟧[[u]]` is a QFSH algebra with formal basis `uⁿ` and classical limit
`B/hB = k[[u]]`.
Catalogue: qt-def-quantized-formal-series-hopf-algebra. -/
def formalAdditiveQFSH : QFSHAlgebra k (PowerSeries 𝕜) Idx where
  coord := gaCoord
  comul := gaComul
  counit := gaCounit
  antipode := gaAntipode
  continuous_mul := ⟨gaMul, isCoordContinuous_of_vanish _ fun c =>
      ⟨(antidiagonal c.down).image fun p => (⟨p.1⟩, ⟨p.2⟩), fun x hx => by
        rw [gaMul_apply]
        exact sum_eq_zero fun p hp => hx _ (mem_image_of_mem _ hp)⟩,
    fun a b => by funext n; simp [coeff_mul, PowerSeries.outerProduct]⟩
  continuous_comul := isCoordContinuous_of_vanish _ fun c =>
    ⟨{⟨c.1.down + c.2.down⟩}, fun x hx => by simp [hx]⟩
  continuous_counit := isCoordContinuous_of_vanish _ fun _ =>
    ⟨{⟨0⟩}, fun x hx => by simp [hx]⟩
  continuous_antipode := isCoordContinuous_of_vanish _ fun c =>
    ⟨{c}, fun x hx => by simp [hx]⟩
  coassoc := ⟨gaComulLeft, gaComulRight,
    isCoordContinuous_of_vanish _ fun c =>
      ⟨{(⟨c.1.down + c.2.1.down⟩, c.2.2)}, fun x hx => by simp [hx]⟩,
    isCoordContinuous_of_vanish _ fun c =>
      ⟨{(c.1, ⟨c.2.1.down + c.2.2.down⟩)}, fun x hx => by simp [hx]⟩,
    fun a b => by funext q; simp [PowerSeries.outerProduct, mul_assoc],
    fun a b => by funext q; simp [PowerSeries.outerProduct]; ring,
    LinearMap.ext fun f => by
      funext q
      simp only [LinearMap.comp_apply, gaComulLeft_apply, gaComulRight_apply, gaComul_apply]
      rw [← mul_assoc, ← mul_assoc, ← add_assoc]
      exact_mod_cast congrArg (· * coeff (q.1.down + q.2.1.down + q.2.2.down) f)
        (congrArg (Nat.cast : ℕ → 𝕜) (choose_mul_choose q.1.down q.2.1.down q.2.2.down))⟩
  comul_mul := ⟨gaMulTwo,
    fun t => isCoordContinuous_of_vanish _ fun c =>
      ⟨(antidiagonal c.1.down ×ˢ antidiagonal c.2.down).image fun p => (⟨p.1.2⟩, ⟨p.2.2⟩),
        fun x hx => by
          rw [gaMulTwo_apply]
          exact sum_eq_zero fun p hp => by rw [hx _ (mem_image_of_mem _ hp), mul_zero]⟩,
    fun t => isCoordContinuous_of_vanish _ fun c =>
      ⟨(antidiagonal c.1.down ×ˢ antidiagonal c.2.down).image fun p => (⟨p.1.1⟩, ⟨p.2.1⟩),
        fun x hx => by
          rw [LinearMap.flip_apply, gaMulTwo_apply]
          exact sum_eq_zero fun p hp => by rw [hx _ (mem_image_of_mem _ hp), zero_mul]⟩,
    fun a b c d => by
      funext q
      simp only [gaMulTwo_apply, PowerSeries.outerProduct, gaCoord_apply, coeff_mul,
        sum_mul_sum, ← sum_product']
      exact sum_congr rfl fun _ _ => by ring,
    fun a b => by funext q; exact gaComul_mul a b q.1.down q.2.down⟩
  comul_one := by
    funext q
    simp only [gaComul_apply, coeff_one, PowerSeries.outerProduct, gaCoord_apply]
    split_ifs <;> simp_all
  counit_comul := ⟨gaCounitLeft, gaCounitRight,
    isCoordContinuous_of_vanish _ fun c => ⟨{(⟨0⟩, c)}, fun x hx => by simp [gaCounitLeft, hx]⟩,
    isCoordContinuous_of_vanish _ fun c => ⟨{(c, ⟨0⟩)}, fun x hx => by simp [gaCounitRight, hx]⟩,
    fun a b => by funext n; simp [gaCounitLeft, PowerSeries.outerProduct],
    fun a b => by funext n; simp [gaCounitRight, PowerSeries.outerProduct, mul_comm],
    fun a => ⟨by funext n; simp [gaCounitLeft], by funext n; simp [gaCounitRight]⟩⟩
  antipode_comul := ⟨gaAntipodeLeft, gaAntipodeRight,
    isCoordContinuous_of_vanish _ fun c =>
      ⟨(antidiagonal c.down).image fun p => (⟨p.1⟩, ⟨p.2⟩), fun x hx => by
        rw [gaAntipodeLeft_apply]
        exact sum_eq_zero fun p hp => by rw [hx _ (mem_image_of_mem _ hp), mul_zero]⟩,
    isCoordContinuous_of_vanish _ fun c =>
      ⟨(antidiagonal c.down).image fun p => (⟨p.1⟩, ⟨p.2⟩), fun x hx => by
        rw [gaAntipodeRight_apply]
        exact sum_eq_zero fun p hp => by rw [hx _ (mem_image_of_mem _ hp), mul_zero]⟩,
    fun a b => by
      funext n
      simp [gaAntipodeLeft, PowerSeries.outerProduct, coeff_mul, mul_assoc],
    fun a b => by
      funext n
      simp [gaAntipodeRight, PowerSeries.outerProduct, coeff_mul, mul_left_comm],
    fun a => ⟨by
      funext n
      simp only [gaAntipodeLeft_apply, gaComul_apply, gaCoord_apply, gaCounit_apply,
        coeffAlgebra_algebraMap]
      exact antipodeLeft_comul a n.down, by
      funext n
      simp only [gaAntipodeRight_apply, gaComul_apply, gaCoord_apply, gaCounit_apply,
        coeffAlgebra_algebraMap]
      exact antipodeRight_comul a n.down⟩⟩
  classicalLimit := ⟨Unit, (gaLimit : PowerSeries 𝕜 →+* MvPowerSeries Unit k), gaLimit_surjective,
    gaLimit_eq_zero, gaLimit_smul,
    fun d => ⟨{⟨d ()⟩}, fun b hb => by
      rw [mvCoeff_eq, gaLimit_coeff]
      exact X_dvd_iff.mp (hb _ (mem_singleton_self _))⟩,
    fun j => ⟨{Finsupp.single () j.down}, fun b hb => X_dvd_iff.mpr (by
      have h := hb _ (mem_singleton_self _)
      rwa [mvCoeff_eq, gaLimit_coeff, Finsupp.single_eq_same] at h)⟩⟩

/-- The formal additive group `Ĝₐ` over `k⟦h⟧` as an h-formal group: its functions are the QFSH
algebra `k⟦h⟧[[u]]` (`formalAdditiveQFSH`).
Catalogue: qt-def-h-formal-group. -/
def formalAdditiveGroup : HFormalGroup.{u, u} k where
  Functions := PowerSeries 𝕜
  algebra := coeffAlgebra
  Index := Idx
  qfsh := formalAdditiveQFSH

section Dual

attribute [local instance 10] QuantizedBasicSanity.seriesAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

local notation "𝕌" => UniversalEnvelopingAlgebra k k
local notation "𝔸" => PowerSeries (UniversalEnvelopingAlgebra k k)

/-- The generator `x = ι(1)` of `U(k) ≅ k[x]`. -/
abbrev gen : 𝕌 := UniversalEnvelopingAlgebra.ι k (1 : k)

lemma ueaBasis_apply (n : Idx) :
    (QuantizedBasicSanity.ueaBasis (k := k)) n = gen ^ n.down := by
  simp [QuantizedBasicSanity.ueaBasis, QuantizedBasicSanity.polyEquivUEA, Polynomial.aeval_monomial]

lemma comul_gen : Coalgebra.comul (R := k) (gen : 𝕌) = gen ⊗ₜ 1 + 1 ⊗ₜ gen :=
  UniversalEnvelopingAlgebra.lift_ι_apply k (UniversalEnvelopingAlgebra.primitiveLieHom k k) 1

lemma counit_gen : Coalgebra.counit (R := k) (gen : 𝕌) = 0 :=
  UniversalEnvelopingAlgebra.lift_ι_apply k 0 1

lemma comul_gen_pow (N : ℕ) : Coalgebra.comul (R := k) ((gen : 𝕌) ^ N) =
    ∑ m ∈ range (N + 1), N.choose m • ((gen ^ m) ⊗ₜ[k] (gen ^ (N - m))) := by
  rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply, comul_gen,
    (show Commute ((gen : 𝕌) ⊗ₜ[k] (1 : 𝕌)) (1 ⊗ₜ gen) by
      simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]).add_pow]
  exact sum_congr rfl fun m _ => by
      rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
        Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, mul_one, one_mul]
      exact (nsmul_eq_mul' _ _).symm

lemma counit_gen_pow (n : ℕ) :
    Coalgebra.counit (R := k) ((gen : 𝕌) ^ n) = if n = 0 then 1 else 0 := by
  rw [← Bialgebra.counitAlgHom_apply, map_pow, Bialgebra.counitAlgHom_apply, counit_gen]
  cases n <;> simp

lemma coeff_series_smul (c : 𝕜) (a : 𝔸) (m : ℕ) :
    coeff m (c • a) = ∑ q ∈ antidiagonal m, coeff q.1 c • coeff q.2 a := by
  rw [QuantizedBasicSanity.series_smul, coeff_mul]
  simp [coeff_map, Algebra.smul_def]

/-- The pairing of `U(k)` with a coordinate vector `v`: `xⁿ ↦ vₙ`. -/
def pairU (v : Idx → 𝕜) : 𝕌 →ₗ[k] 𝕜 := (QuantizedBasicSanity.ueaBasis (k := k)).constr k v

lemma pairU_gen_pow (v : Idx → 𝕜) (n : ℕ) : pairU v ((gen : 𝕌) ^ n) = v ⟨n⟩ := by
  rw [pairU, ← ueaBasis_apply ⟨n⟩, Module.Basis.constr_basis]

/-- Its `k⟦h⟧`-linear extension to `A = U(k)⟦h⟧`: `Σ aⱼ hʲ ↦ Σ ⟨v, aⱼ⟩ hʲ`. -/
def pairS (v : Idx → 𝕜) : 𝔸 →ₗ[𝕜] 𝕜 where
  toFun a := PowerSeries.mk fun N => ∑ p ∈ antidiagonal N, coeff p.1 (pairU v (coeff p.2 a))
  map_add' a b := by ext N; simp [sum_add_distrib]
  map_smul' c a := by
    ext N
    simp only [coeff_mk, coeff_series_smul, map_sum, map_smul, RingHom.id_apply, smul_eq_mul,
      coeff_mul, mul_sum]
    exact sum_antidiagonal_three N fun i j l => coeff i c * coeff j (pairU v (coeff l a))

lemma pairS_C (v : Idx → 𝕜) (x : 𝕌) : pairS v (C x) = pairU v x := by
  ext N
  simp only [pairS, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]
  rw [sum_eq_single_of_mem (N, 0) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hp hne
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have hj : j ≠ 0 := by rintro rfl; exact hne (by simp_all)
    simp [coeff_C, hj]

lemma dual_ext {F G : 𝔸 →ₗ[𝕜] 𝕜} (h : ∀ n : ℕ, F (C ((gen : 𝕌) ^ n)) = G (C (gen ^ n))) :
    F = G := by
  refine QuantizedBasicSanity.series_ext fun x => ?_
  rw [← (QuantizedBasicSanity.ueaBasis (k := k)).linearCombination_repr x,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← QuantizedBasicSanity.C_smul_C, map_smul, map_smul, ueaBasis_apply, h]

/-- `v ↦ ⟨v, ·⟩`, a `k⟦h⟧`-linear map into `A*`. -/
def pairSLin : (Idx → 𝕜) →ₗ[𝕜] Module.Dual 𝕜 𝔸 where
  toFun := pairS
  map_add' v w := dual_ext fun n => by
    rw [LinearMap.add_apply, pairS_C, pairS_C, pairS_C, pairU_gen_pow, pairU_gen_pow,
      pairU_gen_pow]
    rfl
  map_smul' c v := dual_ext fun n => by
    rw [LinearMap.smul_apply, pairS_C, pairS_C, pairU_gen_pow, pairU_gen_pow]
    rfl

@[simp] lemma pairSLin_apply (v : Idx → 𝕜) (a : 𝔸) : pairSLin v a = pairS v a := rfl

/-- The divided-power weights `vₙ ↦ n! vₙ`. -/
def wt : (Idx → 𝕜) →ₗ[𝕜] (Idx → 𝕜) :=
  LinearMap.pi fun i => ((i.down.factorial : ℕ) : 𝕜) • LinearMap.proj i

@[simp] lemma wt_apply (v : Idx → 𝕜) (i : Idx) : wt v i = (i.down.factorial : 𝕜) * v i := rfl

/-- `b ↦ (xⁿ ↦ n! bₙ)`. -/
def toDualLin : PowerSeries 𝕜 →ₗ[𝕜] Module.Dual 𝕜 𝔸 :=
  pairSLin ∘ₗ wt ∘ₗ (gaCoord : PowerSeries 𝕜 ≃ₗ[𝕜] (Idx → 𝕜)).toLinearMap

lemma toDualLin_C_gen_pow (b : PowerSeries 𝕜) (n : ℕ) :
    toDualLin b (C ((gen : 𝕌) ^ n)) = (n.factorial : 𝕜) * coeff n b := by
  change pairS (wt (gaCoord b)) _ = _
  rw [pairS_C, pairU_gen_pow, wt_apply, gaCoord_apply]

variable [CharZero k]

/-- `A* → k⟦h⟧[[u]]`, `φ ↦ Σ φ(xⁿ)/n! uⁿ`. -/
def fromDual (φ : Module.Dual 𝕜 𝔸) : PowerSeries 𝕜 :=
  PowerSeries.mk fun n => (C ((n.factorial : k)⁻¹) : 𝕜) * φ (C ((gen : 𝕌) ^ n))

lemma C_inv_factorial_mul (n : ℕ) :
    (C ((n.factorial : k)⁻¹) : 𝕜) * (n.factorial : 𝕜) = 1 := by
  rw [← map_natCast (C (R := k)), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast
    n.factorial_ne_zero), map_one]

/-- `k⟦h⟧[[u]] ≅ A*`, `b ↦ (xⁿ ↦ n! bₙ)`. -/
def toDualEquiv : PowerSeries 𝕜 ≃ₗ[𝕜] Module.Dual 𝕜 𝔸 :=
  { toDualLin with
    invFun := fromDual
    left_inv := fun b => by
      refine PowerSeries.ext fun n => ?_
      change coeff n (fromDual (toDualLin b)) = _
      rw [fromDual, coeff_mk, toDualLin_C_gen_pow, ← mul_assoc, C_inv_factorial_mul, one_mul]
    right_inv := fun φ => dual_ext fun n => by
      change toDualLin (fromDual φ) _ = _
      rw [toDualLin_C_gen_pow, fromDual, coeff_mk, ← mul_assoc, mul_comm (n.factorial : 𝕜),
        C_inv_factorial_mul, one_mul] }

lemma toDualEquiv_C (b : PowerSeries 𝕜) (x : 𝕌) :
    toDualEquiv b (C x) = pairU (wt (gaCoord b)) x := pairS_C _ x

lemma toDualEquiv_C_gen_pow (b : PowerSeries 𝕜) (n : ℕ) :
    toDualEquiv b (C ((gen : 𝕌) ^ n)) = (n.factorial : 𝕜) * coeff n b :=
  toDualLin_C_gen_pow b n

omit [CharZero k] in
lemma coeff_shift (a : 𝔸) (j : ℕ) : coeff j (PowerSeries.mk fun p => coeff (p + 1) a) =
    coeff (j + 1) a := coeff_mk _ _

omit [CharZero k] in
/-- A `k⟦h⟧`-linear `F : A → k⟦h⟧` is determined mod `hⁿ` by the first `n` coefficients. -/
lemma dvd_sub_partial (F : 𝔸 →ₗ[𝕜] 𝕜) (n : ℕ) (a : 𝔸) :
    (X : 𝕜) ^ n ∣ F a - ∑ j ∈ range n, (X : 𝕜) ^ j * F (C (coeff j a)) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have e : F a = X * F (PowerSeries.mk fun p => coeff (p + 1) a) + F (C (coeff 0 a)) := by
      conv_lhs => rw [eq_X_mul_shift_add_const a]
      rw [← QuantizedBasicSanity.X_smul_series (k := k) (U := 𝕌), map_add, map_smul, smul_eq_mul,
        coeff_zero_eq_constantCoeff_apply]
    obtain ⟨c, hc⟩ := ih (PowerSeries.mk fun p => coeff (p + 1) a)
    simp only [coeff_shift] at hc
    refine ⟨c, ?_⟩
    rw [sum_range_succ', e, pow_succ', mul_assoc, ← hc]
    simp only [pow_succ', mul_assoc, ← mul_sum, pow_zero, one_mul]
    ring

/-- The pairing `A ⊗ A → k⟦h⟧`, `p ⊗ q ↦ ⟨b, p⟩⟨b', q⟩`. -/
def pairTensor (b b' : PowerSeries 𝕜) : TensorProduct 𝕜 𝔸 𝔸 →ₗ[𝕜] 𝕜 :=
  TensorProduct.lift ((LinearMap.mul 𝕜 𝕜).compl₁₂ (toDualEquiv b) (toDualEquiv b'))

lemma pairTensor_tmul (b b' : PowerSeries 𝕜) (p q : 𝔸) :
    pairTensor b b' (p ⊗ₜ q) = toDualEquiv b p * toDualEquiv b' q := rfl

/-- The convolution dual to `Δ` is the product of `k⟦h⟧[[u]]`: on `U(k)`,
`Σ ⟨b, x₁⟩⟨b', x₂⟩ = ⟨bb', x⟩`. -/
lemma pairTensor_comul (b b' : PowerSeries 𝕜) (x : 𝕌) :
    pairTensor b b' (QuantizedBasicSanity.constTensor (Coalgebra.comul (R := k) x)) =
      toDualEquiv (b * b') (C x) := by
  let Λ : 𝕌 →ₗ[k] 𝕜 :=
    { toFun := fun x => pairTensor b b'
        (QuantizedBasicSanity.constTensor (Coalgebra.comul (R := k) x))
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun r x => by
        rw [map_smul, QuantizedBasicSanity.constTensor_smul, map_smul, RingHom.id_apply,
          smul_eq_mul, PowerSeries.smul_eq_C_mul] }
  have hΛ : Λ = pairU (wt (gaCoord (b * b'))) := by
    refine (QuantizedBasicSanity.ueaBasis (k := k)).ext fun i => ?_
    obtain ⟨N⟩ := i
    rw [ueaBasis_apply]
    change pairTensor b b' (QuantizedBasicSanity.constTensor
      (Coalgebra.comul (R := k) ((gen : 𝕌) ^ N))) = pairU _ (gen ^ N)
    rw [comul_gen_pow, map_sum, map_sum, pairU_gen_pow, wt_apply, gaCoord_apply]
    change _ = (N.factorial : 𝕜) * coeff N (b * b')
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hm : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [map_nsmul, map_nsmul, QuantizedBasicSanity.constTensor_tmul, pairTensor_tmul,
      toDualEquiv_C_gen_pow, toDualEquiv_C_gen_pow, nsmul_eq_mul]
    have h := congrArg (Nat.cast : ℕ → 𝕜) (Nat.choose_mul_factorial_mul_factorial hm)
    push_cast at h
    linear_combination (coeff m b * coeff (N - m) b') * h
  rw [toDualEquiv_C, ← hΛ]
  rfl

/-- The unit of `Spec(A*)` is the counit of `A`. -/
lemma toDualEquiv_one : toDualEquiv (1 : PowerSeries 𝕜) =
    (QuantizedBasicSanity.ueaSelfHopf (k := k)).counit.toLinearMap := dual_ext fun n => by
  rw [toDualEquiv_C_gen_pow, AlgHom.toLinearMap_apply]
  change _ = QuantizedBasicSanity.seriesCounit k 𝕌 (C (gen ^ n))
  rw [QuantizedBasicSanity.seriesCounit_C, counit_gen_pow]
  cases n <;> simp

/-- The product of `Spec(A*)` is dual to `Δ`, mod `hⁿ` on every representative of `Δ(a)`. -/
lemma toDualEquiv_mul (b b' : PowerSeries 𝕜) (a : 𝔸) (n : ℕ) (l : List (𝔸 × 𝔸))
    (h : AdicCompletion.eval (Ideal.span {(X : 𝕜)}) _ n
        ((QuantizedBasicSanity.ueaSelfHopf (k := k)).comul a) =
      Submodule.Quotient.mk (l.map fun p => p.1 ⊗ₜ[𝕜] p.2).sum) :
    (X : 𝕜) ^ n ∣ toDualEquiv (b * b') a -
      (l.map fun p => toDualEquiv b p.1 * toDualEquiv b' p.2).sum := by
  have h' : (Submodule.Quotient.mk (QuantizedBasicSanity.partialComul k 𝕌 n a) :
      _ ⧸ (Ideal.span {(X : 𝕜)} ^ n • ⊤ : Submodule 𝕜 (TensorProduct 𝕜 𝔸 𝔸))) =
      Submodule.Quotient.mk (l.map fun p => p.1 ⊗ₜ[𝕜] p.2).sum := h
  obtain ⟨y, hy⟩ := (QuantizedBasicSanity.mem_pow_smul_top n _).mp
    ((Submodule.Quotient.eq _).mp h')
  have hl : (l.map fun p => toDualEquiv b p.1 * toDualEquiv b' p.2).sum =
      pairTensor b b' (l.map fun p => p.1 ⊗ₜ[𝕜] p.2).sum := by
    rw [map_list_sum, List.map_map]
    rfl
  have hp : pairTensor b b' (QuantizedBasicSanity.partialComul k 𝕌 n a) =
      ∑ j ∈ range n, (X : 𝕜) ^ j * toDualEquiv (b * b') (C (coeff j a)) := by
    simp only [QuantizedBasicSanity.partialComul, map_sum, map_smul, smul_eq_mul,
      pairTensor_comul]
  have e : toDualEquiv (b * b') a - pairTensor b b' (l.map fun p => p.1 ⊗ₜ[𝕜] p.2).sum =
      (toDualEquiv (b * b') a - pairTensor b b' (QuantizedBasicSanity.partialComul k 𝕌 n a)) +
        X ^ n * pairTensor b b' y := by
    have hX : (X : 𝕜) ^ n * pairTensor b b' y = pairTensor b b' ((X : 𝕜) ^ n • y) := by
      rw [map_smul, smul_eq_mul]
    rw [hX, ← hy, map_sub]
    ring
  rw [hl, e, hp]
  exact dvd_add (dvd_sub_partial _ n a) (dvd_mul_right _ _)

/-- The first `n` coefficients of `a` are supported on these basis vectors `xⁱ`. -/
def suppN (a : 𝔸) (n : ℕ) : Finset Idx :=
  (range n).biUnion fun m => ((QuantizedBasicSanity.ueaBasis (k := k)).repr (coeff m a)).support

omit [CharZero k] in
lemma pairS_dvd (v : Idx → 𝕜) (a : 𝔸) (n : ℕ) (h : ∀ i ∈ suppN a n, (X : 𝕜) ^ n ∣ v i) :
    (X : 𝕜) ^ n ∣ pairS v a := by
  rw [X_pow_dvd_iff]
  intro N hN
  simp only [pairS, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]
  refine sum_eq_zero fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [pairU, Module.Basis.constr_apply, Finsupp.sum, map_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [PowerSeries.coeff_smul]
  have := h i (mem_biUnion.mpr ⟨p.2, mem_range.mpr (by omega), hi⟩)
  rw [X_pow_dvd_iff.mp this p.1 (by omega), smul_zero]

/-- `t ↦ (i ↦ ⟨t(i, ·), a'⟩)`. -/
def innerVec (a' : 𝔸) : (Idx × Idx → 𝕜) →ₗ[𝕜] (Idx → 𝕜) :=
  LinearMap.pi fun i => pairSLin.flip a' ∘ₗ wt ∘ₗ LinearMap.funLeft 𝕜 𝕜 (fun i' => (i, i'))

/-- The pairing `⟨t, a ⊗ a'⟩` of `k⟦h⟧^{J × J} = B ⊗̂ B` with `a ⊗ a'`. -/
def pairTwo (a a' : 𝔸) : (Idx × Idx → 𝕜) →ₗ[𝕜] 𝕜 :=
  pairSLin.flip a ∘ₗ wt ∘ₗ innerVec a'

omit [CharZero k] in
lemma pairTwo_apply (a a' : 𝔸) (t : Idx × Idx → 𝕜) :
    pairTwo a a' t = pairS (wt fun i => pairS (wt fun i' => t (i, i')) a') a := rfl

omit [CharZero k] in
lemma isCoordContinuous_pairTwo (a a' : 𝔸) :
    IsCoordContinuous (LinearMap.pi fun _ : Unit => pairTwo a a') := by
  intro _ n
  refine ⟨suppN a n ×ˢ suppN a' n, fun t ht => ?_⟩
  rw [LinearMap.pi_apply, pairTwo_apply]
  refine pairS_dvd _ _ _ fun i hi => ?_
  rw [wt_apply]
  refine Dvd.dvd.mul_left (pairS_dvd _ _ _ fun i' hi' => ?_) _
  rw [wt_apply]
  exact (ht _ (mem_product.mpr ⟨hi, hi'⟩)).mul_left _

lemma pairTwo_outer (a a' : 𝔸) (b b' : PowerSeries 𝕜) :
    pairTwo a a' (PowerSeries.outerProduct (gaCoord b) (gaCoord b')) =
      toDualEquiv b a * toDualEquiv b' a' := by
  have hin : innerVec a' (PowerSeries.outerProduct (gaCoord b) (gaCoord b')) =
      toDualEquiv b' a' • gaCoord b := by
    funext i
    change pairSLin (wt (gaCoord b i • gaCoord b')) a' = _
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul,
      mul_comm]
    rfl
  change pairSLin (wt (innerVec a' _)) a = _
  rw [hin, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- The coproduct of `Spec(A*)` is dual to the product of `A`. -/
lemma pairTwo_comul (a a' : 𝔸) (b : PowerSeries 𝕜) :
    pairTwo a a' (gaComul b) = toDualEquiv b (a * a') := by
  have key : pairSLin (wt (innerVec a' (gaComul b))) =
      toDualEquiv b ∘ₗ LinearMap.mulRight 𝕜 a' := by
    refine dual_ext fun i => ?_
    rw [pairSLin_apply, pairS_C, pairU_gen_pow, wt_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply]
    have key' : (i.factorial : 𝕜) • pairSLin (wt fun i' => gaComul b ((⟨i⟩ : ULift.{u} ℕ), i')) =
        toDualEquiv b ∘ₗ LinearMap.mulLeft 𝕜 (C ((gen : 𝕌) ^ i)) := by
      refine dual_ext fun j => ?_
      rw [LinearMap.smul_apply, pairSLin_apply, pairS_C, pairU_gen_pow, wt_apply,
        gaComul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← map_mul, ← pow_add,
        toDualEquiv_C_gen_pow, smul_eq_mul]
      change (i.factorial : 𝕜) * ((j.factorial : 𝕜) * ((((i + j).choose i : ℕ) : 𝕜) *
        coeff (i + j) b)) = _
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
      rw [Nat.add_sub_cancel_left] at h
      replace h := congrArg (Nat.cast : ℕ → 𝕜) h
      push_cast at h
      linear_combination coeff (i + j) b * h
    exact LinearMap.congr_fun key' a'
  exact LinearMap.congr_fun key a

/-- `Spec(A*)` for the undeformed QUE algebra `A = U(k)⟦h⟧ ≅ k[x]⟦h⟧` of the one-dimensional Lie
algebra `k` (characteristic zero): the formal additive group `Ĝₐ`, its functions `k⟦h⟧[[u]]`
identified with `A*` by `⟨uⁿ, xᵐ⟩ = n! δₙₘ`.
Catalogue: qt-def-quantized-formal-sl-n. -/
def formalAdditiveDual_prepWitness :
    (QuantizedBasicSanity.ueaSelfHopf (k := k)).DualFormalGroup where
  toHFormalGroup := formalAdditiveGroup
  toDual := toDualEquiv
  toDual_one := toDualEquiv_one
  toDual_mul := toDualEquiv_mul
  toDual_comul a a' := ⟨LinearMap.pi fun _ => pairTwo a a', isCoordContinuous_pairTwo a a',
    fun b b' => funext fun _ => pairTwo_outer a a' b b',
    fun b => funext fun _ => pairTwo_comul a a' b⟩

end Dual

end GaDual

section GaDualRat

attribute [local instance 10] seriesAlgebra

/-- `Spec(A*)` for `A = U(ℚ)⟦h⟧ ≅ ℚ[x]⟦h⟧` (`Δ x = x ⊗ 1 + 1 ⊗ x`): the formal additive group
`Ĝₐ` over `ℚ⟦h⟧`, with `A* = ℚ⟦h⟧[[u]]` through `⟨uⁿ, xᵐ⟩ = n! δₙₘ`; its functions are the
QFSH algebra `ℚ⟦h⟧[[u]]` of infinite formal rank.
Catalogue: qt-def-quantized-formal-sl-n. -/
def formalAdditiveDualRat_prepWitness : (ueaSelfHopf (k := ℚ)).DualFormalGroup :=
  GaDual.formalAdditiveDual_prepWitness

end GaDualRat

end QuantizedBasicSanity

namespace QuantizedBasicSanity

variable {k : Type u} [Field k]

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}

section GaRat

/-- The QFSH algebra `ℚ⟦h⟧[[u]]` of the formal additive group `Ĝₐ` over `ℚ⟦h⟧` (coefficientwise
`ℚ⟦h⟧`-action `GaDual.coeffAlgebra`): formal basis `uⁿ` indexed by `ℕ`, classical limit `ℚ[[u]]`.
The closed instance at `k = ℚ` of `GaDual.formalAdditiveQFSH`. Nondegenerate: its index set is
infinite, unlike the one-point basis of the degenerate `trivialQFSH`.
Catalogue: qt-def-quantized-formal-series-hopf-algebra. -/
def formalAdditiveQFSHRat_prepWitness :
    @QFSHAlgebra ℚ _ (PowerSeries (PowerSeries ℚ)) _ GaDual.coeffAlgebra GaDual.Idx :=
  GaDual.formalAdditiveQFSH

/-- The formal additive group `Ĝₐ` over `ℚ⟦h⟧` as an h-formal group, functions the QFSH algebra
`ℚ⟦h⟧[[u]]` (`formalAdditiveQFSHRat_prepWitness`). The closed instance at `k = ℚ` of
`GaDual.formalAdditiveGroup`. Nondegenerate: infinite formal basis, unlike the one-point group
`trivialHFormalGroup`.
Catalogue: qt-def-h-formal-group. -/
def formalAdditiveGroupRat_prepWitness : HFormalGroup.{0, 0} ℚ :=
  GaDual.formalAdditiveGroup

end GaRat

/-- The shift `x ↦ (xᵢ₊₁)ᵢ` of `k⟦h⟧^ℕ` is continuous for the product topology (each output
coordinate reads one input coordinate): rules out `IsCoordContinuous` being always `False`, on an
infinite index set.
Catalogue: qt-def-quantized-formal-series-hopf-algebra. -/
theorem isCoordContinuous_funLeft_succ :
    PowerSeries.IsCoordContinuous
      (LinearMap.funLeft (PowerSeries k) (PowerSeries k) Nat.succ) :=
  fun c _ => ⟨{c + 1}, fun _ hx => hx _ (Finset.mem_singleton_self _)⟩

/-- A linear map `k⟦h⟧^ℕ → k⟦h⟧` taking every basis vector `eᵢ` to a unit mod `h` is not
continuous (its value mod `h` depends on infinitely many coordinates): rules out
`IsCoordContinuous` being always `True`, for inputs satisfying this hypothesis. No input
satisfying the hypothesis is constructed here.
Catalogue: qt-def-quantized-formal-series-hopf-algebra. -/
theorem not_isCoordContinuous_of_not_X_dvd
    (f : (ℕ → PowerSeries k) →ₗ[PowerSeries k] (Unit → PowerSeries k))
    (hf : ∀ i, ¬ (X : PowerSeries k) ∣ f (Pi.single i 1) ()) : ¬ IsCoordContinuous f := by
  intro h
  obtain ⟨s, hs⟩ := h () 1
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset s
  refine hf i ?_
  have := hs (Pi.single i 1) fun j hj => by
    rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi)]
    exact dvd_zero _
  rwa [pow_one] at this

/-- For the trivial `k⟦h⟧` (`ε = id`) every `δₙ`, `n ≥ 1`, vanishes, so every element lies in `A'`.
Catalogue: qt-def-que-dual. -/
theorem mem_drinfeldSubmodule_trivialHopf (a : PowerSeries k) :
    a ∈ (trivialHopf (k := k)).drinfeldSubmodule := by
  refine (Submodule.mem_iInf _).mpr fun n => Submodule.mem_comap.mpr ?_
  rcases n with _ | n
  · rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  · have h0 : (LinearMap.id - Algebra.linearMap (PowerSeries k) (PowerSeries k) ∘ₗ
        (trivialHopf (k := k)).counit.toLinearMap) = 0 := by
      rw [trivialHopf_counit]; ext; simp
    have hmap : PiTensorProduct.map (fun _ : Fin (n + 1) => (LinearMap.id -
        Algebra.linearMap (PowerSeries k) (PowerSeries k) ∘ₗ
          (trivialHopf (k := k)).counit.toLinearMap)) = 0 := by
      rw [h0]
      ext
      simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
        LinearMap.zero_apply]
      exact (PiTensorProduct.tprod (PowerSeries k)).map_coord_zero (0 : Fin (n + 1)) rfl
    unfold TopologicalHopfAlgebra.reducedComul
    rw [hmap, LinearMap.comp_apply]
    unfold CompletedTensorProduct.map
    rw [AdicCompletion.map_zero]
    exact Submodule.zero_mem _

/-- Catalogue: qt-def-que-dual. -/
theorem drinfeldMaxIdeal_trivialHopf_test :
    (X : PowerSeries k) ∈ TopologicalHopfAlgebra.drinfeldMaxIdeal (trivialHopf (k := k)) ∧
      (1 : PowerSeries k) ∉ TopologicalHopfAlgebra.drinfeldMaxIdeal (trivialHopf (k := k)) := by
  refine ⟨⟨mem_drinfeldSubmodule_trivialHopf _, ?_⟩, fun h => not_X_dvd_one (k := k) ?_⟩
  · change (trivialHopf (k := k)).counit X ∈ 𝔥
    rw [trivialHopf_counit]
    exact Ideal.mem_span_singleton_self _
  · have h2 : (trivialHopf (k := k)).counit 1 ∈ 𝔥 := h.2
    rwa [map_one, Ideal.mem_span_singleton] at h2

/-- Mathlib's `Submodule.comap` of the kernel of `k⟦h⟧ → k` along the counit is the module's
`maximalIdeal`: `m = ε⁻¹(ker (k⟦h⟧ → k))`, the kernel of `B → B/hB → k`.
Catalogue: qt-con-mutually-inverse-que-qfsh-constructions. -/
theorem maximalIdeal_eq_comap_ker {B : Type*} [Ring B] [Algebra (PowerSeries k) B] {J : Type*}
    (𝓑 : QFSHAlgebra k B J) :
    𝓑.maximalIdeal = Submodule.comap 𝓑.counit.toLinearMap
      (RingHom.ker (constantCoeff : PowerSeries k →+* k)) := by
  ext b
  change 𝓑.counit b ∈ 𝔥 ↔ _
  rw [Submodule.mem_comap, RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]
  rfl

/-- The maximal ideal of `trivialQFSH` (`ε = id`) lies in `span {h}`. -/
lemma maximalIdeal_trivialQFSH_le :
    (trivialQFSH (k := k)).maximalIdeal ≤ Submodule.span _ {(X : PowerSeries k)} :=
  fun _ hb => hb

/-- For the trivial QFSH algebra `k⟦h⟧`, `h⁻ⁿ mⁿ = k⟦h⟧`: the rescaled span lands in
`k⟦h⟧ ⊂ k((h))` under `k((h)) ⊗ k⟦h⟧ ≅ k((h))`.
Catalogue: qt-con-mutually-inverse-que-qfsh-constructions. -/
theorem rid_mem_range_of_mem_rescaledSpan {y : LaurentSeries k ⊗[PowerSeries k] PowerSeries k}
    (hy : y ∈ (trivialQFSH (k := k)).rescaledSpan) :
    TensorProduct.rid (PowerSeries k) (LaurentSeries k) y ∈
      LinearMap.range (Algebra.linearMap (PowerSeries k) (LaurentSeries k)) := by
  revert y
  change (trivialQFSH (k := k)).rescaledSpan ≤ Submodule.comap
    (TensorProduct.rid (PowerSeries k) (LaurentSeries k)).toLinearMap (LinearMap.range _)
  refine iSup_le fun n => Submodule.map_le_iff_le_comap.mpr fun b hb => ?_
  obtain ⟨c, rfl⟩ :=
    Submodule.mem_span_singleton.mp (pow_le_span_X_pow _ maximalIdeal_trivialQFSH_le n hb)
  refine ⟨c, ?_⟩
  simp only [TensorProduct.mk_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
    Algebra.linearMap_apply]
  rw [smul_eq_mul, Algebra.smul_def, map_mul, mul_assoc, LaurentSeries.coe_algebraMap,
    HahnSeries.ofPowerSeries_X_pow, HahnSeries.single_mul_single, add_neg_cancel, mul_one,
    HahnSeries.single_zero_one, mul_one]

/-- The h-adic completion of `Σₙ h⁻ⁿ mⁿ` for the trivial QFSH algebra `k⟦h⟧` is nontrivial: the
class of `1 ⊗ 1` is nonzero (it is `1 ∈ k⟦h⟧`, not in `h k⟦h⟧`). Rules out the one-point
carrier as the value of `rescaledCompletion`.
Catalogue: qt-con-mutually-inverse-que-qfsh-constructions. -/
theorem nontrivial_rescaledCompletion_trivialQFSH :
    Nontrivial (QFSHAlgebra.rescaledCompletion (trivialQFSH (k := k))) := by
  refine ⟨⟨AdicCompletion.of _ _ ⟨_, single_zero_tmul_one_mem_rescaledSpan trivialQFSH⟩, 0,
    fun h => ?_⟩⟩
  have h1 := congrArg (AdicCompletion.eval _ _ 1) h
  rw [AdicCompletion.eval_of, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    pow_one] at h1
  let f := (TensorProduct.rid (PowerSeries k) (LaurentSeries k)).toLinearMap ∘ₗ
    (trivialQFSH (k := k)).rescaledSpan.subtype
  have h2 := Submodule.mem_map_of_mem (f := f) h1
  rw [Submodule.map_smul''] at h2
  have h3 : Submodule.map f ⊤ ≤ LinearMap.range (Algebra.linearMap _ (LaurentSeries k)) :=
    Submodule.map_le_iff_le_comap.mpr fun y _ => rid_mem_range_of_mem_rescaledSpan y.2
  have h4 := Submodule.smul_mono le_rfl h3 h2
  rw [LinearMap.range_eq_map, ← Submodule.map_smul'', Ideal.smul_eq_mul, Ideal.mul_top] at h4
  obtain ⟨c, hc, hc1⟩ := h4
  have : c = 1 := HahnSeries.ofPowerSeries_injective (by
    rw [← LaurentSeries.coe_algebraMap, map_one]
    simpa [f] using hc1)
  exact not_X_dvd_one (Ideal.mem_span_singleton.mp (this ▸ hc))

end QuantizedBasicSanity
