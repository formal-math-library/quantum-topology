import Canon.Lemmas.ComplementaryLemmas.Soergel.PerverseFiltration
import Canon.RepresentationTheory.Soergel.HodgeTheory.BottSamelson
import Canon.RepresentationTheory.Soergel.Hodge.Sanity
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

universe u₁ u₂

open Module CategoryTheory Limits
open scoped TensorProduct

namespace RingHom

variable {A B : Type*} [Ring A] [Ring B] (f : A →+* B)

/-- `ₐB_B` for `id : ℤ/2 → ℤ/2` has `2` elements (it is `B`, not a larger module).
Catalogue: rt-con-bimodules-b-b-b-ring-homomorphism. -/
theorem leftBimod_card : Nat.card (RingHom.id (ZMod 2)).LeftBimod = 2 := Nat.card_zmod 2

/-- Characterisation: in `ₐB_B`, `a · 1 = f(a)`.
Catalogue: rt-con-bimodules-b-b-b-ring-homomorphism. -/
theorem leftBimod_smul_one (a : A) :
    a • (show f.LeftBimod from (1 : B)) = show f.LeftBimod from f a := mul_one (f a)

/-- `ᵦB_A` for `id : ℤ/2 → ℤ/2` has `2` elements.
Catalogue: rt-con-bimodules-b-b-b-ring-homomorphism. -/
theorem rightBimod_card : Nat.card (RingHom.id (ZMod 2)).RightBimod = 2 := Nat.card_zmod 2

/-- Characterisation: in `ᵦB_A`, `1 · a = f(a)`.
Catalogue: rt-con-bimodules-b-b-b-ring-homomorphism. -/
theorem rightBimod_op_smul_one (a : A) :
    MulOpposite.op a • (show f.RightBimod from (1 : B)) = show f.RightBimod from f a :=
  one_mul (f a)

end RingHom

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "ι" => SymmetricAlgebra.ι k (Dual k h)

omit [Module.Free k h] [Module.Finite k h] in
private theorem one_mem_range_pow_zero :
    (1 : 𝓡) ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ 0 := by
  rw [pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩

private theorem polyAction_simple_ι (s : B) (ξ : Dual k h) :
    P.polyAction cs (cs.simple s) (ι ξ) = ι ξ - ξ (P.coroot s) • ι (P.root s) := by
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  rw [← map_smul, ← map_sub]
  congr 1
  ext v
  simp only [LinearMap.dualMap_apply, preReflection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]

private theorem hw_one (s : B) : ∀ f ∈ P.invariantSubalgebra cs s, P.polyAction cs 1 f = f :=
  fun f _ ↦ polyAction_one_apply P cs f

private theorem hw_simple (s : B) :
    ∀ f ∈ P.invariantSubalgebra cs s, P.polyAction cs (cs.simple s) f = f := fun _ hf ↦ hf

private theorem toStandard_single (s : B) (w : W)
    (hw : ∀ f ∈ P.invariantSubalgebra cs s, P.polyAction cs w f = f) (g : 𝓡) :
    P.bottSamelsonToStandard cs s w hw (P.bottSamelsonSingle cs [s] 0 g) = g ∧
      P.bottSamelsonToStandard cs s w hw (P.bottSamelsonSingle cs [s] 1 g) =
        P.polyAction cs w g := by
  constructor
  · show PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin 2) 𝓡).compLinearMap
      ![LinearMap.id, (P.polyAction cs w).toLinearMap])
        (PiTensorProduct.tprod k (Pi.mulSingle 0 g)) = g
    simp [Fin.prod_univ_two, Pi.mulSingle_apply]
  · show PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin 2) 𝓡).compLinearMap
      ![LinearMap.id, (P.polyAction cs w).toLinearMap])
        (PiTensorProduct.tprod k (Pi.mulSingle 1 g)) = P.polyAction cs w g
    simp [Fin.prod_univ_two, Pi.mulSingle_apply]

/-- `1 ⊗ ⋯ ⊗ 1 ∈ B_i` has degree `-d`, `d = ℓ(i)` (each factor `B_{iⱼ}` shifted by `1`;
`B_∅ = R` has `1` in degree `0`).
Catalogue: rt-not-bott-samelson-type-product-bimodule-b-i-sequence-i. -/
theorem one_mem_bottSamelsonObj_grading (x : List B) :
    (fun _ ↦ 1 : (P.bottSamelsonObj cs x).Carrier) ∈
      (P.bottSamelsonObj cs x).grading (-(x.length : ℤ)) := by
  rw [BottSamelsonSum.grading, AddSubgroup.mem_pi]
  intro a _
  refine AddSubgroup.subset_closure
    ⟨1, 0, fun _ ↦ one_mem_range_pow_zero, by simp [bottSamelsonObj], ?_⟩
  exact (map_one (Ideal.Quotient.mk (P.bottSamelsonIdeal cs x))).symm

/-- Degenerate case: `B_∅ = R` lives in even degrees (`R = Sym(𝔥^*)`, `𝔥^*` in degree `2`, no
shift), so its odd pieces vanish.
Catalogue: rt-not-bott-samelson-type-product-bimodule-b-i-sequence-i. -/
theorem bottSamelsonObj_nil_grading_of_odd {i : ℤ} (hi : Odd i) :
    (P.bottSamelsonObj cs []).grading i = ⊥ := by
  refine eq_bot_iff.mpr fun y hy ↦ AddSubgroup.mem_bot.mpr (funext fun a ↦ ?_)
  have hy' : y a ∈ P.bottSamelsonGrading cs [] (i + 0) := (AddSubgroup.mem_pi _).mp hy a trivial
  have h0 : P.bottSamelsonGrading cs [] (i + 0) = ⊥ := by
    rw [bottSamelsonGrading, AddSubgroup.closure_eq_bot_iff]
    rintro _ ⟨f, n, -, hn, -⟩
    obtain ⟨j, rfl⟩ := hi
    simp only [List.length_nil, Nat.cast_zero, sub_zero, add_zero] at hn
    omega
  rw [h0] at hy'
  exact AddSubgroup.mem_bot.mp hy'

/-- `1 ⊗ 1 ∈ B_s = R ⊗_{R^s} R(1)` has degree `-1`.
Catalogue: rt-con-bimodule-b-s. -/
theorem one_mem_simpleBimodule_grading (s : B) :
    (fun _ ↦ 1 : (P.simpleBimodule cs s).Carrier) ∈ (P.simpleBimodule cs s).grading (-1) := by
  simpa using P.one_mem_bottSamelsonObj_grading cs [s]

/-- Exclusion: `B_s` has nothing in degree `0` (unlike `R`, and unlike `B_sB_s ∋ α_s ⊗ 1 ⊗ 1`).
Catalogue: rt-con-bimodule-b-s. -/
theorem simpleBimodule_grading_zero (s : B) : (P.simpleBimodule cs s).grading 0 = ⊥ := by
  refine eq_bot_iff.mpr fun y hy ↦ AddSubgroup.mem_bot.mpr (funext fun a ↦ ?_)
  have hy' : y a ∈ P.bottSamelsonGrading cs [s] (0 + 0) := (AddSubgroup.mem_pi _).mp hy a trivial
  have h0 : P.bottSamelsonGrading cs [s] (0 + 0) = ⊥ := by
    rw [bottSamelsonGrading, AddSubgroup.closure_eq_bot_iff]
    rintro _ ⟨f, n, -, hn, -⟩
    simp only [List.length_singleton, Nat.cast_one, add_zero] at hn
    omega
  rw [h0] at hy'
  exact AddSubgroup.mem_bot.mp hy'

/-- The multiplication `B_s → R` sends `c_id = 1 ⊗ 1` to `1`.
Catalogue: rt-con-two-short-exact-sequences-relating-b-s-r-r-s. -/
theorem bottSamelsonToStandard_one_cId (s : B) :
    P.bottSamelsonToStandard cs s 1 (hw_one P cs s) (P.bottSamelsonCId cs s) = (1 : 𝓡) := by
  show PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin 2) 𝓡).compLinearMap
    ![LinearMap.id, (P.polyAction cs 1).toLinearMap]) (PiTensorProduct.tprod k 1) = 1
  simp [Fin.prod_univ_two]

/-- `B_s → R_s`, `f ⊗ g ↦ f s(g)`, sends `1 ⊗ g` to `s(g)` (the twist is on the right).
Catalogue: rt-con-two-short-exact-sequences-relating-b-s-r-r-s. -/
theorem bottSamelsonToStandard_simple_single_one (s : B) (g : 𝓡) :
    P.bottSamelsonToStandard cs s (cs.simple s) (hw_simple P cs s)
      (P.bottSamelsonSingle cs [s] 1 g) = P.polyAction cs (cs.simple s) g := by
  show PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin 2) 𝓡).compLinearMap
    ![LinearMap.id, (P.polyAction cs (cs.simple s)).toLinearMap])
      (PiTensorProduct.tprod k (Pi.mulSingle 1 g)) = P.polyAction cs (cs.simple s) g
  simp [Fin.prod_univ_two, Pi.mulSingle_apply]

/-- Characterisation (the sequence (3.5) is a complex): `R_s(-1) → B_s → R(1)` is zero.
Catalogue: rt-con-two-short-exact-sequences-relating-b-s-r-r-s. -/
theorem toStandard_one_fromSimple (s : B) (δ : Dual k h) (hδ : δ (P.coroot s) = 1)
    (I : P.BottSamelsonInclusions cs s δ hδ) (m : 𝓡) :
    P.bottSamelsonToStandard cs s 1 (hw_one P cs s)
      (I.fromSimple m) = 0 := by
  have key : I.fromSimple m = (m ⊗ₜ[k] (1 : 𝓡)) • I.fromSimple (1 : 𝓡) :=
    (congrArg I.fromSimple (show m = m * P.polyAction cs (cs.simple s) 1 * 1 by
      rw [map_one, mul_one, mul_one])).trans
      (map_smul I.fromSimple (m ⊗ₜ[k] (1 : 𝓡))
        (@id (P.StandardBimodule cs (cs.simple s)) (1 : 𝓡)))
  have hz : P.bottSamelsonToStandard cs s 1 (hw_one P cs s)
      (P.bottSamelsonSingle cs [s] 0 (ι δ) - P.bottSamelsonSingle cs [s] 1 (ι δ)) = 0 := by
    rw [map_sub, (toStandard_single P cs s 1 _ _).1, (toStandard_single P cs s 1 _ _).2,
      polyAction_one_apply]
    exact sub_self (ι δ)
  rw [key, map_smul, I.fromSimple_one, hz, smul_zero]

/-- Characterisation (the sequence (3.4) is a complex): `R(-1) → B_s → R_s(1)` is zero, as
`s(s(δ)) = δ`.
Catalogue: rt-con-two-short-exact-sequences-relating-b-s-r-r-s. -/
theorem toStandard_simple_fromUnit (s : B) (δ : Dual k h) (hδ : δ (P.coroot s) = 1)
    (I : P.BottSamelsonInclusions cs s δ hδ) (m : 𝓡) :
    P.bottSamelsonToStandard cs s (cs.simple s) (hw_simple P cs s)
      (I.fromUnit m) = 0 := by
  have hss : P.polyAction cs (cs.simple s) (P.polyAction cs (cs.simple s) (ι δ)) = ι δ := by
    rw [polyAction_simple_ι, map_sub, map_smul, polyAction_simple_ι, polyAction_simple_ι,
      P.root_coroot]
    module
  have key : I.fromUnit m = (m ⊗ₜ[k] (1 : 𝓡)) • I.fromUnit (1 : 𝓡) :=
    (congrArg I.fromUnit (show m = m * P.polyAction cs 1 1 * 1 by
      rw [map_one, mul_one, mul_one])).trans
      (map_smul I.fromUnit (m ⊗ₜ[k] (1 : 𝓡)) (@id (P.StandardBimodule cs 1) (1 : 𝓡)))
  have hz : P.bottSamelsonToStandard cs s (cs.simple s) (hw_simple P cs s)
      (P.bottSamelsonSingle cs [s] 0 (ι δ) -
        P.bottSamelsonSingle cs [s] 1 (P.polyAction cs (cs.simple s) (ι δ))) = 0 := by
    rw [map_sub, (toStandard_single P cs s _ _ _).1, (toStandard_single P cs s _ _ _).2, hss]
    exact sub_self (ι δ)
  rw [key, map_smul, I.fromUnit_one, hz, smul_zero]

/-- `c_id = 1 ⊗ 1` has degree `-1`.
Catalogue: rt-def-elements-c-id-c-s-bs. -/
theorem bottSamelsonCId_mem_grading (s : B) :
    P.bottSamelsonCId cs s ∈ P.bottSamelsonGrading cs [s] (-1) := by
  refine AddSubgroup.subset_closure ⟨1, 0, fun _ ↦ one_mem_range_pow_zero, by simp, ?_⟩
  exact (map_one (Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s]))).symm

/-- The multiplication `B_s → R` sends `c_s = ½(α_s ⊗ 1 + 1 ⊗ α_s)` to `α_s`.
Catalogue: rt-def-elements-c-id-c-s-bs. -/
theorem bottSamelsonToStandard_one_cS [Invertible (2 : k)] (s : B) :
    P.bottSamelsonToStandard cs s 1 (hw_one P cs s) (P.bottSamelsonCS cs s) = ι (P.root s) := by
  have hc : (⅟2 : k) • ι (P.root s) + P.polyAction cs 1 ((⅟2 : k) • ι (P.root s)) =
      ι (P.root s) := by
    rw [polyAction_one_apply, ← add_smul, invOf_two_add_invOf_two, one_smul]
  rw [bottSamelsonCS, map_add, (toStandard_single P cs s _ _ _).1,
    (toStandard_single P cs s _ _ _).2]
  exact hc

/-- `B_s → R_s` kills `c_s` (`s(α_s) = -α_s`).
Catalogue: rt-def-elements-c-id-c-s-bs. -/
theorem bottSamelsonToStandard_simple_cS [Invertible (2 : k)] (s : B) :
    P.bottSamelsonToStandard cs s (cs.simple s) (hw_simple P cs s) (P.bottSamelsonCS cs s) =
      (0 : 𝓡) := by
  have hc : (⅟2 : k) • ι (P.root s) + P.polyAction cs (cs.simple s) ((⅟2 : k) • ι (P.root s)) =
      0 := by
    rw [map_smul, polyAction_simple_ι, P.root_coroot]
    module
  rw [bottSamelsonCS, map_add, (toStandard_single P cs s _ _ _).1,
    (toStandard_single P cs s _ _ _).2]
  exact hc

/-- Degenerate case: for `m_{st} = ∞` there is no longest element and `ρ_{s,t} = 1`.
Catalogue: rt-con-2m-bivalent-vertex-diagram-w0-s-t. -/
theorem dihedralRootProduct_of_eq_zero (s t : B) (hM : M t s = 0) :
    P.dihedralRootProduct cs s t = 1 := by
  simp [dihedralRootProduct, hM]

/-- `ρ_{s,s} = α_s` (`⟨s⟩` has the single positive root `α_s`).
Catalogue: rt-con-2m-bivalent-vertex-diagram-w0-s-t. -/
theorem dihedralRootProduct_self (s : B) : P.dihedralRootProduct cs s s = ι (P.root s) := by
  have hw : CoxeterSystem.braidWord M s s = [s] := by
    simp [CoxeterSystem.braidWord, CoxeterSystem.alternatingWord]
  simp [dihedralRootProduct, hw, polyAction_one_apply]

/-- For `m_{st} = 3` with Cartan entries `-1`, `ρ_{s,t} = α_s (α_s + α_t) α_t`, the
product of the three positive roots `α_s`, `s(α_t)`, `st(α_s)` of type `A₂`.
Catalogue: rt-con-2m-bivalent-vertex-diagram-w0-s-t. -/
theorem dihedralRootProduct_of_eq_three (s t : B) (hM : M t s = 3)
    (hst : P.root t (P.coroot s) = -1) (hts : P.root s (P.coroot t) = -1) :
    P.dihedralRootProduct cs s t = ι (P.root s) * (ι (P.root s) + ι (P.root t)) * ι (P.root t) := by
  have hw : (CoxeterSystem.braidWord M t s).reverse = [s, t, s] := by
    simp [CoxeterSystem.braidWord, hM, CoxeterSystem.alternatingWord]
  have h1 : P.polyAction cs (cs.simple s) (ι (P.root t)) = ι (P.root s) + ι (P.root t) := by
    rw [polyAction_simple_ι, hst]; module
  have h2 : P.polyAction cs (cs.simple s * cs.simple t) (ι (P.root s)) = ι (P.root t) := by
    rw [polyAction_mul_apply, polyAction_simple_ι, hts, map_sub, map_smul, polyAction_simple_ι,
      polyAction_simple_ι, P.root_coroot, hst]
    module
  rw [dihedralRootProduct]
  simp only [hw]
  simp [Finset.prod_range_succ, CoxeterSystem.wordProd_cons, polyAction_one_apply, h1, h2]

/-- A dot `B_s → R` is a birdcage of length `1`.
Catalogue: rt-not-length-birdcage. -/
theorem birdcageLength_dot [DecidableEq B] (s : B) :
    P.birdcageLength cs s (P.bottSamelsonToStandard cs s 1 (hw_one P cs s)) = 1 := by
  simp [birdcageLength]

/-- Characterisation: a map out of `B_t`, `t ≠ s`, contains no copy of `B_s`.
Catalogue: rt-not-length-birdcage. -/
theorem birdcageLength_dot_of_ne [DecidableEq B] (s t : B) (hst : t ≠ s) :
    P.birdcageLength cs s (P.bottSamelsonToStandard cs t 1 (hw_one P cs t)) = 0 := by
  simp [birdcageLength, hst]

/-- Non-instance: the zero bimodule is no `B_x` (indecomposables are nonzero).
Catalogue: rt-def-indecomposable-soergel-bimodule. -/
theorem not_isIndecomposableSoergel_zero (x : W) :
    ¬ P.IsIndecomposableSoergel cs x (ModuleCat.of (𝓡 ⊗[k] 𝓡) PUnit) :=
  fun H ↦ H.indecomposable.1 (ModuleCat.isZero_of_subsingleton _)

/-- Non-instance: `R = BS(∅)` is not `B_s` (it is a summand of a Bott–Samelson bimodule of an
expression shorter than `ℓ(s) = 1`).
Catalogue: rt-def-indecomposable-soergel-bimodule. -/
theorem not_isIndecomposableSoergel_simple_nil (s : B) :
    ¬ P.IsIndecomposableSoergel cs (cs.simple s) (P.bottSamelson cs []) :=
  fun H ↦ H.not_summand [] (by simp [cs.length_simple])
    ⟨ModuleCat.of _ PUnit, ⟨(isoBiprodZero (ModuleCat.isZero_of_subsingleton _)).symm⟩⟩

/-- Non-instance: `0` is not a projector onto `B̲_x` (its image is zero).
Catalogue: rt-def-projector-onto-indecomposable-soergel-bimodule-universal-cox. -/
theorem not_isIndecomposableProjector_zero (x : List B) :
    ¬ P.IsIndecomposableProjector cs x 0 := by
  intro H
  have h0 : (0 : P.bottSamelsonObj cs x ⟶ P.bottSamelsonObj cs x).1 = 0 := rfl
  have : Subsingleton (LinearMap.range (0 : P.bottSamelsonObj cs x ⟶ P.bottSamelsonObj cs x).1) :=
    ⟨fun a b ↦ Subtype.ext <| by
      obtain ⟨_, y, rfl⟩ := a; obtain ⟨_, z, rfl⟩ := b; rw [h0]; rfl⟩
  exact H.range.indecomposable.1 (ModuleCat.isZero_of_subsingleton _)

/-- Non-instance: `ss` is not reduced, so the identity of `BS(ss)` is no projector onto `B̲_x`.
Catalogue: rt-def-projector-onto-indecomposable-soergel-bimodule-universal-cox. -/
theorem not_isIndecomposableProjector_id_ss (s : B) :
    ¬ P.IsIndecomposableProjector cs [s, s] (𝟙 _) := by
  intro H
  have := H.reduced
  simp [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_cons] at this

end CoxeterMatrix.Realization

namespace BottSamelsonSanity

section General

variable {B : Type*} {M : CoxeterMatrix B} {k : Type u₁} {h : Type u₂} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "ιR" => SymmetricAlgebra.ι k (Dual k h)

theorem polyAction_simple_ι (s : B) (ξ : Dual k h) :
    P.polyAction cs (cs.simple s) (ιR ξ) = ιR ξ - ξ (P.coroot s) • ιR (P.root s) := by
  simp only [CoxeterMatrix.Realization.polyAction, SymmetricAlgebra.lift_ι_apply,
    LinearMap.comp_apply, CoxeterSystem.inv_simple,
    CoxeterMatrix.Realization.representation_simple]
  rw [← map_smul, ← map_sub]
  congr 1
  ext v
  simp only [LinearMap.dualMap_apply, preReflection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, mul_comm]

theorem polyAction_one_apply (f : 𝓡) : P.polyAction cs 1 f = f := by
  have : P.polyAction cs 1 = AlgHom.id k 𝓡 := by
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ ?_)
    show P.polyAction cs 1 (ιR ξ) = ιR ξ
    simp only [CoxeterMatrix.Realization.polyAction, SymmetricAlgebra.lift_ι_apply,
      LinearMap.comp_apply]
    congr 1; ext v; simp
  rw [this]; rfl

/-- `f ↦ 1 ⊗ ⋯ ⊗ f ⊗ ⋯ ⊗ 1 ∈ B_s` (factor `i`) as a ring map. -/
noncomputable def sg (s : B) (i : Fin 2) : 𝓡 →+* P.BottSamelson cs [s] :=
  (Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s])).comp
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ 𝓡) i).toRingHom

theorem sg_eq (s : B) (i : Fin 2) (f : 𝓡) : sg P cs s i f = P.bottSamelsonSingle cs [s] i f := rfl

theorem sg_algebraMap (s : B) (i j : Fin 2) (c : k) :
    sg P cs s i (algebraMap k 𝓡 c) = sg P cs s j (algebraMap k 𝓡 c) := by
  show Ideal.Quotient.mk _ (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ 𝓡) i
      (algebraMap k 𝓡 c)) = Ideal.Quotient.mk _
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ 𝓡) j (algebraMap k 𝓡 c))
  rw [AlgHom.commutes, AlgHom.commutes]

theorem sg_invariant (s : B) (f : 𝓡) (hf : P.polyAction cs (cs.simple s) f = f) :
    sg P cs s 0 f = sg P cs s 1 f := by
  refine Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨⟨0, Nat.zero_lt_one⟩, f, ?_, rfl⟩)
  exact (AlgHom.mem_equalizer _ _ _).mpr hf

/-- `R_w` is `R` as an additive group. -/
def toR {w : W} (r : P.StandardBimodule cs w) : 𝓡 := r

theorem toR_add {w : W} (a b : P.StandardBimodule cs w) :
    toR P cs (a + b) = toR P cs a + toR P cs b :=
  rfl

theorem toR_smul {w : W} (t : 𝓡 ⊗[k] 𝓡) (r : P.StandardBimodule cs w) :
    toR P cs (t • r) =
      Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs w) t * toR P cs r :=
  rfl

/-- `R` as the carrier of `BS(∅)`. -/
def ofR (r : 𝓡) : P.bottSamelson cs [] := r

/-- The carrier of `BS(∅)` is `R`. -/
def toRR (x : P.bottSamelson cs []) : 𝓡 := x

theorem toRR_smul (t : 𝓡 ⊗[k] 𝓡) (x : P.bottSamelson cs []) :
    toRR P cs (t • x) = Algebra.TensorProduct.lmul' k t * toRR P cs x :=
  rfl

/-- An endomorphism of the diagonal bimodule `R = BS(∅)` is multiplication by its value at `1`. -/
theorem endo_apply (f : P.bottSamelson cs [] ⟶ P.bottSamelson cs []) (r : 𝓡) :
    toRR P cs (f.hom (ofR P cs r)) = r * toRR P cs (f.hom (ofR P cs 1)) := by
  have hr : ofR P cs r = (r ⊗ₜ[k] (1 : 𝓡)) • ofR P cs 1 := by
    show r = Algebra.TensorProduct.lmul' k (r ⊗ₜ[k] (1 : 𝓡)) * 1
    simp
  rw [hr, map_smul, toRR_smul]
  simp

theorem indecomposable_nil [IsDomain 𝓡] : Indecomposable (P.bottSamelson cs []) := by
  refine ⟨fun hz ↦ ?_, fun Y Z e ↦ ?_⟩
  · have := ModuleCat.subsingleton_of_isZero hz
    exact one_ne_zero (congrArg (toRR P cs) (Subsingleton.elim (ofR P cs 1) (ofR P cs 0)))
  set p : P.bottSamelson cs [] ⟶ P.bottSamelson cs [] :=
    e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv with hp
  have hpp : p ≫ p = p := by simp [hp]
  have hcc : IsIdempotentElem (toRR P cs (p.hom (ofR P cs 1))) := by
    have h := congrArg (fun q : P.bottSamelson cs [] ⟶ _ ↦ toRR P cs (q.hom (ofR P cs 1))) hpp
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact (endo_apply P cs p _).symm.trans h
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hcc with h0 | h1
  · left
    have hp0 : p = 0 := by
      ext r
      exact (endo_apply P cs p (toRR P cs r)).trans (by rw [h0, mul_zero]; rfl)
    refine (IsZero.iff_id_eq_zero _).mpr ?_
    calc 𝟙 Y = biprod.inl ≫ e.inv ≫ p ≫ e.hom ≫ biprod.fst := by simp [hp]
      _ = 0 := by rw [hp0]; simp
  · right
    have hp1 : p = 𝟙 _ := by
      ext r
      exact (endo_apply P cs p (toRR P cs r)).trans (by rw [h1, mul_one]; rfl)
    refine (IsZero.iff_id_eq_zero _).mpr ?_
    calc 𝟙 Z = biprod.inr ≫ e.inv ≫ p ≫ e.hom ≫ biprod.snd := by simp [hp1]
      _ = 0 := by simp [hp]

/-- Any bimodule isomorphic to `R = BS(∅)` is the indecomposable Soergel bimodule `B_1`, over a
domain. -/
theorem isIndecomposableSoergel_one [IsDomain 𝓡] (X : ModuleCat (𝓡 ⊗[k] 𝓡))
    (i : X ≅ P.bottSamelson cs []) : P.IsIndecomposableSoergel cs 1 X where
  indecomposable := by
    obtain ⟨hz, hd⟩ := indecomposable_nil P cs
    exact ⟨fun hX ↦ hz (hX.of_iso i.symm), fun Y Z e ↦ hd Y Z (i.symm ≪≫ e)⟩
  summand w hw h1 := by
    have hl : w.length = 0 := by
      rw [← hw, h1, cs.length_one]
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    exact ⟨ModuleCat.of _ PUnit,
      ⟨(isoBiprodZero (ModuleCat.isZero_of_subsingleton _)).symm ≪≫ i⟩⟩
  not_summand w hw := by
    rw [cs.length_one] at hw
    exact absurd hw (Nat.not_lt_zero _)

/-- Every element of `BS(s)` is `r • 1`, `r ∈ R ⊗ R`. -/
theorem exists_smul_one (s : B) (y : P.BottSamelson cs [s]) :
    ∃ r : 𝓡 ⊗[k] 𝓡, y = r • (1 : P.BottSamelson cs [s]) := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective (show P.BottSamelson cs [s] from y)
  refine ⟨CoxeterMatrix.Realization.HodgeSanity.ψ₂ k h t, ?_⟩
  show _ = Ideal.Quotient.mk _ (CoxeterMatrix.Realization.HodgeSanity.pm [s] _) * 1
  rw [CoxeterMatrix.Realization.HodgeSanity.pm_ψ₂]
  exact (mul_one (Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s]) t)).symm

theorem smul_eq_mul_smul_one (s : B) (r : 𝓡 ⊗[k] 𝓡) (y : P.BottSamelson cs [s]) :
    r • y = r • (1 : P.BottSamelson cs [s]) * y := by
  conv_lhs => rw [← one_mul y]
  exact (mul_assoc _ _ _).symm

theorem tmul_smul_one (s : B) (a b : 𝓡) :
    (a ⊗ₜ[k] b) • (1 : P.BottSamelson cs [s]) = sg P cs s 0 a * sg P cs s 1 b := by
  show sg P cs s 0 a * sg P cs s 1 b * (1 : P.BottSamelson cs [s]) = _
  exact mul_one _

/-- `BS(s) = R ⊗ 1 + R ⊗ δ`: every element is `F ⊗ 1 + G ⊗ δ` (`R = R^s ⊕ δ R^s`). -/
theorem exists_eq_sg (s : B) (δ : Dual k h) (hδ : δ (P.coroot s) = 1)
    (y : P.BottSamelson cs [s]) :
    ∃ F G : 𝓡, y = sg P cs s 0 F + sg P cs s 0 G * sg P cs s 1 (ιR δ) := by
  have hss : P.polyAction cs (cs.simple s) (P.polyAction cs (cs.simple s) (ιR δ)) = ιR δ := by
    rw [polyAction_simple_ι, map_sub, map_smul, polyAction_simple_ι, polyAction_simple_ι,
      P.root_coroot, hδ]
    module
  have h1 (g : 𝓡) :
      ∃ F G : 𝓡, sg P cs s 1 g = sg P cs s 0 F + sg P cs s 0 G * sg P cs s 1 (ιR δ) := by
    induction g using SymmetricAlgebra.induction with
    | algebraMap c =>
      exact ⟨algebraMap k 𝓡 c, 0, by rw [sg_algebraMap P cs s 1 0, map_zero, zero_mul, add_zero]⟩
    | ι ξ =>
      set c := ξ (P.coroot s)
      have hi : P.polyAction cs (cs.simple s) (ιR (ξ - c • δ)) = ιR (ξ - c • δ) := by
        rw [polyAction_simple_ι]
        simp [c, hδ]
      have hξ : ιR ξ = ιR (ξ - c • δ) + algebraMap k 𝓡 c * ιR δ := by
        rw [map_sub, map_smul, Algebra.smul_def]; ring
      refine ⟨ιR (ξ - c • δ), algebraMap k 𝓡 c, ?_⟩
      rw [hξ, map_add, map_mul, ← sg_invariant P cs s _ hi, sg_algebraMap P cs s 1 0]
    | mul a b ha hb =>
      obtain ⟨F, G, ha⟩ := ha
      obtain ⟨F', G', hb⟩ := hb
      set d := ιR δ
      set d' := P.polyAction cs (cs.simple s) d
      have e1 : sg P cs s 1 d + sg P cs s 1 d' = sg P cs s 0 d + sg P cs s 0 d' := by
        rw [← map_add, ← map_add]
        exact (sg_invariant P cs s _ (by rw [map_add, hss, add_comm])).symm
      have e2 : sg P cs s 1 d * sg P cs s 1 d' = sg P cs s 0 d * sg P cs s 0 d' := by
        rw [← map_mul, ← map_mul]
        exact (sg_invariant P cs s _ (by rw [map_mul, hss, mul_comm])).symm
      refine ⟨F * F' - G * G' * (d * d'), F * G' + F' * G + G * G' * (d + d'), ?_⟩
      rw [map_mul, ha, hb]
      simp only [map_add, map_sub, map_mul]
      linear_combination (sg P cs s 0 G * sg P cs s 0 G' * sg P cs s 1 d) * e1 -
        (sg P cs s 0 G * sg P cs s 0 G') * e2
    | add a b ha hb =>
      obtain ⟨F, G, ha⟩ := ha
      obtain ⟨F', G', hb⟩ := hb
      exact ⟨F + F', G + G', by rw [map_add, ha, hb, map_add, map_add]; ring⟩
  obtain ⟨r, rfl⟩ := exists_smul_one P cs s y
  induction r using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by
    rw [map_zero, zero_mul, add_zero]; exact zero_smul (𝓡 ⊗[k] 𝓡) (1 : P.BottSamelson cs [s])⟩
  | tmul a b =>
    obtain ⟨F, G, hb⟩ := h1 b
    exact ⟨a * F, a * G, by rw [tmul_smul_one, hb, map_mul, map_mul]; ring⟩
  | add x y hx hy =>
    obtain ⟨F, G, hx⟩ := hx
    obtain ⟨F', G', hy⟩ := hy
    exact ⟨F + F', G + G', by rw [add_smul, hx, hy, map_add, map_add]; ring⟩

/-- `B_s → R_w`, `f ⊗ g ↦ f w(g)`, on `F ⊗ 1 + G ⊗ g`. -/
theorem toR_toStandard_sg (s : B) (w : W)
    (hw : ∀ f ∈ P.invariantSubalgebra cs s, P.polyAction cs w f = f) (F G g : 𝓡) :
    toR P cs (P.bottSamelsonToStandard cs s w hw
      (sg P cs s 0 F + sg P cs s 0 G * sg P cs s 1 g)) = F + G * P.polyAction cs w g := by
  have e : sg P cs s 0 G * sg P cs s 1 g = (G ⊗ₜ[k] (1 : 𝓡)) • sg P cs s 1 g := by
    rw [smul_eq_mul_smul_one, tmul_smul_one, map_one, mul_one]
  rw [map_add, e, map_smul, toR_add, toR_smul, sg_eq, sg_eq,
    (CoxeterMatrix.Realization.toStandard_single P cs s w hw F).1,
    (CoxeterMatrix.Realization.toStandard_single P cs s w hw g).2,
    Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, map_one, mul_one]
  rfl

/-- `B_s → R_w` is multiplicative. -/
theorem toR_toStandard_mul (s : B) (w : W)
    (hw : ∀ f ∈ P.invariantSubalgebra cs s, P.polyAction cs w f = f) (a b : P.BottSamelson cs [s]) :
    toR P cs (P.bottSamelsonToStandard cs s w hw (a * b)) =
      toR P cs (P.bottSamelsonToStandard cs s w hw a) *
        toR P cs (P.bottSamelsonToStandard cs s w hw b) := by
  have h1 : toR P cs (P.bottSamelsonToStandard cs s w hw 1) = 1 := by
    have e := toR_toStandard_sg P cs s w hw 1 0 0
    rwa [map_one, map_zero, zero_mul, add_zero, zero_mul, add_zero] at e
  obtain ⟨r, rfl⟩ := exists_smul_one P cs s a
  rw [← smul_eq_mul_smul_one, map_smul, map_smul, toR_smul, toR_smul, h1, mul_one]

variable {P cs} in
/-- The only idempotents of the ring `BS(s)` are `0` and `1`, over a domain with `α_s ≠ 0`. -/
theorem eq_zero_or_eq_one_of_mul_self [IsDomain 𝓡] {s : B} {δ : Dual k h}
    (hδ : δ (P.coroot s) = 1) (hα : ιR (P.root s) ≠ 0) {c : P.BottSamelson cs [s]}
    (hc : c * c = c) : c = 0 ∨ c = 1 := by
  have hw1 : ∀ f ∈ P.invariantSubalgebra cs s, P.polyAction cs 1 f = f :=
    fun f _ ↦ polyAction_one_apply P cs f
  have hws : ∀ f ∈ P.invariantSubalgebra cs s, P.polyAction cs (cs.simple s) f = f :=
    fun _ hf ↦ hf
  have hsδ : P.polyAction cs (cs.simple s) (ιR δ) = ιR δ - ιR (P.root s) := by
    rw [polyAction_simple_ι, hδ, one_smul]
  have idem (w : W) (hw : ∀ f ∈ P.invariantSubalgebra cs s, P.polyAction cs w f = f) :
      toR P cs (P.bottSamelsonToStandard cs s w hw c) = 0 ∨
        toR P cs (P.bottSamelsonToStandard cs s w hw c) = 1 := by
    refine IsIdempotentElem.iff_eq_zero_or_one.mp ?_
    rw [IsIdempotentElem, ← toR_toStandard_mul, hc]
  obtain ⟨F, G, rfl⟩ := exists_eq_sg P cs s δ hδ c
  have u := idem 1 hw1
  have v := idem _ hws
  rw [toR_toStandard_sg, polyAction_one_apply] at u
  rw [toR_toStandard_sg, hsδ] at v
  let ε : 𝓡 →ₐ[k] k := SymmetricAlgebra.lift 0
  have hε : ε (ιR (P.root s)) = 0 := by simp [ε]
  have h10 : (1 : k) ≠ 0 := fun h ↦
    one_ne_zero (α := 𝓡) (by simpa using congrArg (algebraMap k 𝓡) h)
  have hG : ∀ x y : 𝓡, F + G * ιR δ = x → F + G * (ιR δ - ιR (P.root s)) = y →
      G * ιR (P.root s) = x - y := fun x y hx hy ↦ by rw [← hx, ← hy]; ring
  rcases u with u | u <;> rcases v with v | v
  · have h0 : G = 0 := by
      have := hG 0 0 u v
      rw [sub_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hα
    rw [h0, zero_mul, add_zero] at u
    left; rw [u, h0]; simp only [map_zero, zero_mul, add_zero]
  · have := congrArg ε (hG 0 1 u v)
    rw [map_mul, hε, mul_zero, map_sub, map_zero, map_one, zero_sub, eq_comm, neg_eq_zero] at this
    exact absurd this h10
  · have := congrArg ε (hG 1 0 u v)
    rw [map_mul, hε, mul_zero, map_sub, map_zero, map_one, sub_zero, eq_comm] at this
    exact absurd this h10
  · have h0 : G = 0 := by
      have := hG 1 1 u v
      rw [sub_self] at this
      exact (mul_eq_zero.mp this).resolve_right hα
    rw [h0, zero_mul, add_zero] at u
    right; rw [u, h0]; simp only [map_zero, map_one, zero_mul, add_zero]

/-- `1 ∈ BS(s)` as an element of the bimodule `BS(s)`. -/
noncomputable def oneM (s : B) : ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s]) := (1 : P.BottSamelson cs [s])

/-- An element of the bimodule `BS(s)` as an element of the ring `BS(s)`. -/
def toBS {s : B} (y : ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s])) : P.BottSamelson cs [s] := y

/-- `BS(s)` (the quotient presentation) is indecomposable, over a domain with `α_s ≠ 0`. -/
theorem indecomposable_single [IsDomain 𝓡] (s : B) (δ : Dual k h) (hδ : δ (P.coroot s) = 1)
    (hα : ιR (P.root s) ≠ 0) : Indecomposable (ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s])) := by
  have hw1 : ∀ f ∈ P.invariantSubalgebra cs s, P.polyAction cs 1 f = f :=
    fun f _ ↦ polyAction_one_apply P cs f
  have endo (p : ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s]) ⟶ ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s]))
      (y : ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s])) :
      toBS P cs (p.hom y) = toBS P cs y * toBS P cs (p.hom (oneM P cs s)) := by
    obtain ⟨r, hr⟩ := exists_smul_one P cs s (toBS P cs y)
    have hy : y = r • oneM P cs s := hr
    rw [hy, map_smul]
    exact smul_eq_mul_smul_one P cs s r _
  have h1 : toR P cs (P.bottSamelsonToStandard cs s 1 hw1 (1 : P.BottSamelson cs [s])) = 1 := by
    have e := toR_toStandard_sg P cs s 1 hw1 1 0 0
    rwa [map_one, map_zero, zero_mul, add_zero, zero_mul, add_zero] at e
  refine ⟨fun hz ↦ ?_, fun Y Z e ↦ ?_⟩
  · have := ModuleCat.subsingleton_of_isZero hz
    have h := congrArg (fun y ↦ toR P cs (P.bottSamelsonToStandard cs s 1 hw1 (toBS P cs y)))
      (Subsingleton.elim (oneM P cs s) 0)
    change toR P cs (P.bottSamelsonToStandard cs s 1 hw1 1) =
      toR P cs (P.bottSamelsonToStandard cs s 1 hw1 0) at h
    rw [h1, map_zero] at h
    exact one_ne_zero (α := 𝓡) (h.trans rfl)
  set p : ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s]) ⟶ ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s]) :=
    e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv with hp
  have hpp : p ≫ p = p := by simp [hp]
  have hcc : toBS P cs (p.hom (oneM P cs s)) * toBS P cs (p.hom (oneM P cs s)) =
      toBS P cs (p.hom (oneM P cs s)) := by
    rw [← endo]
    exact congrArg (fun q : ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s]) ⟶ _ ↦ toBS P cs (q.hom (oneM P cs s)))
      hpp
  rcases eq_zero_or_eq_one_of_mul_self hδ hα hcc with h0 | h1
  · left
    have hp0 : p = 0 := by
      ext y
      exact (endo p y).trans (by rw [h0, mul_zero]; rfl)
    refine (IsZero.iff_id_eq_zero _).mpr ?_
    calc 𝟙 Y = biprod.inl ≫ e.inv ≫ p ≫ e.hom ≫ biprod.fst := by simp [hp]
      _ = 0 := by rw [hp0]; simp
  · right
    have hp1 : p = 𝟙 _ := by
      ext y
      exact (endo p y).trans (by rw [h1, mul_one]; rfl)
    refine (IsZero.iff_id_eq_zero _).mpr ?_
    calc 𝟙 Z = biprod.inr ≫ e.inv ≫ p ≫ e.hom ≫ biprod.snd := by simp [hp1]
      _ = 0 := by simp [hp]

/-- `IsIndecomposableSoergel` is invariant under isomorphism. -/
theorem isIndecomposableSoergel_of_iso {x : W} {X Y : ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡)}
    (i : X ≅ Y) (H : P.IsIndecomposableSoergel cs x Y) : P.IsIndecomposableSoergel cs x X where
  indecomposable :=
    ⟨fun hX ↦ H.indecomposable.1 (hX.of_iso i.symm),
      fun A C e ↦ H.indecomposable.2 A C (i.symm ≪≫ e)⟩
  summand w hw hx := by
    obtain ⟨Z, ⟨j⟩⟩ := H.summand w hw hx
    exact ⟨Z, ⟨biprod.mapIso i (Iso.refl Z) ≪≫ j⟩⟩
  not_summand w hw := by
    rintro ⟨Z, ⟨j⟩⟩
    exact H.not_summand w hw ⟨Z, ⟨biprod.mapIso i.symm (Iso.refl Z) ≪≫ j⟩⟩

/-- `B_s = BS(s)`: over a domain with `α_s ≠ 0`, and `s` named by one letter only. -/
theorem isIndecomposableSoergel_simple [IsDomain 𝓡] (s : B) (δ : Dual k h)
    (hδ : δ (P.coroot s) = 1) (hα : ιR (P.root s) ≠ 0)
    (hs : ∀ t, cs.simple t = cs.simple s → t = s) :
    P.IsIndecomposableSoergel cs (cs.simple s) (P.bottSamelson cs [s]) where
  indecomposable := by
    obtain ⟨hz, hd⟩ := indecomposable_single P cs s δ hδ hα
    let i := CoxeterMatrix.Realization.HodgeSanity.iso₁ P cs s
    exact ⟨fun hX ↦ hz (hX.of_iso i), fun Y Z e ↦ hd Y Z (i ≪≫ e)⟩
  summand w hw hx := by
    have hl : w.length = 1 := by rw [← hw, hx, cs.length_simple]
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hl
    rw [cs.wordProd_singleton] at hx
    obtain rfl := hs t hx
    exact ⟨ModuleCat.of _ PUnit, ⟨(isoBiprodZero (ModuleCat.isZero_of_subsingleton _)).symm⟩⟩
  not_summand w hw := by
    rw [cs.length_simple, Nat.lt_one_iff, List.length_eq_zero_iff] at hw
    subst hw
    rintro ⟨Z, ⟨i⟩⟩
    rcases (indecomposable_nil P cs).2 _ _ i.symm with hX | hZ
    · exact (indecomposable_single P cs s δ hδ hα).1
        (hX.of_iso (CoxeterMatrix.Realization.HodgeSanity.iso₁ P cs s))
    let j := CoxeterMatrix.Realization.HodgeSanity.iso₁ P cs s ≪≫ isoBiprodZero hZ ≪≫ i
    let r : 𝓡 ⊗[k] 𝓡 := ιR δ ⊗ₜ[k] 1 - 1 ⊗ₜ[k] ιR δ
    have hR : toRR P cs (r • j.hom.hom (oneM P cs s)) = 0 := by
      rw [toRR_smul]
      simp [r]
    have hz : r • (1 : P.BottSamelson cs [s]) = 0 := by
      have e : j.hom.hom (r • oneM P cs s) = 0 := by
        rw [map_smul]; exact hR
      have e2 : r • oneM P cs s = 0 := by simpa using congrArg j.inv.hom e
      exact e2
    have hw : ∀ f ∈ P.invariantSubalgebra cs s, P.polyAction cs (cs.simple s) f = f :=
      fun _ hf ↦ hf
    have hv := congrArg (fun y ↦ toR P cs (P.bottSamelsonToStandard cs s (cs.simple s) hw y)) hz
    have h1 := toR_toStandard_sg P cs s (cs.simple s) hw 1 0 0
    rw [map_one, map_zero, zero_mul, add_zero, zero_mul, add_zero] at h1
    have h0 : toR P cs (0 : P.StandardBimodule cs (cs.simple s)) = 0 := rfl
    simp only [map_smul, toR_smul, h1, map_zero, h0, mul_one, r, map_sub,
      Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, map_one, one_mul,
      polyAction_simple_ι, hδ, one_smul, sub_sub_cancel] at hv
    exact hα hv

/-- The identity of `BS(s)` in `SC²` is a projector onto `B_s`. -/
theorem isIndecomposableProjector_simple [IsDomain 𝓡] (s : B) (δ : Dual k h)
    (hδ : δ (P.coroot s) = 1) (hα : ιR (P.root s) ≠ 0)
    (hs : ∀ t, cs.simple t = cs.simple s → t = s) :
    P.IsIndecomposableProjector cs [s] (𝟙 (P.bottSamelsonObj cs [s])) where
  reduced := by
    show cs.length (cs.wordProd [s]) = 1
    rw [cs.wordProd_singleton, cs.length_simple]
  idem := Category.id_comp _
  range := by
    rw [cs.wordProd_singleton]
    refine isIndecomposableSoergel_of_iso P cs ?_ (isIndecomposableSoergel_simple P cs s δ hδ hα hs)
    refine LinearEquiv.toModuleIso ((LinearEquiv.ofEq _ _ LinearMap.range_id).trans
      (Submodule.topEquiv.trans (LinearEquiv.funUnique Unit (𝓡 ⊗[k] 𝓡) (P.BottSamelson cs [s]) :
        (P.bottSamelsonObj cs [s]).Carrier ≃ₗ[𝓡 ⊗[k] 𝓡] P.BottSamelson cs [s]))) ≪≫
        CoxeterMatrix.Realization.HodgeSanity.iso₁ P cs s

end General

/-- The Coxeter system of `A₁`. -/
abbrev cs₁ : CoxeterSystem (CoxeterMatrix.A 1) (CoxeterMatrix.A 1).Group :=
  (CoxeterMatrix.A 1).toCoxeterSystem

theorem preReflection_mul_self {x : ℚ} {f : Dual ℚ ℚ} (hf : f x = 2) :
    preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v ↦ involutive_preReflection hf v

/-- The realization `𝔥 = ℚ`, `α_s^∨ = 1`, `α_s = 2 · id` of `A₁`. -/
def realA1 : (CoxeterMatrix.A 1).Realization ℚ ℚ where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by norm_num
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact preReflection_mul_self (by norm_num)
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

theorem root_ne_zero_A1 :
    SymmetricAlgebra.ι ℚ (Dual ℚ ℚ) (realA1.root 0) ≠ 0 := fun H ↦ by
  have := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℚ ℚ 1)) H
  simp [realA1] at this

/-- The injections `R(-1) → B_s → R_s(1)`, `R_s(-1) → B_s` for `A₁` over `ℚ` with `δ = id`
(`⟨α_s^∨, δ⟩ = δ(1) = 1`): `1 ↦ x ⊗ 1 + 1 ⊗ x` and `1 ↦ x ⊗ 1 - 1 ⊗ x` in
`B_s = ℚ[x] ⊗_{ℚ[x²]} ℚ[x]`.
See more: Elias–Williamson, *Soergel calculus*, equations (3.4) and (3.5). -/
noncomputable def inclusionsA1 :
    realA1.BottSamelsonInclusions cs₁ 0 LinearMap.id rfl :=
  realA1.bottSamelsonInclusions cs₁ 0 LinearMap.id rfl

/-- `B_1 = R = ℚ[x]` (the diagonal bimodule `BS(∅)`) is the indecomposable Soergel bimodule of the
identity for `A₁` over `ℚ` (degenerate: `ℓ = 0`).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1. -/
theorem indecomposableSoergelA1 :
    realA1.IsIndecomposableSoergel cs₁ 1 (realA1.bottSamelson cs₁ []) :=
  isIndecomposableSoergel_one realA1 cs₁ _ (Iso.refl _)

/-- `B_s = BS(s) = ℚ[x] ⊗_{ℚ[x²]} ℚ[x]` is the indecomposable Soergel bimodule of `s` for `A₁`
over `ℚ`: indecomposable, a summand of `BS(s)`, not a summand of `BS(∅) = R`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1. -/
theorem soergelSimpleA1 :
    realA1.IsIndecomposableSoergel cs₁ (cs₁.simple 0) (realA1.bottSamelson cs₁ [0]) :=
  isIndecomposableSoergel_simple realA1 cs₁ 0 LinearMap.id rfl root_ne_zero_A1
    fun _ _ ↦ Subsingleton.elim _ _

/-- The identity of `BS(s)` (degree `0`, in `SC²`) is the projector onto `B_s` for `A₁` over `ℚ`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §7. -/
theorem projectorSimpleA1 :
    realA1.IsIndecomposableProjector cs₁ [0] (𝟙 (realA1.bottSamelsonObj cs₁ [0])) :=
  isIndecomposableProjector_simple realA1 cs₁ 0 LinearMap.id rfl root_ne_zero_A1
    fun _ _ ↦ Subsingleton.elim _ _

end BottSamelsonSanity

namespace CategoryTheory.PerverseDecomposition

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C] [HasShift C ℤ]
  {IsPerverse : ObjectProperty C} {X : C}

/-- The graded piece is the quotient `τ≤j X / τ<j X`: a cokernel of the map `τ<j X ⟶ τ≤j X` over
`X`. -/
theorem gradedPiece_isCokernel (D : PerverseDecomposition IsPerverse X) (j : ℤ) :
    ∃ (i : D.truncLT j ⟶ D.truncLE j) (p : D.truncLE j ⟶ D.gradedPiece j) (w : i ≫ p = 0),
      i ≫ D.truncLEι j = D.truncLEι (j - 1) ∧ Nonempty (IsColimit (CokernelCofork.ofπ p w)) := by
  obtain ⟨i, p, w, h, hc⟩ := ComplementaryLemmas.PerverseFiltration.exists_isColimit_subtype D.summand
    (p := fun a ↦ -(j - 1) ≤ D.shift a) (q := fun a ↦ -j ≤ D.shift a) (r := fun a ↦ D.shift a = -j)
    (fun a ↦ by omega) (fun a h ↦ by omega)
  exact ⟨i, p, w, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ D.iso.inv) h), hc⟩

/-- The perverse cohomology is the graded piece shifted by `j`: `H^j(X) = (τ≤j X / τ<j X)(j)`. -/
theorem perverseCohomology_eq_shift_gradedPiece (D : PerverseDecomposition IsPerverse X) (j : ℤ) :
    D.perverseCohomology j = (D.gradedPiece j)⟦j⟧ :=
  rfl

/-- A summand `B(i)` lies in the `j`-th graded piece for `i = -j` only. -/
theorem gradedPiece_isZero (D : PerverseDecomposition IsPerverse X) (j : ℤ)
    (h : ∀ a, D.shift a ≠ -j) : IsZero (D.gradedPiece j) :=
  (IsZero.iff_id_eq_zero _).mpr <| biproduct.hom_ext _ _ fun a ↦ absurd a.2 (h a)

open ComplementaryLemmas.PerverseFiltration in
/-- The line `ℚ(-1)` is its own graded piece at the step `1`. -/
theorem gradedPiece_line : Nonempty (decomposition.gradedPiece 1 ≅ line⟦(-1 : ℤ)⟧) :=
  ⟨sumIso⟩

open ComplementaryLemmas.PerverseFiltration in
/-- The graded piece of the line `ℚ(-1)` at the step `1` lies in degree `1`, while the perverse
cohomology `H^1` is the line `ℚ` in degree `0`: the two differ. -/
theorem gradedPiece_line_not_iso_perverseCohomology :
    IsEmpty (decomposition.gradedPiece 1 ≅ decomposition.perverseCohomology 1) :=
  ⟨fun e ↦ not_isZero_shift_X_one <| isZero_perverseCohomology_X_one.of_iso <|
    HomologicalComplex.Hom.isoApp (sumIso.symm ≪≫ e) 1⟩

end CategoryTheory.PerverseDecomposition
