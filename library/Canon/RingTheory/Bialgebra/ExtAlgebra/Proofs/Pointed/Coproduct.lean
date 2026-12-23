import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.Basic
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Basis
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Reflect
import Canon.QuantumGroup.DualPoissonGroup.Proofs.LCenterComul

/-!
# The coproduct of the powers of the root vectors

In a bialgebra with a family of skew primitive elements, let a set of indices be closed under the
edges of the Cartan datum, let the braiding of the family agree with that of the datum on it and
let the Serre relations hold inside it.  Then for a root of this set the coproduct of the image of
`z r` is `z r ⊗ 1 + g ⊗ z r` up to products of group-like elements and images of monomials in the
`z s` of smaller height.  The proof sets the other members of the family to zero and compares the
coproduct with that of `U_ζ`, where `Z₀` is a Hopf subalgebra.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.degreeElt`: the group element of a degree.
* `PositiveDatum.evalTwist`: the twisted evaluation at a family, zero outside a set of indices.
* `PositiveDatum.specMap`: the linear map of `U_ζ` given by torus elements and twisted evaluation.

## Main statements

* `PositiveDatum.comul_evalTwist`: the coproduct of a twisted evaluation from that of `U_ζ`.
* `PositiveDatum.comul_lift_z_sub_mem`: the coproduct of a power.
-/

noncomputable section

open QuantumGroup
open scoped TensorProduct

namespace GarsideBaxter.FiniteGeneration.Pointed

/-- The group element of a degree. -/
def degreeElt {k Γ ι : Type*} [Field k] [CommGroup Γ] [Fintype ι] (D : Datum k Γ ι) (v : ι → ℤ) :
    Γ :=
  ∏ i, D.g i ^ v i

section Bichar

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] (M : ι → ι → k)

/-- The bicharacter at a simple degree on the right. -/
theorem bichar_single_right (v : ι → ℤ) (i : ι) :
    bichar M v (Pi.single i 1) = ∏ a, M a i ^ v a := by
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp

/-- The bicharacter at a simple degree on the left. -/
theorem bichar_single_left (i : ι) (v : ι → ℤ) :
    bichar M (Pi.single i 1) v = ∏ b, M i b ^ v b := by
  rw [bichar, Finset.prod_eq_single i (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
  simp

/-- A scaling by the bicharacter of a degree on a homogeneous element. -/
theorem scaleHom_bichar_of_mem (d : ι → ℤ) {v : ι → ℤ} {u : FreeAlgebra k ι}
    (hu : u ∈ freePiece k v) :
    scaleHom (fun j => ∏ a, M a j ^ d a) u = bichar M d v • u := by
  rw [scaleHom_of_mem _ hu, bichar, Finset.prod_comm (f := fun a b => M a b ^ (d a * v b))]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_zpow]
  simp only [zpow_mul]

end Bichar

section Indicator

variable {k ι A : Type*} [Field k] [DecidableEq ι] [Ring A] [Algebra k A] (s : Set ι) (x : ι → A)

/-- An evaluation that is zero outside a set kills the degrees that leave the set. -/
theorem lift_indicator_eq_zero {v : ι → ℤ} {u : FreeAlgebra k ι} (hu : u ∈ freePiece k v) {a : ι}
    (ha : a ∉ s) (hv : v a ≠ 0) : FreeAlgebra.lift k (s.indicator x) u = 0 := by
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, rfl, rfl⟩ := hy
    have hL : a ∈ L := List.count_pos_iff.1 (Nat.pos_of_ne_zero fun h => hv (by
      simp [wordDegree, h]))
    rw [wordProd, map_list_prod, List.map_map]
    exact List.prod_eq_zero (List.mem_map.2 ⟨a, hL, by simp [ha]⟩)
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, hy, smul_zero]

/-- An evaluation only depends on the indices of the degree. -/
theorem lift_indicator_eq {v : ι → ℤ} {u : FreeAlgebra k ι} (hu : u ∈ freePiece k v)
    (hv : ∀ a ∉ s, v a = 0) :
    FreeAlgebra.lift k (s.indicator x) u = FreeAlgebra.lift k x u := by
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, rfl, rfl⟩ := hy
    rw [wordProd, map_list_prod, map_list_prod, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
    have has : a ∈ s := of_not_not fun h => (List.count_pos_iff.2 ha).ne' (by
      simpa [wordDegree] using hv a h)
    simp [has]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul c y _ hy => rw [map_smul, map_smul, hy]

end Indicator

namespace PositiveDatum

variable {k ι Γ A : Type*} [Field k] [Fintype ι] [DecidableEq ι] [CommGroup Γ] [Ring A]
  [Bialgebra k A] (P : PositiveDatum k ι) (s : Set ι) (F : SkewFamily k A Γ ι)

/-- The twisted evaluation at the members of a set, the others set to zero. -/
def evalTwist : FreeAlgebra k ι →ₗ[k] A :=
  (FreeAlgebra.lift k (s.indicator F.x)).toLinearMap ∘ₗ twist P.gamma

/-- The map of `U_ζ` given by group elements for the torus and the twisted evaluation. -/
def specMap : Uq.deConciniKacSpecialization k P.C P.ζ →ₗ[k] A :=
  (Uq.exists_basis_specMonomial P.finite P.isGoodValue P.longest).choose.constr k fun p =>
    if p.1 = 0 then F.group (degreeElt F.toDatum (⇑p.2.1)) *
      P.evalTwist s F (scaleHom (fun j => ∏ a, P.gamma a j ^ p.2.1 a) (P.baseMonomial p.2.2))
    else 0

/-- The span of the tensors `K_d π a ⊗ π b` with `b` of degree `d` and `a` of degree `v - d`. -/
def shapeSpan (v : ι → ℤ) :
    Submodule k (Uq.deConciniKacSpecialization k P.C P.ζ ⊗[k]
      Uq.deConciniKacSpecialization k P.C P.ζ) :=
  Submodule.span k {X | ∃ (d : ι →₀ ℤ) (f : ι → ℤ) (a b : FreeAlgebra k ι),
    ⇑d + f = v ∧ a ∈ freePiece k f ∧ b ∈ freePiece k (⇑d) ∧
    X = (Uq.deConciniKacSpecialization.K k P.C P.ζ d *
      toSpec P.C P.ζ a) ⊗ₜ[k] toSpec P.C P.ζ b}

variable {s F}
variable (hq : ∀ a ∈ s, ∀ b ∈ s, F.toDatum.braiding a b = P.q a b)
  (hserre : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    FreeAlgebra.lift k F.x (adString P.q i j (P.C.serreExp i j)) = 0)
include hserre

/-- The evaluation kills every Serre element. -/
theorem lift_indicator_serre {i j : ι} (hij : i ≠ j) :
    FreeAlgebra.lift k (s.indicator F.x) (adString P.q i j (P.C.serreExp i j)) = 0 := by
  by_cases hj : j ∈ s
  · by_cases hi : i ∈ s
    · suffices H : ∀ n, FreeAlgebra.lift k (s.indicator F.x) (adString P.q i j n) =
          FreeAlgebra.lift k F.x (adString P.q i j n) from (H _).trans (hserre i hi j hj hij)
      intro n
      induction n with
      | zero => simp [adString, hj]
      | succ n ih => simp [adString, adL_apply, scaleHom_adString, ih, hi]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show P.C.serreExp i j ≠ 0 by
        have := P.C.cartan_nonpos i j hij
        rw [CartanDatum.serreExp]
        omega)
      simp [hn, adString, adL_apply, hi]
  · suffices H : ∀ n, FreeAlgebra.lift k (s.indicator F.x) (adString P.q i j n) = 0 from H _
    intro n
    induction n with
    | zero => simp [adString, hj]
    | succ n ih => simp [adString, adL_apply, scaleHom_adString, ih]

/-- The evaluation kills the kernel of the quotient map. -/
theorem lift_eq_zero {x : FreeAlgebra k ι} (hx : P.proj x = 0) :
    FreeAlgebra.lift k (s.indicator F.x) x = 0 :=
  eq_zero_of_serreMk_eq_zero (FreeAlgebra.lift k (s.indicator F.x)).toLinearMap
    (fun u v i j hij => by simp [P.lift_indicator_serre hserre hij]) hx

/-- The twisted evaluation only depends on the image in `U_ζ`. -/
theorem evalTwist_eq_zero {x : FreeAlgebra k ι} (hx : toSpec P.C P.ζ x = 0) :
    P.evalTwist s F x = 0 :=
  P.lift_eq_zero hserre (P.proj_twist_eq_zero_iff.2 hx)

/-- The map on a torus element times an evaluation. -/
theorem specMap_K_mul_toSpec (ν : ι →₀ ℤ) (v : FreeAlgebra k ι) :
    P.specMap s F (Uq.deConciniKacSpecialization.K k P.C P.ζ ν *
        toSpec P.C P.ζ v) =
      F.group (degreeElt F.toDatum (⇑ν)) *
        P.evalTwist s F (scaleHom (fun j => ∏ a, P.gamma a j ^ ν a) v) := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (toSpec_mem_span P.finite P.isGoodValue P.longest v)
  have h0 : toSpec P.C P.ζ (v - c.sum fun e a => a • P.baseMonomial e) = 0 := by
    rw [map_sub, map_finsuppSum, sub_eq_zero, ← hc]
    simp only [map_smul, toSpec_baseMonomial]
  have h1 : toSpec P.C P.ζ (scaleHom (fun j => ∏ a, P.gamma a j ^ ν a)
      (v - c.sum fun e a => a • P.baseMonomial e)) = 0 := by
    rw [toSpec_eq_zero_iff P.finite P.one_lt P.odd P.coprime P.primitive P.isolated] at h0 ⊢
    exact serreMk_scaleHom_eq_zero _ h0
  have h2 := P.evalTwist_eq_zero hserre h1
  rw [map_sub, map_sub, sub_eq_zero] at h2
  rw [h2, ← hc, Finsupp.mul_sum, map_finsuppSum, map_finsuppSum, map_finsuppSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun e _ => ?_
  rw [mul_smul_comm, K_mul_specMonomial_pos P.finite P.isGoodValue P.longest, add_zero]
  simp only [map_smul, mul_smul_comm]
  congr 1
  have hb := (Uq.exists_basis_specMonomial P.finite P.isGoodValue P.longest).choose_spec
  rw [specMap, ← congrFun hb, Module.Basis.constr_basis, if_pos rfl]

/-- The map on an evaluation. -/
theorem specMap_toSpec (v : FreeAlgebra k ι) :
    P.specMap s F (toSpec P.C P.ζ v) = P.evalTwist s F v := by
  have h := P.specMap_K_mul_toSpec hserre 0 v
  rw [spec_K_zero, one_mul] at h
  rw [h]
  simp [degreeElt, show (fun _ : ι => (1 : k)) = 1 from rfl, scaleHom_one]

include hq

omit hserre in
/-- A group element of a degree moved past a member of the family. -/
theorem group_degreeElt_mul_x {d : ι → ℤ} (hd : ∀ a ∉ s, d a = 0) {i : ι} (hi : i ∈ s) :
    F.group (degreeElt F.toDatum d) * F.x i =
      bichar P.q d (Pi.single i 1) • (F.x i * F.group (degreeElt F.toDatum d)) := by
  rw [F.group_mul_x, bichar_single_right]
  congr 1
  simp only [degreeElt, map_prod, map_zpow, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases ha : a ∈ s
  · rw [← hq a ha i hi, Datum.braiding]
  · simp [hd a ha]

/-- **One step of the comparison of coproducts.** -/
theorem comm_comulSpec_E_mul (i : ι) {v : ι → ℤ}
    {X : Uq.deConciniKacSpecialization k P.C P.ζ ⊗[k]
      Uq.deConciniKacSpecialization k P.C P.ζ}
    (hX : X ∈ P.shapeSpan v) :
    Algebra.TensorProduct.comm k _ _ (Uq.comulSpec P.finite P.isGoodValue
        (Uq.deConciniKacSpecialization.E k P.C P.ζ i)) * X ∈
        P.shapeSpan (Pi.single i 1 + v) ∧
      TensorProduct.map (P.specMap s F) (P.specMap s F)
        (Algebra.TensorProduct.comm k _ _ (Uq.comulSpec P.finite P.isGoodValue
          (Uq.deConciniKacSpecialization.E k P.C P.ζ i)) * X) =
      bichar P.gamma (Pi.single i 1) v •
        (Coalgebra.comul (R := k) (s.indicator F.x i) *
          TensorProduct.map (P.specMap s F) (P.specMap s F) X) := by
  induction hX using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    exact ⟨by rw [mul_add]; exact add_mem ha.1 hb.1,
      by simp only [mul_add, map_add, smul_add, ha.2, hb.2]⟩
  | smul r a _ ha =>
    exact ⟨by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha.1,
      by simp only [mul_smul_comm, map_smul, ha.2, smul_comm r]⟩
  | mem X hX =>
    obtain ⟨d, f, a, b, rfl, ha, hb, rfl⟩ := hX
    set q₀ := baseBraiding P.C P.ζ with hq₀
    have hγ := P.gamma_ne_zero
    have hpair : ((P.ζ ^ (-(RootDatum.rootLattice P.C).pairing i d) : kˣ) : k) =
        (bichar q₀ (⇑d) (Pi.single i 1))⁻¹ := by
      rw [bichar_single_right, zpow_neg, Units.val_inv_eq_inv_val]
      congr 1
      rw [show (RootDatum.rootLattice P.C).pairing i d =
        ∑ c, d c * ((P.C.d c : ℤ) * P.C.cartan c i) by
          conv_lhs => rw [← Finsupp.univ_sum_single d, map_sum]
          simp only [Uq.rootLattice_pairing_single]]
      simp only [hq₀, baseBraiding, ← Units.val_zpow_eq_zpow_val, ← Units.coe_prod, ← zpow_mul]
      congr 1
      have hz : ∀ (s : Finset ι) (n : ι → ℤ), P.ζ ^ (∑ c ∈ s, n c) = ∏ c ∈ s, P.ζ ^ n c := by
        intro s n
        induction s using Finset.induction_on <;> simp_all [zpow_add]
      rw [hz]
      exact Finset.prod_congr rfl fun c _ => by rw [mul_comm]
    have hsym : bichar P.q (⇑d) (Pi.single i 1) * bichar P.gamma (⇑d) (Pi.single i 1) =
        bichar q₀ (⇑d) (Pi.single i 1) * bichar P.gamma (Pi.single i 1) (⇑d) := by
      rw [bichar_single_right, bichar_single_right, bichar_single_right, bichar_single_left,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun c _ => by rw [← mul_zpow, ← mul_zpow, P.q_mul_gamma]
    have hx : ∀ {u : FreeAlgebra k ι} {g : ι → ℤ}, u ∈ freePiece k g →
        P.evalTwist s F (FreeAlgebra.ι k i * u) =
          bichar P.gamma (Pi.single i 1) g • (s.indicator F.x i * P.evalTwist s F u) :=
        fun {u g} hu => by
      simp only [evalTwist, LinearMap.comp_apply, AlgHom.toLinearMap_apply, twist_ι_mul, map_mul,
        scaleHom_of_mem _ (twist_mem_freePiece hu), map_smul, mul_smul_comm, bichar_single_left,
        FreeAlgebra.lift_ι_apply]
    have hΔ : Algebra.TensorProduct.comm k _ _ (Uq.comulSpec P.finite P.isGoodValue
          (Uq.deConciniKacSpecialization.E k P.C P.ζ i)) *
        ((Uq.deConciniKacSpecialization.K k P.C P.ζ d *
          toSpec P.C P.ζ a) ⊗ₜ[k] toSpec P.C P.ζ b) =
        (Uq.deConciniKacSpecialization.K k P.C P.ζ
            (Finsupp.single i 1 + d) * toSpec P.C P.ζ a) ⊗ₜ
          toSpec P.C P.ζ (FreeAlgebra.ι k i * b) +
        (bichar q₀ (⇑d) (Pi.single i 1))⁻¹ •
          ((Uq.deConciniKacSpecialization.K k P.C P.ζ d *
            toSpec P.C P.ζ (FreeAlgebra.ι k i * a)) ⊗ₜ[k] toSpec P.C P.ζ b) := by
      rw [Uq.comulSpec_E, LatticeDatum.rootLattice_root, map_add, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.comm_tmul, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← mul_assoc, spec_K_mul_K, ← mul_assoc,
        E_mul_spec_K, hpair, smul_mul_assoc, map_mul, map_mul, toSpec_ι, TensorProduct.smul_tmul',
        mul_assoc]
    have hmem₁ : (Uq.deConciniKacSpecialization.K k P.C P.ζ
        (Finsupp.single i 1 + d) * toSpec P.C P.ζ a) ⊗ₜ
          toSpec P.C P.ζ (FreeAlgebra.ι k i * b) ∈ P.shapeSpan (Pi.single i 1 + (⇑d + f)) :=
      Submodule.subset_span ⟨_, f, a, FreeAlgebra.ι k i * b,
        by rw [Finsupp.coe_add, Finsupp.single_eq_pi_single, add_assoc], ha,
        by rw [Finsupp.coe_add, Finsupp.single_eq_pi_single]
           exact mul_mem_freePiece (ι_mem_freePiece i) hb, rfl⟩
    have hmem₂ : (Uq.deConciniKacSpecialization.K k P.C P.ζ d *
        toSpec P.C P.ζ (FreeAlgebra.ι k i * a)) ⊗ₜ[k] toSpec P.C P.ζ b ∈
          P.shapeSpan (Pi.single i 1 + (⇑d + f)) :=
      Submodule.subset_span ⟨d, _, _, b, by rw [add_left_comm],
        mul_mem_freePiece (ι_mem_freePiece i) ha, hb, rfl⟩
    have hΔx : Coalgebra.comul (R := k) (s.indicator F.x i) =
        s.indicator F.x i ⊗ₜ[k] 1 + F.group (F.g i) ⊗ₜ s.indicator F.x i := by
      by_cases hi : i ∈ s <;> simp [hi, F.comul_x]
    have hcomm : ∀ Y : A,
        (F.group (degreeElt F.toDatum ⇑d) * (s.indicator F.x i * Y)) ⊗ₜ[k] P.evalTwist s F b =
          bichar P.q (⇑d) (Pi.single i 1) •
            ((s.indicator F.x i * (F.group (degreeElt F.toDatum ⇑d) * Y)) ⊗ₜ[k]
              P.evalTwist s F b) := by
      intro Y
      by_cases hi : i ∈ s
      · by_cases hd : ∀ a ∉ s, d a = 0
        · rw [Set.indicator_of_mem hi, ← mul_assoc, P.group_degreeElt_mul_x hq hd hi,
            smul_mul_assoc, mul_assoc, TensorProduct.smul_tmul']
        · obtain ⟨a, has, hda⟩ : ∃ a ∉ s, d a ≠ 0 := by push Not at hd; exact hd
          simp [evalTwist, lift_indicator_eq_zero s F.x (twist_mem_freePiece hb) has hda]
      · simp [hi]
    refine ⟨hΔ ▸ add_mem hmem₁ (Submodule.smul_mem _ _ hmem₂), ?_⟩
    have hgi : degreeElt F.toDatum (⇑(Finsupp.single i (1 : ℤ) + d)) =
        F.g i * degreeElt F.toDatum (⇑d) := by
      simp only [degreeElt, Finsupp.coe_add, Finsupp.single_eq_pi_single, Pi.add_apply, zpow_add,
        Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i (fun c _ hc => by simp [Pi.single_eq_of_ne hc]) (by simp)]
      simp
    rw [hΔ, map_add, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, P.specMap_toSpec hserre, P.specMap_toSpec hserre,
      P.specMap_K_mul_toSpec hserre, P.specMap_K_mul_toSpec hserre,
      P.specMap_K_mul_toSpec hserre, scaleHom_bichar_of_mem _ _ ha,
      scaleHom_bichar_of_mem _ _ ha,
      scaleHom_bichar_of_mem _ _ (mul_mem_freePiece (ι_mem_freePiece i) ha), hgi,
      Finsupp.coe_add, Finsupp.single_eq_pi_single, map_smul, map_smul, map_smul, hx hb, hx ha,
      hΔx, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul]
    simp only [mul_smul_comm, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul,
      smul_add, mul_assoc]
    rw [hcomm]
    simp only [smul_smul, mul_assoc, bichar_add_right hγ, bichar_add_left hγ]
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · congr 1
      have hne : bichar q₀ (⇑d) (Pi.single i 1) ≠ 0 :=
        bichar_ne_zero baseBraiding_ne_zero _ _
      field_simp
      linear_combination bichar P.gamma (Pi.single i 1) f * bichar P.gamma (⇑d) f * hsym
    · congr 1

/-- **The coproduct of a twisted evaluation is that of `U_ζ`.** -/
theorem comul_evalTwist (v : FreeAlgebra k ι) :
    Coalgebra.comul (R := k) (P.evalTwist s F v) =
      TensorProduct.map (P.specMap s F) (P.specMap s F) (Algebra.TensorProduct.comm k _ _
        (Uq.comulSpec P.finite P.isGoodValue (toSpec P.C P.ζ v))) := by
  suffices H : ∀ L : List ι, Algebra.TensorProduct.comm k _ _
        (Uq.comulSpec P.finite P.isGoodValue (toSpec P.C P.ζ (wordProd L))) ∈
          P.shapeSpan (wordDegree L) ∧
      Coalgebra.comul (R := k) (P.evalTwist s F (wordProd L)) =
        TensorProduct.map (P.specMap s F) (P.specMap s F) (Algebra.TensorProduct.comm k _ _
          (Uq.comulSpec P.finite P.isGoodValue (toSpec P.C P.ζ (wordProd L)))) by
    have hv : v ∈ (⨆ d, freePiece k d : Submodule k (FreeAlgebra k ι)) :=
      (iSup_freePiece (k := k) (ι := ι)).symm ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem d x hx =>
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨L, -, rfl⟩ := hy; exact (H L).2
      | zero => simp
      | add a b _ _ ha hb => simp only [map_add, ha, hb]
      | smul r a _ ha => simp only [map_smul, ha]
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
  intro L
  induction L with
  | nil =>
    refine ⟨?_, ?_⟩
    · rw [wordProd_nil, wordDegree_nil, map_one, map_one, map_one, Algebra.TensorProduct.one_def]
      refine Submodule.subset_span ⟨0, 0, 1, 1, by simp, one_mem_freePiece,
        by rw [Finsupp.coe_zero]; exact one_mem_freePiece, ?_⟩
      rw [spec_K_zero, map_one, one_mul]
    · have h1 : P.specMap s F 1 = 1 := by
        rw [← map_one (toSpec P.C P.ζ), P.specMap_toSpec hserre]
        simp [evalTwist]
      rw [wordProd_nil, show P.evalTwist s F 1 = 1 by simp [evalTwist], Bialgebra.comul_one,
        map_one, map_one, map_one, Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def,
        TensorProduct.map_tmul, h1]
  | cons i L ih =>
    obtain ⟨h1, h2⟩ := P.comm_comulSpec_E_mul hq hserre i ih.1
    rw [wordProd_cons, wordDegree_cons, map_mul, map_mul, map_mul, toSpec_ι]
    refine ⟨h1, ?_⟩
    rw [h2, ← ih.2, evalTwist, LinearMap.comp_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, twist_ι_mul,
      scaleHom_of_mem _ (twist_mem_freePiece (wordProd_mem_freePiece L)), mul_smul_comm, map_smul,
      map_smul, map_mul, Bialgebra.comul_mul, bichar_single_left, FreeAlgebra.lift_ι_apply]

omit hq hserre in
/-- The degree of an exponent in the root lattice. -/
theorem posWeight_apply (b : Fin P.w.length → ℕ) (i : ι) :
    Uq.posWeight P.C P.w b i = ((∑ t, b t * P.rootDegree t i : ℕ) : ℤ) := by
  rw [show Uq.posWeight P.C P.w b = ∑ t, b t • P.C.wordRoot P.w t from rfl, Finsupp.finsetSum_apply]
  push_cast
  simp [cast_rootDegree]

omit hq in
/-- The map on a coordinate of `Z₀`: a group element times a monomial in the powers. -/
theorem specMap_lCenterHom (μ : ι →₀ ℤ) (b : Fin P.w.length → ℕ) :
    ∃ c : k, P.specMap s F (Uq.lCenterHom P.finite P.one_lt P.odd P.coprime P.primitive P.longest
        (AddMonoidAlgebra.single (0, μ, b) 1)) =
      c • (F.group (degreeElt F.toDatum (⇑(P.l • μ))) *
        FreeAlgebra.lift k (s.indicator F.x) (P.monomial (P.l • b))) := by
  rw [Uq.lCenterHom_apply, Uq.coe_lCenterEquiv_single, one_smul, Prod.smul_mk, Prod.smul_mk,
    smul_zero, show Uq.specMonomial P.finite _ P.longest (0, P.l • μ, P.l • b) =
      Uq.deConciniKacSpecialization.K k P.C P.ζ (P.l • μ) *
        toSpec P.C P.ζ (P.baseMonomial (P.l • b)) by
      rw [toSpec_baseMonomial, K_mul_specMonomial_pos, add_zero],
    P.specMap_K_mul_toSpec hserre]
  obtain ⟨c, hc⟩ := P.exists_twist_baseMonomial (P.l • b)
  refine ⟨(∏ j, (∏ a, P.gamma a j ^ (P.l • μ) a) ^
    ((∑ t, (P.l • b) t * P.rootDegree t j : ℕ) : ℤ)) * c, ?_⟩
  rw [evalTwist, LinearMap.comp_apply, AlgHom.toLinearMap_apply, twist_scaleHom, hc, map_smul,
    scaleHom_of_mem _ (P.monomial_mem _), map_smul, map_smul, mul_smul_comm, mul_smul_comm,
    smul_smul, mul_comm]

/-- **The coproduct of a power of a root vector.** -/
theorem comul_lift_z_sub_mem [CharZero k] (hs : ∀ a b, P.C.cartan a b ≠ 0 → a ∈ s → b ∈ s)
    {r : Fin P.w.length} (hr : P.w.get r ∈ s) :
    Coalgebra.comul (R := k) (FreeAlgebra.lift k F.x (P.z r)) -
          FreeAlgebra.lift k F.x (P.z r) ⊗ₜ[k] 1 -
        F.group (degreeElt F.toDatum fun i => ((P.l * P.rootDegree r i : ℕ) : ℤ)) ⊗ₜ
          FreeAlgebra.lift k F.x (P.z r) ∈
      Submodule.span k {T | ∃ b c : Fin P.w.length → ℕ, b ≠ 0 ∧ c ≠ 0 ∧
        (∀ i, ∑ t, b t * P.rootDegree t i + ∑ t, c t * P.rootDegree t i = P.rootDegree r i) ∧
        T = (F.group (degreeElt F.toDatum fun i =>
            ((P.l * ∑ t, b t * P.rootDegree t i : ℕ) : ℤ)) *
              FreeAlgebra.lift k F.x (P.monomial (P.l • c))) ⊗ₜ[k]
          FreeAlgebra.lift k F.x (P.monomial (P.l • b))} := by
  set S := Submodule.span k {T | ∃ b c : Fin P.w.length → ℕ, b ≠ 0 ∧ c ≠ 0 ∧
        (∀ i, ∑ t, b t * P.rootDegree t i + ∑ t, c t * P.rootDegree t i = P.rootDegree r i) ∧
        T = (F.group (degreeElt F.toDatum fun i =>
            ((P.l * ∑ t, b t * P.rootDegree t i : ℕ) : ℤ)) *
              FreeAlgebra.lift k F.x (P.monomial (P.l • c))) ⊗ₜ[k]
          FreeAlgebra.lift k F.x (P.monomial (P.l • b))}
  have : NeZero P.l := ⟨by have := P.one_lt; omega⟩
  have hsupp : ∀ a ∉ s, P.rootDegree r a = 0 := fun a ha => by
    by_contra hne
    have hc : component P.C a = component P.C (P.w.get r) := component_of_wordRoot_ne_zero
      fun h => hne (by rw [rootDegree, h]; rfl)
    have := eq_of_component_eq (f := (· ∈ s)) (fun i j h => propext
      ⟨hs i j h, hs j i (cartan_ne_zero_symm h)⟩) hc
    exact ha (this.symm ▸ hr)
  have hz : FreeAlgebra.lift k (s.indicator F.x) (P.z r) = FreeAlgebra.lift k F.x (P.z r) :=
    lift_indicator_eq s F.x (pow_mem_freePiece (P.rootVector_mem r) P.l)
      fun a ha => by simp [hsupp a ha]
  set e := Uq.lCenterHom P.finite P.one_lt P.odd P.coprime P.primitive P.longest
  set χ := (LaurentCotangent.aug k (Fin P.w.length) ι (Fin P.w.length)).toLinearMap
  set g := F.group (degreeElt F.toDatum fun i => ((P.l * P.rootDegree r i : ℕ) : ℤ))
  set f := Uq.posMonomial k P.w (Pi.single r 1)
  set δ := P.C.wordRoot P.w r
  have hdeg : ∀ μ : ι →₀ ℤ, ∀ n : ι → ℕ, (∀ i, μ i = (n i : ℤ)) →
      ⇑(P.l • μ) = fun i => ((P.l * n i : ℕ) : ℤ) := fun μ n h => funext fun i => by
    simp [h i]
  -- the value of `z r` in the coordinates
  obtain ⟨c₀, hc₀⟩ := exists_twist_pow P.gamma_ne_zero (P.baseRootVector_mem r) P.l
  have hf : e f = toSpec P.C P.ζ (P.baseRootVector r ^ P.l) := by
    rw [map_pow, toSpec_baseRootVector]
    exact Uq.coe_lCenterEquiv_pos P.finite P.one_lt P.odd P.coprime P.primitive P.longest r
  have hΨf : P.specMap s F (e f) = (c₀ : k) • FreeAlgebra.lift k F.x (P.z r) := by
    rw [hf, P.specMap_toSpec hserre, evalTwist, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      hc₀, map_smul, ← hz]
    rfl
  let M : (AddMonoidAlgebra k ((Fin P.w.length → ℕ) × (ι →₀ ℤ) × (Fin P.w.length → ℕ)) ⊗[k]
      AddMonoidAlgebra k ((Fin P.w.length → ℕ) × (ι →₀ ℤ) × (Fin P.w.length → ℕ))) →ₗ[k]
        A ⊗[k] A :=
    TensorProduct.map (P.specMap s F ∘ₗ e.toLinearMap) (P.specMap s F ∘ₗ e.toLinearMap) ∘ₗ
      (TensorProduct.comm k _ _).toLinearMap
  have hM : ∀ X, M X = TensorProduct.map (P.specMap s F) (P.specMap s F)
      (Algebra.TensorProduct.comm k _ _ (Algebra.TensorProduct.map e e X)) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [M]
    | add a b ha hb => simp only [map_add, ha, hb]
  have key : ∀ X ∈ Uq.posShape k P.C P.w δ,
      M X - P.specMap s F (e (InfinitesimalTranslation.contractLeft χ X)) ⊗ₜ[k] 1 -
        g ⊗ₜ P.specMap s F (e (InfinitesimalTranslation.contractRight χ X)) ∈ S := by
    intro X hX
    induction hX using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
      convert add_mem ha hb using 1
      abel
    | smul t a _ ha =>
      simp only [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_sub]
      exact Submodule.smul_mem _ t ha
    | mem X hX =>
      obtain ⟨b, b', hbb, rfl⟩ := hX
      have hone : P.specMap s F (e 1) = 1 := by
        rw [map_one, ← map_one (toSpec P.C P.ζ), P.specMap_toSpec hserre]
        simp [evalTwist]
      have hχ : ∀ (μ : ι →₀ ℤ) (c : Fin P.w.length → ℕ),
          χ (AddMonoidAlgebra.single (0, μ, c) 1) = if c = 0 then 1 else 0 := fun μ c => by
        simp [χ, LaurentCotangent.aug_single]
      simp only [InfinitesimalTranslation.contractLeft_tmul,
        InfinitesimalTranslation.contractRight_tmul, Uq.posMonomial, hχ, M, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply]
      by_cases hb : b = 0
      · have hb' : b' ≠ 0 := by
          rintro rfl
          rw [hb, map_zero, add_zero] at hbb
          exact P.C.wordRoot_ne_zero P.w r hbb.symm
        subst hb
        rw [if_pos rfl, if_neg hb', one_smul, zero_smul]
        simp only [map_zero, TensorProduct.tmul_zero, sub_zero]
        rw [show (AddMonoidAlgebra.single ((0 : Fin P.w.length → ℕ), (0 : ι →₀ ℤ),
          (0 : Fin P.w.length → ℕ)) (1 : k)) = 1 from rfl, hone, sub_self]
        exact zero_mem _
      rw [if_neg hb, zero_smul]
      simp only [map_zero, TensorProduct.zero_tmul, sub_zero]
      by_cases hb' : b' = 0
      · subst hb'
        rw [map_zero, add_zero] at hbb
        rw [if_pos rfl, one_smul, hbb]
        have hg : P.specMap s F (e (AddMonoidAlgebra.single
            ((0 : Fin P.w.length → ℕ), δ, (0 : Fin P.w.length → ℕ)) 1)) = g := by
          rw [Uq.lCenterHom_apply, Uq.coe_lCenterEquiv_torus,
            ← mul_one (Uq.deConciniKacSpecialization.K k P.C P.ζ _),
            ← map_one (toSpec P.C P.ζ), P.specMap_K_mul_toSpec hserre]
          rw [map_one, show P.evalTwist s F 1 = 1 by simp [evalTwist], mul_one]
          refine congrArg (fun v => F.group (degreeElt F.toDatum v)) ?_
          rw [natCast_zsmul]
          exact hdeg _ _ fun i => (P.cast_rootDegree r i).symm
        rw [hg, sub_self]
        exact zero_mem _
      rw [if_neg hb', zero_smul]
      simp only [map_zero, TensorProduct.tmul_zero, sub_zero]
      obtain ⟨t, ht⟩ := P.specMap_lCenterHom hserre (Uq.posWeight P.C P.w b) b'
      obtain ⟨t', ht'⟩ := P.specMap_lCenterHom hserre 0 b
      rw [ht, ht', ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨b, b', hb, hb', fun i => ?_, ?_⟩))
      · have h := DFunLike.congr_fun hbb i
        rw [Finsupp.add_apply, P.posWeight_apply, P.posWeight_apply, ← P.cast_rootDegree] at h
        exact_mod_cast h
      · have hm : ∀ f : Fin P.w.length → ℕ,
            (∀ i, ∑ t, f t * P.rootDegree t i ≤ P.rootDegree r i) →
            FreeAlgebra.lift k (s.indicator F.x) (P.monomial (P.l • f)) =
              FreeAlgebra.lift k F.x (P.monomial (P.l • f)) := fun f hf =>
          lift_indicator_eq s F.x (P.monomial_mem _) fun a ha => by
            simp [mul_assoc, ← Finset.mul_sum, Nat.le_zero.1 ((hf a).trans_eq (hsupp a ha))]
        have hle : ∀ i, ∑ t, b t * P.rootDegree t i + ∑ t, b' t * P.rootDegree t i =
            P.rootDegree r i := fun i => by
          have h := DFunLike.congr_fun hbb i
          rw [Finsupp.add_apply, P.posWeight_apply, P.posWeight_apply, ← P.cast_rootDegree] at h
          exact_mod_cast h
        rw [hdeg _ _ (P.posWeight_apply b), hm b fun i => (hle i) ▸ Nat.le_add_right _ _,
          hm b' fun i => (hle i) ▸ Nat.le_add_left _ _]
        simp [degreeElt]
  have hδ : Uq.posWeight P.C P.w (Pi.single r 1) = δ := by
    rw [Uq.posWeight_single, one_smul]
  have h := key _ (hδ ▸ Uq.lCenterComul_posMonomial_mem P.finite P.one_lt P.odd P.coprime
    P.primitive P.longest (Pi.single r 1))
  rw [Uq.contractLeft_aug_lCenterComul, Uq.contractRight_aug_lCenterComul, hM,
    Uq.map_lCenterComul, hf, ← P.comul_evalTwist hq hserre, ← hf, hΨf] at h
  rw [evalTwist, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hc₀, map_smul,
    show twist P.gamma (P.baseRootVector r) ^ P.l = P.z r from rfl, hz, map_smul,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_sub, ← smul_sub] at h
  exact (Submodule.smul_mem_iff _ (Units.ne_zero c₀)).1 h

end PositiveDatum

end GarsideBaxter.FiniteGeneration.Pointed
