import Canon.Lemmas.ComplementaryLemmas.HarishChandra.AbelianPair
import Canon.Lemmas.ComplementaryLemmas.HarishChandraDatum
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Additive
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Comodule
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Subgroup
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Subquotient
import Canon.RepresentationTheory.GeometricLanglands.Whittaker.KazhdanKostant
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Nilpotent.Basic

attribute [local instance 100] LieRing.ofAssociativeRing

namespace KazhdanKostantSanity

open LieAlgebra HopfAlgebra Polynomial TensorProduct
open LieAlgebra.ProfiniteHarishChandraDatum.KazhdanKostantDatum ComplementaryLemmas.KazhdanKostant

/-- Over an infinite field two distinct integer powers differ at some unit. -/
theorem exists_units_zpow_ne {k : Type*} [Field k] [Infinite k] {n N : ℤ} (hnN : n ≠ N) :
    ∃ t : kˣ, ((t ^ n : kˣ) : k) ≠ ((t ^ N : kˣ) : k) := by
  classical
  have hd : 0 < (n - N).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hnN)
  obtain ⟨t0, ht0⟩ :=
    Infinite.exists_notMem_finset ((nthRoots (n - N).natAbs (1 : k)).toFinset ∪ {0})
  simp only [Finset.mem_union, Multiset.mem_toFinset, mem_nthRoots hd, Finset.mem_singleton,
    not_or] at ht0
  refine ⟨Units.mk0 t0 ht0.2, fun heq => ht0.1 ?_⟩
  have h1 : (Units.mk0 t0 ht0.2) ^ (n - N) = 1 := by
    rw [zpow_sub, Units.ext heq, mul_inv_cancel]
  have h2 := congrArg (fun u : kˣ => (u : k)) ((pow_natAbs_eq_one).mpr h1)
  simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using h2

section General

variable {k h : Type*} [Field k] [Infinite k] [LieRing h] [LieAlgebra k h] {K ι : Type*}
  [Group K] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
  {D : ProfiniteHarishChandraDatum k h K ι} {E : D.KazhdanKostantDatum}
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule h V] [LieModule k h V]

/-- The weights of a Kazhdan–Kostant datum are well defined: the weight spaces `h(m)` and `h(n)`
of distinct weights meet in `0` (over an infinite field; over `ZMod 2` every `h(m)` may be `h`). -/
theorem disjoint_weight (E : D.KazhdanKostantDatum) {m n : ℤ} (hmn : m ≠ n) :
    Disjoint (E.weight m) (E.weight n) := by
  rw [Submodule.disjoint_def]
  intro x hm hn
  obtain ⟨t, ht⟩ := exists_units_zpow_ne (k := k) hmn
  have h2 : (((t ^ m : kˣ) : k) - ((t ^ n : kˣ) : k)) • x = 0 := by
    rw [sub_smul, ← E.act_of_mem_weight t m x hm, ← E.act_of_mem_weight t n x hn, sub_self]
  exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ht)

/-- A `t ↦ t^N` eigenvector of the `𝔾ₘ`-action on an object lies in the weight space `V(N)`. -/
theorem mem_grading_of_gm_eq (M : E.GradedModule V) {N : ℤ} {w : V}
    (hw : ∀ t : kˣ, M.gm t w = ((t ^ N : kˣ) : k) • w) : w ∈ M.grading N := by
  classical
  let _ : DirectSum.Decomposition M.grading := M.isInternal.chooseDecomposition
  have key : ∀ (t : kˣ) (n : ℤ) (x : V), (DirectSum.decompose M.grading (M.gm t x) n : V)
      = ((t ^ n : kˣ) : k) • (DirectSum.decompose M.grading x n : V) := by
    intro t n x
    induction x using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp only [map_zero, DirectSum.decompose_zero, DirectSum.zero_apply,
        ZeroMemClass.coe_zero, smul_zero]
    | @homogeneous i y =>
      rw [M.gm_of_mem t i y y.2]
      by_cases hin : i = n
      · subst hin
        rw [DirectSum.decompose_of_mem_same _ (Submodule.smul_mem _ _ y.2),
          DirectSum.decompose_of_mem_same _ y.2]
      · rw [DirectSum.decompose_of_mem_ne _ (Submodule.smul_mem _ _ y.2) hin,
          DirectSum.decompose_of_mem_ne _ y.2 hin, smul_zero]
    | add x y hx hy =>
      rw [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy,
        DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, smul_add]
  have hzero : ∀ n, n ≠ N → (DirectSum.decompose M.grading w n : V) = 0 := by
    intro n hnN
    obtain ⟨t, ht⟩ := exists_units_zpow_ne (k := k) hnN
    have h1 := key t n w
    rw [hw t, DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul] at h1
    have h2 : (((t ^ n : kˣ) : k) - ((t ^ N : kˣ) : k)) •
        (DirectSum.decompose M.grading w n : V) = 0 := by
      rw [sub_smul, ← h1, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ht)
  rw [← DirectSum.sum_support_decompose M.grading w]
  refine Submodule.sum_mem _ fun n _ => ?_
  by_cases hn : n = N
  · subst hn
    exact (DirectSum.decompose M.grading w n).2
  · rw [hzero n hn]
    exact zero_mem _

/-- The action of `h` on an object is graded: `⁅h(m), V(n)⁆ ⊆ V(m + n)`. -/
theorem lie_mem_grading_add (M : E.GradedModule V) {m n : ℤ}
    {x : h} (hx : x ∈ E.weight m) {v : V} (hv : v ∈ M.grading n) :
    ⁅x, v⁆ ∈ M.grading (m + n) := by
  refine mem_grading_of_gm_eq M fun t => ?_
  rw [M.gm_lie, E.act_of_mem_weight t m x hx, M.gm_of_mem t n v hv, smul_lie, lie_smul,
    smul_smul, ← Units.val_mul, ← zpow_add]

/-- `𝔾ₘ` acts by `t ↦ tᵐ` on the elements of weight `m` of the Lie algebra of `K`. -/
theorem onLie_of_mem_weight (E : D.KazhdanKostantDatum) {m : ℤ}
    {ξ : PointDerivation k D.pair.regular.Ring} (hξ : (D.pair.lieEquiv ξ : h) ∈ E.weight m)
    (t : kˣ) :
    E.actK.onLie t ξ = ((t ^ m : kˣ) : k) • ξ := by
  refine D.pair.lieEquiv.injective (Subtype.ext ?_)
  exact ((E.act_lieEquiv t ξ).symm.trans (E.act_of_mem_weight t m _ hξ)).trans
    (congrArg Subtype.val (map_smul D.pair.lieEquiv ((t ^ m : kˣ) : k) ξ)).symm

/-- The derivative of the action of `K` is graded. -/
theorem derivative_mem_grading_add (M : E.GradedModule V) {m n : ℤ}
    {ξ : PointDerivation k D.pair.regular.Ring} (hξ : (D.pair.lieEquiv ξ : h) ∈ E.weight m) {v : V}
    (hv : v ∈ M.grading n) : M.derivative ξ v ∈ M.grading (m + n) := by
  refine mem_grading_of_gm_eq M fun t => ?_
  have e := M.isAlgebraic.map_derivative
    (M.isAlgebraic.comp_hom (E.actK.toHom t).toMonoidHom (E.actK.comp_mem t)) (M.gm t)
    (fun κ w => M.gm_rep t κ w) ξ v
  refine e.trans ?_
  change M.derivative (E.actK.onLie t ξ) (M.gm t v) = _
  rw [onLie_of_mem_weight E hξ, M.isAlgebraic.map_smul, M.gm_of_mem t n v hv, map_smul,
    LinearMap.smul_apply, smul_smul, mul_comm, ← Units.val_mul, ← zpow_add]

/-- In the module twisted by `ψ` an element of `𝔨` acts by the derivative of `K` plus `ψ`. -/
theorem lie_mk (M : E.GradedModule V) (ξ : PointDerivation k D.pair.regular.Ring) (v : V) :
    ⁅(D.pair.lieEquiv ξ : h), LieSubmodule.Quotient.mk' (relations M) v⁆ -
      lieCharacter E ξ • LieSubmodule.Quotient.mk' (relations M) v =
        LieSubmodule.Quotient.mk' (relations M) (M.derivative ξ v) := by
  have h : ⁅(D.pair.lieEquiv ξ : h), v⁆ - (M.derivative ξ v + lieCharacter E ξ • v) ∈ relations M :=
    LieSubmodule.subset_lieSpan ⟨ξ, v, rfl⟩
  rw [← LieSubmodule.Quotient.mk_eq_zero, map_sub, map_add, map_smul, LieModuleHom.map_lie,
    sub_eq_zero] at h
  rw [h, add_sub_cancel_right]

/-- **The Kazhdan–Kostant filtration**: an element `ξ` of `𝔨` of weight `-1` acts on the graded
pieces by the number `ψ(ξ)`. -/
theorem lie_sub_smul_mem_kkFiltration (M : E.GradedModule V)
    {ξ : PointDerivation k D.pair.regular.Ring} (hξ : (D.pair.lieEquiv ξ : h) ∈ E.weight (-1))
    (p : ℤ) (v : V ⧸ relations M) (hv : v ∈ M.kkFiltration p) :
    ⁅(D.pair.lieEquiv ξ : h), v⁆ - lieCharacter E ξ • v ∈ M.kkFiltration (p - 1) := by
  obtain ⟨w, hw, rfl⟩ := hv
  change ⁅(D.pair.lieEquiv ξ : h), LieSubmodule.Quotient.mk' (relations M) w⁆ -
      lieCharacter E ξ • LieSubmodule.Quotient.mk' (relations M) w ∈ _
  rw [lie_mk]
  refine Submodule.mem_map_of_mem ?_
  induction hw using Submodule.iSup_induction' with
  | mem n y hy =>
    refine Submodule.mem_iSup_of_mem (-1 + n) ⟨?_, derivative_mem_grading_add M hξ hy.2⟩
    rw [show p - 1 - (-1 + n) = p - n by ring]
    exact M.isAlgebraic.derivative_mem (fun κ => M.rep_mem κ _) ξ hy.1
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz

/-- An element of `h` of weight `m` raises the degree of the Kazhdan–Kostant filtration by
`m + 1`. -/
theorem lie_mem_kkFiltration (M : E.GradedModule V) {m p : ℤ}
    {x : h} (hx : x ∈ E.weight m) (v : V ⧸ relations M) (hv : v ∈ M.kkFiltration p) :
    ⁅x, v⁆ ∈ M.kkFiltration (p + m + 1) := by
  obtain ⟨w, hw, rfl⟩ := hv
  refine ⟨⁅x, w⁆, ?_, LieModuleHom.map_lie _ _ _⟩
  induction hw using Submodule.iSup_induction' with
  | mem n y hy =>
    refine Submodule.mem_iSup_of_mem (m + n) ⟨?_, lie_mem_grading_add M hx hy.2⟩
    rw [show p + m + 1 - (m + n) = p - n + 1 by ring]
    exact M.lie_mem x (p - n) y hy.1
  | zero => rw [lie_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [lie_add]; exact add_mem hy hz

/-- The character `ψ` vanishes on the elements of `𝔨` of weight other than `-1`. -/
theorem lieCharacter_eq_zero (E : D.KazhdanKostantDatum) {m : ℤ} (hm : m ≠ -1)
    {ξ : PointDerivation k D.pair.regular.Ring} (hξ : (D.pair.lieEquiv ξ : h) ∈ E.weight m) :
    lieCharacter E ξ = 0 := by
  obtain ⟨t, ht⟩ := exists_units_zpow_ne (k := k) hm
  have h1 : lieCharacter E (E.actK.onLie t ξ) = ((t ^ (-1 : ℤ) : kˣ) : k) * lieCharacter E ξ := by
    have e : ComplementaryLemmas.RegularFunctions.comap (E.actK.toHom t).toMonoidHom (E.actK.comp_mem t)
        (D.pair.regular.toRing _ E.psi_mem) =
          ((t ^ (-1 : ℤ) : kˣ) : k) • (D.pair.regular.toRing _ E.psi_mem) :=
      ComplementaryLemmas.RegularFunctions.Ring.ext fun κ => by
        rw [zpow_neg_one, map_smul]
        exact E.psi_actK t κ
    exact (congrArg (PointDerivation.toForm k _ ξ) e).trans (map_smul _ _ _)
  rw [onLie_of_mem_weight E hξ, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 ht)

/-- The derivative of a character is invariant under the adjoint action. -/
theorem lieCharacter_adjoint (E : D.KazhdanKostantDatum) (κ : K)
    (ξ : PointDerivation k D.pair.regular.Ring) :
    lieCharacter E (PointDerivation.adjoint (D.pair.regular.eval κ) ξ) = lieCharacter E ξ := by
  refine (PointDerivation.adjoint_apply _ _ _).trans (congrArg (PointDerivation.toForm k _ ξ) ?_)
  refine ComplementaryLemmas.RegularFunctions.Ring.ext fun x => ?_
  rw [ComplementaryLemmas.RegularFunctions.eval_pointConjugation]
  exact congrArg Multiplicative.toAdd (show E.psi (κ * x * κ⁻¹) = E.psi x by
    rw [map_mul, map_mul, map_inv, mul_comm (E.psi κ), mul_inv_cancel_right])

/-- The relations are stable under `K`. -/
theorem relations_le_comap (M : E.GradedModule V) (κ : K) :
    (relations M : Submodule k V) ≤ (relations M : Submodule k V).comap (M.rep κ) := by
  intro w hw
  change w ∈ LieSubmodule.lieSpan k h _ at hw
  change M.rep κ w ∈ relations M
  induction hw using LieSubmodule.lieSpan_induction with
  | mem w hw =>
    obtain ⟨ξ, v, rfl⟩ := hw
    refine LieSubmodule.subset_lieSpan
      ⟨PointDerivation.adjoint (D.pair.regular.eval κ) ξ, M.rep κ v, ?_⟩
    rw [map_sub, map_add, map_smul, M.rep_lie, M.isAlgebraic.apply_derivative, lieCharacter_adjoint,
      D.pair.lieEquiv_adjoint]
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
  | smul a v _ hv => rw [map_smul]; exact (relations M).smul_mem a hv
  | lie x v _ hv => rw [M.rep_lie]; exact (relations M).lie_mem hv

/-- The quotient of `V` by the relations is an object of `h-mod^{K,ψ}`: the group `K` acts
algebraically on it, compatibly with `h`, and the derivative of `ξ` in the Lie algebra of `K` is the
action of `ξ` minus the number `ψ(ξ)`. -/
theorem exists_twisted (M : E.GradedModule V) :
    ∃ ρ : Representation k K (V ⧸ relations M),
      D.pair.regular.IsAlgebraic ρ (fun ξ =>
        LieModule.toEnd k h (V ⧸ relations M) (D.pair.lieEquiv ξ) - lieCharacter E ξ • 1) ∧
      (∀ κ (x : h) v, ρ κ ⁅x, v⁆ = ⁅(D.pair.Ad κ : Module.End k h) x, ρ κ v⁆) ∧
      ∀ κ v, ρ κ (LieSubmodule.Quotient.mk' (relations M) v) =
        LieSubmodule.Quotient.mk' (relations M) (M.rep κ v) := by
  refine ⟨M.rep.quotient _ (relations_le_comap M), ?_, ?_, fun _ _ => rfl⟩
  · refine M.isAlgebraic.of_surjective (LieSubmodule.Quotient.mk' (relations M)).toLinearMap
      (LieSubmodule.Quotient.surjective_mk' _) (fun _ _ => rfl) fun ξ v => ?_
    exact (lie_mk M ξ v).symm
  · intro κ x v
    obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ v
    exact congrArg (LieSubmodule.Quotient.mk' (relations M)) (M.rep_lie κ x v)

/-- On a strongly equivariant module, for the trivial character, there are no relations. -/
theorem relations_eq_bot (M : E.GradedModule V) (hψ : lieCharacter E = 0)
    (hM : ∀ ξ (v : V), ⁅(D.pair.lieEquiv ξ : h), v⁆ = M.derivative ξ v) : relations M = ⊥ := by
  rw [eq_bot_iff]
  refine LieSubmodule.lieSpan_le.2 ?_
  rintro _ ⟨ξ, v, rfl⟩
  rw [hM, hψ, LinearMap.zero_apply, zero_smul, add_zero, sub_self]
  exact zero_mem _

/-- The bifiltration induces the PBW filtration: `⨆_b F_{a,b} V_ψ` is the image of `F_a V`. -/
theorem iSup_bifiltration (M : E.GradedModule V) (a : ℤ) :
    ⨆ b, M.bifiltration a b =
      (M.filt a).map (LieSubmodule.Quotient.mk' (relations M)).toLinearMap := by
  simp only [GradedModule.bifiltration, ← Submodule.map_iSup]
  congr 1
  refine le_antisymm (iSup_le fun b => iSup_le fun n => inf_le_left.trans inf_le_left) ?_
  refine (M.filt_le a).trans (iSup_le fun n => le_iSup_of_le (a + n) (le_iSup_of_le n ?_))
  rw [add_sub_cancel_right, inf_idem]

/-- The bifiltration induces the Kazhdan–Kostant filtration: `⨆_a F_{a,b} V_ψ = F^{KK}_b V_ψ`. -/
theorem iSup_bifiltration_eq_kkFiltration (M : E.GradedModule V) (b : ℤ) :
    ⨆ a, M.bifiltration a b = M.kkFiltration b := by
  simp only [GradedModule.bifiltration, GradedModule.kkFiltration, ← Submodule.map_iSup]
  congr 1
  refine le_antisymm (iSup_le fun a => iSup_le fun n => le_iSup_of_le n ?_)
    (iSup_le fun n => fun v hv => ?_)
  · exact inf_le_inf_right _ inf_le_right
  · exact Submodule.mem_iSup_of_mem (b - n) (Submodule.mem_iSup_of_mem n ⟨⟨hv.1, hv.1⟩, hv.2⟩)

/-- A vector of PBW degree `d` and weight `n` gives one of Kazhdan–Kostant degree `d + n`. -/
theorem mk_mem_kkFiltration (M : E.GradedModule V) (d n : ℤ) (v : V) (hd : v ∈ M.filt d)
    (hn : v ∈ M.grading n) :
    LieSubmodule.Quotient.mk' (relations M) v ∈ M.kkFiltration (d + n) :=
  Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem n
    ⟨by rwa [add_sub_cancel_right], hn⟩)

/-- The derivative of `κ (x v) = (Ad κ x)(κ v)`. -/
theorem derivative_lie [FiniteDimensional k h] (M : E.GradedModule V)
    (ξ : PointDerivation k D.pair.regular.Ring) (x : h) (v : V) :
    M.derivative ξ ⁅x, v⁆ = ⁅⁅(D.pair.lieEquiv ξ : h), x⁆, v⁆ + ⁅x, M.derivative ξ v⁆ := by
  have e := (D.pair.isAlgebraic_Ad.tprod M.isAlgebraic).map_derivative M.isAlgebraic
    (TensorProduct.lift (LieModule.toEnd k h V : h →ₗ[k] Module.End k V)) (fun κ z => ?_) ξ
      (x ⊗ₜ[k] v)
  · exact e.symm
  · induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x v => exact (M.rep_lie κ x v).symm
    | add y z hy hz => simp only [map_add, hy, hz]

/-- For `h` of finite dimension and a module that is strongly equivariant for the kernel of `ψ ≠ 0`,
the module twisted by `ψ` and its bifiltration are the Whittaker coinvariants of a category with an
action of `𝔾ₐ` and their bifiltration. -/
theorem exists_filteredWeakGaModule [FiniteDimensional k h] (M : E.GradedModule V)
    (hM : ∀ ξ, lieCharacter E ξ = 0 → ∀ v : V, ⁅(D.pair.lieEquiv ξ : h), v⁆ = M.derivative ξ v)
    {ξ : PointDerivation k D.pair.regular.Ring} (hξ : (D.pair.lieEquiv ξ : h) ∈ E.weight (-1))
    (hψ : lieCharacter E ξ = 1) :
    ∃ N : FilteredWeakGaModule k V, N.filt = M.filt ∧ N.grading = M.grading ∧
      N.whittakerKernel = relations M ∧ ∀ a b v,
        N.whittakerKernel.mkQ v ∈ N.whittakerBifiltration a b ↔
          LieSubmodule.Quotient.mk' (relations M) v ∈ M.bifiltration a b := by
  let N : FilteredWeakGaModule k V :=
    { lie := LieModule.toEnd k h V (D.pair.lieEquiv ξ) - M.derivative ξ
      grading := M.grading
      isInternal := M.isInternal
      filt := M.filt
      mono := M.mono
      filt_le := M.filt_le
      lie_mem_grading := fun n v hv => by
        rw [sub_eq_neg_add n]
        exact sub_mem (lie_mem_grading_add M hξ hv) (derivative_mem_grading_add M hξ hv)
      lie_mem_filt := fun p v hv => sub_mem (M.lie_mem _ p v hv)
        (M.mono (by omega) (M.isAlgebraic.derivative_mem (fun κ => M.rep_mem κ p) ξ hv)) }
  have hN (v : V) : (N.lie - 1) v = ⁅(D.pair.lieEquiv ξ : h), v⁆ - M.derivative ξ v - v := rfl
  let L : LieSubmodule k h V :=
    { LinearMap.range (N.lie - 1) with
      lie_mem := by
        rintro y _ ⟨v, rfl⟩
        refine ⟨⁅y, v⁆, ?_⟩
        rw [hN, hN, derivative_lie, lie_sub, lie_sub, leibniz_lie, add_sub_add_left_eq_sub] }
  have hker : N.whittakerKernel = relations M := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine LieSubmodule.subset_lieSpan ⟨ξ, v, ?_⟩
      rw [hψ, one_smul, hN, sub_sub]
    · change relations M ≤ L
      refine LieSubmodule.lieSpan_le.2 ?_
      rintro _ ⟨η, v, rfl⟩
      refine ⟨lieCharacter E η • v, ?_⟩
      obtain ⟨ζ, c, hζ, rfl⟩ : ∃ ζ c, lieCharacter E ζ = 0 ∧ η = ζ + c • ξ :=
        ⟨η - lieCharacter E η • ξ, lieCharacter E η,
          by rw [map_sub, map_smul, hψ, smul_eq_mul, mul_one, sub_self], (sub_add_cancel _ _).symm⟩
      have e : (D.pair.lieEquiv (ζ + c • ξ) : h) =
          D.pair.lieEquiv ζ + c • (D.pair.lieEquiv ξ : h) := by
        rw [map_add, map_smul]
        rfl
      rw [hN, map_add, map_smul, hζ, hψ, zero_add, smul_eq_mul, mul_one, e, add_lie, hM ζ hζ,
        M.isAlgebraic.map_add, M.isAlgebraic.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        map_smul, smul_lie, lie_smul]
      abel
  refine ⟨N, rfl, rfl, hker, fun a b v => ?_⟩
  have h₁ (w : V) : N.whittakerKernel.mkQ w = N.whittakerKernel.mkQ v ↔ w - v ∈ relations M := by
    rw [← LieSubmodule.mem_toSubmodule, ← hker]
    exact Submodule.Quotient.eq _
  have h₂ (w : V) : LieSubmodule.Quotient.mk' (relations M) w =
      LieSubmodule.Quotient.mk' (relations M) v ↔ w - v ∈ relations M := Submodule.Quotient.eq _
  exact exists_congr fun w => and_congr_right fun _ => (h₁ w).trans (h₂ w).symm

end General

section AdditiveGroup

open ComplementaryLemmas ComplementaryLemmas.RegularFunctions ComplementaryLemmas.HarishChandraPair

/-- The bracket of the abelian `ℚ` vanishes. -/
theorem bracket_eq_zero (x y : ℚ) : ⁅x, y⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

/-- The pair `(Lie 𝔾ₐ, 𝔾ₐ)`. -/
noncomputable def gaDatum : ProfiniteHarishChandraDatum ℚ ℚ (Multiplicative ℚ) Unit :=
  finiteDatum (abelianPair (additive ℚ) (additiveLieEquiv ℚ))

/-- `𝔾ₘ` acts on `𝔾ₐ` by inverse homotheties. -/
noncomputable def invHomothety : (additive ℚ).GmAction where
  toHom :=
    { toFun t := AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv ℚ t⁻¹)
      map_one' := MulEquiv.ext fun κ => by simp
      map_mul' s t := MulEquiv.ext fun κ => by
        refine congrArg Multiplicative.ofAdd ?_
        change ((s * t)⁻¹ : ℚˣ) • κ.toAdd = (s⁻¹ : ℚˣ) • (t⁻¹ : ℚˣ) • κ.toAdd
        rw [smul_smul, mul_inv] }
  exists_eq_sum f hf := by
    obtain ⟨p, hp⟩ := (aeval_additiveCoordinate_bijective (k := ℚ)).2 ((additive ℚ).toRing f hf)
    refine ⟨p.natDegree + 1, fun i => -((i : ℕ) : ℤ), fun i =>
      ⟨fun κ => p.coeff i * κ.toAdd ^ (i : ℕ), ?_⟩, fun t κ => ?_⟩
    · exact (additive ℚ).toSubalgebra.smul_mem (pow_mem (toAdd_mem_additive ℚ) _) (p.coeff i)
    · have h (x : Multiplicative ℚ) : f x = p.eval x.toAdd := by
        rw [← eval_aeval_additiveCoordinate, hp]
        rfl
      rw [h, eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range fun i => p.coeff i * _ ^ i]
      refine Finset.sum_congr rfl fun i _ => ?_
      change p.coeff i * ((t⁻¹ : ℚˣ) • κ.toAdd) ^ (i : ℕ) =
        ((t ^ (-((i : ℕ) : ℤ)) : ℚˣ) : ℚ) * (p.coeff i * κ.toAdd ^ (i : ℕ))
      rw [Units.smul_def, smul_eq_mul, mul_pow, zpow_neg, zpow_natCast, ← inv_pow,
        Units.val_pow_eq_pow_val]
      ring

/-- `t` acts on `Lie 𝔾ₐ = ℚ` by `t⁻¹`. -/
noncomputable def invHom : ℚˣ →* (Module.End ℚ ℚ)ˣ :=
  (Units.map (algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom).comp invMonoidHom

/-- The character `κ ↦ c κ` of `𝔾ₐ`, with `𝔾ₘ` acting by inverse homotheties. -/
noncomputable def gaKKDatum (c : ℚ) : gaDatum.KazhdanKostantDatum where
  act := invHom
  act_lie _ _ _ := by simp only [bracket_eq_zero, map_zero]
  weight m := if m = -1 then ⊤ else ⊥
  act_of_mem_weight t m x hx := by
    split_ifs at hx with hm
    · rw [hm, zpow_neg_one]
      rfl
    · rw [(Submodule.mem_bot ℚ).1 hx, map_zero, smul_zero]
  act_mem_ideal _ _ x hx := by
    change x ∈ (⊥ : LieIdeal ℚ ℚ) at hx
    rw [(LieSubmodule.mem_bot x).1 hx, map_zero]
    exact zero_mem _
  iSup_weight_sup_ideal _ := eq_top_iff.2 (le_sup_of_le_left (le_iSup_of_le (-1) (by simp)))
  actK := invHomothety
  actK_mem_subgroup _ t κ hκ := by
    change κ ∈ (⊥ : Subgroup _) at hκ
    rw [Subgroup.mem_bot.1 hκ, map_one]
    exact one_mem _
  act_Ad _ _ _ := rfl
  act_lieEquiv t ξ := by
    have e : comap (invHomothety.toHom t).toMonoidHom (invHomothety.comp_mem t)
        (additiveCoordinate ℚ) = ((t⁻¹ : ℚˣ) : ℚ) • additiveCoordinate ℚ :=
      ComplementaryLemmas.RegularFunctions.Ring.ext fun κ => rfl
    exact ((congrArg (PointDerivation.toForm ℚ _ ξ) e).trans (map_smul _ _ _)).symm
  psi := AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft c)
  psi_mem := (additive ℚ).toSubalgebra.smul_mem (toAdd_mem_additive ℚ) c
  psi_actK t κ := mul_left_comm c _ _

/-- A support condition is graded by the fibres of `f`. -/
theorem supported_le_iSup (A : Set ℕ) (f : ℕ → ℤ) :
    Finsupp.supported ℚ ℚ A ≤
      ⨆ n, Finsupp.supported ℚ ℚ A ⊓ Finsupp.supported ℚ ℚ {m | f m = n} := by
  simp only [← Finsupp.supported_inter, ← Finsupp.supported_iUnion]
  exact Finsupp.supported_mono fun m hm => Set.mem_iUnion.2 ⟨f m, hm, rfl⟩

theorem isInternal_supported (f : ℕ → ℤ) :
    DirectSum.IsInternal fun n : ℤ => Finsupp.supported ℚ ℚ {m | f m = n} := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun n => ?_, ?_⟩
  · refine Disjoint.mono_right ?_ (Finsupp.disjoint_supported_supported (M := ℚ) (R := ℚ)
      (s := {m | f m = n}) (t := {m | f m ≠ n}) (Set.disjoint_left.2 fun m h1 h2 => h2 h1))
    refine iSup₂_le fun j hj => Finsupp.supported_mono fun m (hm : f m = j) => ?_
    change f m ≠ n
    rw [hm]
    exact hj
  · rw [← Finsupp.supported_iUnion, eq_top_iff]
    refine le_trans (le_of_eq Finsupp.supported_univ.symm) (Finsupp.supported_mono ?_)
    exact fun m _ => Set.mem_iUnion.2 ⟨f m, rfl⟩

/-- `x ∈ Lie 𝔾ₐ` on `ℚ[x] = ℕ →₀ ℚ`: `x^m ↦ x^{m+1}`. -/
noncomputable def shift : Module.End ℚ (ℕ →₀ ℚ) := Finsupp.lmapDomain ℚ ℚ Nat.succ

/-- `c ∈ Lie 𝔾ₐ = ℚ` acts on `ℚ[x]` by `c x`. -/
noncomputable instance : LieRingModule ℚ (ℕ →₀ ℚ) where
  bracket c v := c • shift v
  add_lie c d v := add_smul c d _
  lie_add c v w := by
    show c • shift (v + w) = c • shift v + c • shift w
    rw [map_add, smul_add]
  leibniz_lie c d v := by
    show c • shift (d • shift v) = ⁅c, d⁆ • shift v + d • shift (c • shift v)
    rw [bracket_eq_zero, zero_smul, zero_add, map_smul, map_smul, smul_comm]

/-- `⁅c, v⁆ = c x v` on `ℚ[x]`. -/
theorem lie_def (c : ℚ) (v : ℕ →₀ ℚ) : ⁅c, v⁆ = c • shift v := rfl

/-- `ℚ[x]` is a Lie module of `Lie 𝔾ₐ = ℚ` over `ℚ`. -/
noncomputable instance : LieModule ℚ ℚ (ℕ →₀ ℚ) where
  smul_lie t c v := by rw [lie_def, lie_def, smul_eq_mul, mul_smul]
  lie_smul t c v := by rw [lie_def, lie_def, map_smul, smul_comm]

/-- The action of `𝔾ₘ` on `ℚ[x] v₀` with `x ^ m v₀` of weight `w - m`. -/
noncomputable def weightRep (w : ℤ) : Representation ℚ ℚˣ (ℕ →₀ ℚ) where
  toFun t := Finsupp.lsum ℚ fun m => ((t ^ (w - m) : ℚˣ) : ℚ) • Finsupp.lsingle m
  map_one' := Finsupp.lhom_ext fun m a => by simp
  map_mul' s t := Finsupp.lhom_ext fun m a => by simp [mul_zpow, mul_assoc]

/-- The values of `weightRep`. -/
theorem weightRep_single (w : ℤ) (t : ℚˣ) (m : ℕ) (a : ℚ) :
    weightRep w t (Finsupp.single m a) = ((t ^ (w - m) : ℚˣ) : ℚ) • Finsupp.single m a :=
  Finsupp.lsum_single _ _ _ _

/-- The module `ℚ[x] v₀` over `Lie 𝔾ₐ = ℚ x`, with `v₀` of weight `w` and PBW degree `0`, and with
the trivial action of `𝔾ₐ`. -/
noncomputable def gaModule (c : ℚ) (w : ℤ) : (gaKKDatum c).GradedModule (ℕ →₀ ℚ) where
  filt p := Finsupp.supported ℚ ℚ {m : ℕ | (m : ℤ) ≤ p}
  mono _ _ hab := Finsupp.supported_mono fun _ hm => le_trans hm hab
  exists_mem_filt v :=
    ⟨(v.support.sup id : ℕ), fun m hm => Int.ofNat_le.2 (Finset.le_sup (f := id) hm)⟩
  lie_mem a p v hv := Submodule.smul_mem _ a (Finsupp.supported_comap_lmapDomain ℚ ℚ Nat.succ _
    (Finsupp.supported_mono (fun (m : ℕ) (hm : (m : ℤ) ≤ p) =>
      show ((m.succ : ℕ) : ℤ) ≤ p + 1 by push_cast; omega) hv))
  rep := Representation.trivial ℚ (Multiplicative ℚ) _
  derivative _ := 0
  isAlgebraic := isAlgebraic_trivial
  rep_lie _ _ _ := rfl
  rep_mem _ _ := le_rfl
  discrete _ := ⟨(), fun a ha => by
    change a ∈ (⊥ : LieIdeal ℚ ℚ) at ha
    rw [(LieSubmodule.mem_bot a).1 ha, zero_lie], fun _ _ => rfl⟩
  gm := weightRep w
  grading n := Finsupp.supported ℚ ℚ {m : ℕ | w - m = n}
  isInternal := isInternal_supported _
  gm_of_mem t n v hv := by
    rw [Finsupp.supported_eq_span_single] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl, rfl⟩ := hx
      exact weightRep_single w t m 1
    | zero => rw [map_zero, smul_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
    | smul a x _ hx => rw [map_smul, hx, smul_comm]
  gm_lie t a v := by
    have h : weightRep w t ∘ₗ (a • shift) =
        ((invHom t : Module.End ℚ ℚ) a) • shift ∘ₗ weightRep w t :=
      Finsupp.lhom_ext fun m b => by
        have e : (t ^ (w - (m + 1 : ℕ)) : ℚˣ) = t⁻¹ * t ^ (w - m) := by
          rw [← zpow_neg_one, ← zpow_add]
          congr 1
          push_cast
          ring
        have hs (r : ℚ) : shift (Finsupp.single m r) = Finsupp.single (m + 1) r := by
          rw [shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          weightRep_single, hs, map_smul, weightRep_single, map_smul, hs, e, Units.val_mul,
          mul_smul, smul_comm a]
        change _ = (((t⁻¹ : ℚˣ) : ℚ) * a) • _
        rw [mul_smul, smul_comm a]
    exact LinearMap.congr_fun h v
  gm_rep _ _ _ := rfl
  filt_le p := supported_le_iSup _ fun m => w - m

/-- The derivative of `κ ↦ c κ` is `ξ ↦ c ξ`. -/
theorem lieCharacter_gaKKDatum (c : ℚ) (ξ : PointDerivation ℚ (additive ℚ).Ring) :
    lieCharacter (gaKKDatum c) ξ = c * additiveLieEquiv ℚ ξ :=
  map_smul (PointDerivation.toForm ℚ _ ξ) c (additiveCoordinate ℚ)

/-- The relations on `ℚ[x] v₀` for the character `κ ↦ c κ` are the multiples of `x - c`. -/
theorem relations_gaModule (c : ℚ) (w : ℤ) :
    (relations (gaModule c w) : Submodule ℚ (ℕ →₀ ℚ)) = LinearMap.range (shift - c • 1) := by
  have key (ξ : PointDerivation ℚ (additive ℚ).Ring) (v : ℕ →₀ ℚ) :
      ⁅(gaDatum.pair.lieEquiv ξ : ℚ), v⁆ -
        ((gaModule c w).derivative ξ v + lieCharacter (gaKKDatum c) ξ • v) =
          (shift - c • 1) (additiveLieEquiv ℚ ξ • v) := by
    change additiveLieEquiv ℚ ξ • shift v - (0 + lieCharacter (gaKKDatum c) ξ • v) = _
    rw [lieCharacter_gaKKDatum, zero_add, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      Module.End.one_apply, smul_smul]
  let N : LieSubmodule ℚ ℚ (ℕ →₀ ℚ) :=
    { LinearMap.range (shift - c • 1) with
      lie_mem := by
        rintro a _ ⟨v, rfl⟩
        refine ⟨a • shift v, ?_⟩
        rw [lie_def]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_smul,
          map_sub, smul_sub, smul_comm a c] }
  refine le_antisymm ?_ ?_
  · change relations (gaModule c w) ≤ N
    refine LieSubmodule.lieSpan_le.2 ?_
    rintro _ ⟨ξ, v, rfl⟩
    exact ⟨_, (key ξ v).symm⟩
  · rintro _ ⟨v, rfl⟩
    refine LieSubmodule.subset_lieSpan ⟨(additiveLieEquiv ℚ).symm 1, v, ?_⟩
    refine Eq.trans ?_ (key _ _).symm
    rw [LieEquiv.apply_symm_apply, one_smul]

/-- The sum of coefficients kills `(shift - 1)(ℕ →₀ ℚ)`. -/
theorem linearCombination_comp_shift_sub_one :
    (Finsupp.linearCombination ℚ fun _ : ℕ => (1 : ℚ)) ∘ₗ
      (Finsupp.lmapDomain ℚ ℚ Nat.succ - 1) = 0 :=
  Finsupp.lhom_ext fun j a => by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Nat.succ_eq_add_one, Module.End.one_apply,
      map_sub, Finsupp.linearCombination_single, smul_eq_mul, mul_one, sub_self,
      LinearMap.zero_apply]

/-- **A module twisted by a nonzero character**: for the identity character `ψ` of `𝔾ₐ` the quotient
of `ℚ[x] v₀` by the relations is not zero. -/
theorem mk_gaModule_ne_zero (w : ℤ) :
    LieSubmodule.Quotient.mk' (relations (gaModule 1 w)) (Finsupp.single 0 1) ≠ 0 := by
  rw [Ne, LieSubmodule.Quotient.mk_eq_zero, ← LieSubmodule.mem_toSubmodule, relations_gaModule,
    one_smul]
  rintro ⟨v, hv⟩
  have h := LinearMap.congr_fun linearCombination_comp_shift_sub_one v
  rw [LinearMap.comp_apply, show Finsupp.lmapDomain ℚ ℚ Nat.succ - 1 = shift - 1 from rfl, hv] at h
  simp only [Finsupp.linearCombination_single, smul_eq_mul, mul_one, LinearMap.zero_apply,
    one_ne_zero] at h

/-- In this quotient the element `x` of `Lie 𝔾ₐ` acts by the number `ψ(x) = 1`. -/
theorem lie_mk_gaModule (w : ℤ) (v : (ℕ →₀ ℚ) ⧸ relations (gaModule 1 w)) : ⁅(1 : ℚ), v⁆ = v := by
  obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ v
  have h := lie_mk (gaModule 1 w) ((additiveLieEquiv ℚ).symm 1) v
  rw [lieCharacter_gaKKDatum, LieEquiv.apply_symm_apply, one_mul, one_smul] at h
  have e : (gaDatum.pair.lieEquiv ((additiveLieEquiv ℚ).symm 1) : ℚ) = 1 :=
    (additiveLieEquiv ℚ).apply_symm_apply 1
  rw [e] at h
  exact sub_eq_zero.1 (h.trans (map_zero _))

/-- The bifiltration on this quotient, a line in bidegree `(0, w)`. -/
theorem bifiltration_gaModule (w a b : ℤ) :
    (gaModule 1 w).bifiltration a b = if 0 ≤ a ∧ w ≤ b then ⊤ else ⊥ := by
  have h : (⨆ n, (gaModule 1 w).filt a ⊓ (gaModule 1 w).filt (b - n) ⊓ (gaModule 1 w).grading n) =
      Finsupp.supported ℚ ℚ {m : ℕ | (m : ℤ) ≤ a ∧ w ≤ b} := by
    change (⨆ n, Finsupp.supported ℚ ℚ {m : ℕ | (m : ℤ) ≤ a} ⊓
      Finsupp.supported ℚ ℚ {m : ℕ | (m : ℤ) ≤ b - n} ⊓
        Finsupp.supported ℚ ℚ {m : ℕ | w - (m : ℤ) = n}) = _
    simp only [← Finsupp.supported_inter, ← Finsupp.supported_iUnion]
    congr 1
    ext m
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨n, ⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, by omega⟩, fun ⟨h₁, h₂⟩ => ⟨w - m, ⟨h₁, by omega⟩, rfl⟩⟩
  rw [GradedModule.bifiltration, h]
  split_ifs with hab
  · rw [eq_top_iff]
    intro v _
    obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ v
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add v u hv hu => rw [map_add]; exact add_mem (hv trivial) (hu trivial)
    | single m r =>
      induction m with
      | zero => exact Submodule.mem_map_of_mem (Finsupp.single_mem_supported ℚ r hab)
      | succ m ih =>
        have e := lie_mk_gaModule w (LieSubmodule.Quotient.mk' _ (Finsupp.single m r))
        rw [← LieModuleHom.map_lie, lie_def, one_smul, shift, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single] at e
        exact e ▸ ih trivial
  · have e : {m : ℕ | (m : ℤ) ≤ a ∧ w ≤ b} = ∅ :=
      Set.eq_empty_of_forall_notMem fun m hm => hab ⟨le_trans (by positivity) hm.1, hm.2⟩
    rw [e, Finsupp.supported_empty, Submodule.map_bot]

/-- The Kazhdan–Kostant filtration on this quotient, a line of degree `w`. -/
theorem kkFiltration_gaModule (w p : ℤ) :
    (gaModule 1 w).kkFiltration p = if w ≤ p then ⊤ else ⊥ := by
  rw [← iSup_bifiltration_eq_kkFiltration]
  simp only [bifiltration_gaModule]
  split_ifs with h
  · exact eq_top_iff.2 (le_iSup_of_le 0 (by simp [h]))
  · exact iSup_eq_bot.2 fun a => if_neg fun h' => h h'.2

/-- Non-instance: with `𝔾ₘ` acting on `𝔾ₐ` by homotheties, `ψ = id` (of weight `+1`) is not the
character of a Kazhdan–Kostant datum, which must be equivariant for inverse homotheties. -/
theorem not_exists_kkDatum_homothety : ¬ ∃ E : gaDatum.KazhdanKostantDatum,
    (∀ t κ, (E.actK.toHom t κ).toAdd = (t : ℚ) * κ.toAdd) ∧ E.psi = MonoidHom.id _ := by
  rintro ⟨E, hA, hP⟩
  have h := E.psi_actK (Units.mk0 (2 : ℚ) two_ne_zero) (Multiplicative.ofAdd 1)
  rw [hP, MonoidHom.id_apply, MonoidHom.id_apply, hA, Units.val_inv_eq_inv_val, Units.val_mk0,
    toAdd_ofAdd] at h
  norm_num at h

/-- Non-instance: `ℚ[x]` with `x ^ m` in weight `m` is not a weakly `𝔾ₘ`-equivariant object, as
`x ∈ Lie 𝔾ₐ` has weight `-1`. -/
theorem not_exists_gradedModule_posWeight (c : ℚ) :
    ¬ ∃ M : (gaKKDatum c).GradedModule (ℕ →₀ ℚ),
      M.grading = fun n => Finsupp.supported ℚ ℚ {m : ℕ | (m : ℤ) = n} := by
  rintro ⟨M, hM⟩
  have h := lie_mem_grading_add (x := (1 : ℚ)) (m := -1) (n := 0) (v := Finsupp.single 0 1) M
    (by simp [gaKKDatum]) (by
      rw [hM]
      exact Finsupp.single_mem_supported ℚ _ (show ((0 : ℕ) : ℤ) = 0 from rfl))
  rw [hM, lie_def, one_smul, shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h
  have := (Finsupp.mem_supported' ℚ _).1 h 1 (show ¬ ((1 : ℕ) : ℤ) = -1 + 0 by norm_num)
  simp at this

end AdditiveGroup

/-- `⨆ n, supp A ⊓ supp (B n) ⊓ supp (C n) = supp (⋃ n, A ∩ B n ∩ C n)`. -/
theorem iSup_supported_inf (A : Set ℕ) (B C : ℤ → Set ℕ) :
    (⨆ n, Finsupp.supported ℚ ℚ A ⊓ Finsupp.supported ℚ ℚ (B n) ⊓ Finsupp.supported ℚ ℚ (C n)) =
      Finsupp.supported ℚ ℚ (⋃ n, A ∩ B n ∩ C n) := by
  simp only [← Finsupp.supported_inter, Finsupp.supported_iUnion]

/-- `ℚ[x] v₀` with `v₀` of weight `1` and PBW degree `0`: `x^m v₀` has weight `1 - m`. -/
noncomputable def shiftedModule : FilteredWeakGaModule ℚ (ℕ →₀ ℚ) where
  lie := shift
  grading n := Finsupp.supported ℚ ℚ {m : ℕ | 1 - (m : ℤ) = n}
  isInternal := isInternal_supported _
  filt p := Finsupp.supported ℚ ℚ {m : ℕ | (m : ℤ) ≤ p}
  mono _ _ hab := Finsupp.supported_mono fun _ hm => le_trans hm hab
  filt_le p := supported_le_iSup _ fun m => 1 - (m : ℤ)
  lie_mem_grading n v hv := Finsupp.supported_comap_lmapDomain ℚ ℚ Nat.succ _
    (Finsupp.supported_mono (fun (m : ℕ) (hm : 1 - (m : ℤ) = n) =>
      show 1 - ((m.succ : ℕ) : ℤ) = n - 1 by push_cast; omega) hv)
  lie_mem_filt p v hv := Finsupp.supported_comap_lmapDomain ℚ ℚ Nat.succ _
    (Finsupp.supported_mono (fun (m : ℕ) (hm : (m : ℤ) ≤ p) =>
      show ((m.succ : ℕ) : ℤ) ≤ p + 1 by push_cast; omega) hv)

/-- Non-instance: `ℚ[x]` with `x^m` in weight `+m` is not an object of `Fil^{PBW} C^{𝔾ₐ,w}`: `x` has
weight `-1`. -/
theorem not_exists_filteredWeakGaModule_posWeight :
    ¬ ∃ M : FilteredWeakGaModule ℚ (ℕ →₀ ℚ), M.lie = shift ∧
      M.grading = fun n => Finsupp.supported ℚ ℚ {m : ℕ | (m : ℤ) = n} := by
  rintro ⟨M, hl, hg⟩
  have h := M.lie_mem_grading 0 (Finsupp.single 0 1) (by
    rw [hg]
    exact Finsupp.single_mem_supported ℚ _ (show ((0 : ℕ) : ℤ) = 0 from rfl))
  rw [hl, hg, shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h
  have := (Finsupp.mem_supported' ℚ _).1 h 1 (show ¬ ((1 : ℕ) : ℤ) = 0 - 1 by norm_num)
  simp only [Nat.succ_eq_add_one, zero_add, Finsupp.single_eq_same, one_ne_zero] at this

/-- `LinearMap.range` agreement: the Whittaker kernel of `ℚ[x] v₀` is `(x - 1)ℚ[x]`. -/
theorem whittakerKernel_shiftedModule_eq :
    shiftedModule.whittakerKernel = LinearMap.range (shift - 1) := rfl

/-- In `V_{𝔾ₐ,ψ}`, `x` acts by `ψ(x) = 1` (`v₀ ≡ x v₀`), and `v₀` survives. -/
theorem whittakerKernel_shiftedModule :
    Finsupp.single 0 1 - Finsupp.single 1 1 ∈ shiftedModule.whittakerKernel ∧
      Finsupp.single 0 1 ∉ shiftedModule.whittakerKernel := by
  rw [whittakerKernel_shiftedModule_eq, LinearMap.mem_range, LinearMap.mem_range]
  refine ⟨⟨-Finsupp.single 0 1, ?_⟩, fun ⟨w, hw⟩ => ?_⟩
  · rw [map_neg, LinearMap.sub_apply, shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Module.End.one_apply]
    abel
  · have := LinearMap.congr_fun linearCombination_comp_shift_sub_one w
    rw [LinearMap.comp_apply, show Finsupp.lmapDomain ℚ ℚ Nat.succ - 1 = shift - 1 from rfl,
      hw] at this
    simp only [Finsupp.linearCombination_single, smul_eq_mul, mul_one, LinearMap.zero_apply,
      one_ne_zero] at this

/-- The class of `v₀` (PBW degree `0`, weight `1`) lies in `F_{0,1} V_{𝔾ₐ,ψ}`. -/
theorem mkQ_mem_whittakerBifiltration_shiftedModule :
    shiftedModule.whittakerKernel.mkQ (Finsupp.single 0 1) ∈
      shiftedModule.whittakerBifiltration 0 1 := by
  refine Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem 1 ⟨⟨?_, ?_⟩, ?_⟩)
  · exact Finsupp.single_mem_supported ℚ _ (show ((0 : ℕ) : ℤ) ≤ 0 by norm_num)
  · exact Finsupp.single_mem_supported ℚ _ (show ((0 : ℕ) : ℤ) ≤ 1 - 1 by norm_num)
  · exact Finsupp.single_mem_supported ℚ _ (show 1 - ((0 : ℕ) : ℤ) = 1 by norm_num)

/-- Every `x^m v₀` has KK degree `m + (1 - m) = 1`: `F_{a,0} V_{𝔾ₐ,ψ} = 0`. -/
theorem whittakerBifiltration_shiftedModule_zero (a : ℤ) :
    shiftedModule.whittakerBifiltration a 0 = ⊥ := by
  have key := iSup_supported_inf {m : ℕ | (m : ℤ) ≤ a} (fun n => {m : ℕ | (m : ℤ) ≤ 0 - n})
    (fun n => {m : ℕ | 1 - (m : ℤ) = n})
  beta_reduce at key
  change (⨆ n, Finsupp.supported ℚ ℚ {m : ℕ | (m : ℤ) ≤ a} ⊓
    Finsupp.supported ℚ ℚ {m : ℕ | (m : ℤ) ≤ 0 - n} ⊓
    Finsupp.supported ℚ ℚ {m : ℕ | 1 - (m : ℤ) = n}).map shiftedModule.whittakerKernel.mkQ = ⊥
  have hE : (⋃ n, {m : ℕ | (m : ℤ) ≤ a} ∩ {m : ℕ | (m : ℤ) ≤ 0 - n} ∩
      {m : ℕ | 1 - (m : ℤ) = n}) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun m hm => ?_
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq] at hm
    obtain ⟨n, ⟨_, h1⟩, h2⟩ := hm
    omega
  rw [key, hE, Finsupp.supported_empty, Submodule.map_bot]

/-- Non-instance: `x ∈ Lie 𝔾ₐ` has PBW degree `1`, so `ℚ[x]` with `x^m` in PBW degree `2m` (`x`
of PBW degree `2`) is not an object of `Fil^{PBW} C^{𝔾ₐ,w}`. -/
theorem not_exists_filteredWeakGaModule_pbwTwo :
    ¬ ∃ M : FilteredWeakGaModule ℚ (ℕ →₀ ℚ), M.lie = shift ∧
      M.filt = fun p => Finsupp.supported ℚ ℚ {m : ℕ | 2 * (m : ℤ) ≤ p} := by
  rintro ⟨M, hl, hf⟩
  have h := M.lie_mem_filt 0 (Finsupp.single 0 1) (by
    rw [hf]
    exact Finsupp.single_mem_supported ℚ _ (show 2 * ((0 : ℕ) : ℤ) ≤ 0 by norm_num))
  rw [hl, hf, shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h
  have := (Finsupp.mem_supported' ℚ _).1 h 1 (show ¬ 2 * ((1 : ℕ) : ℤ) ≤ 0 + 1 by norm_num)
  simp only [Finsupp.single_eq_same, one_ne_zero] at this

section Whittaker

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Degenerate case: if `x` acts nilpotently (e.g. `V` finite-dimensional), `x − 1` is invertible
and the Whittaker coinvariants `V/(x − 1)V` vanish (unlike the invariants at `ψ = 0`). -/
theorem whittakerKernel_eq_top_of_isNilpotent (M : FilteredWeakGaModule k V)
    (hnil : IsNilpotent M.lie) : M.whittakerKernel = ⊤ := by
  obtain ⟨u, hu⟩ := hnil.isUnit_one_sub
  refine eq_top_iff.2 fun v _ => ⟨-((↑u⁻¹ : Module.End k V) v), ?_⟩
  have h1 : (1 - M.lie) ((↑u⁻¹ : Module.End k V) v) = v := by
    rw [← hu, ← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
  rw [map_neg, ← neg_sub (1 : Module.End k V) M.lie, LinearMap.neg_apply, neg_neg, h1]

/-- Characterisation: the bifiltration induces the KK filtration of the coinvariants (§A.24): for
`F` exhaustive, `⨆_a F_{a,b} V_{𝔾ₐ,ψ}` is the image of `F^{KK}_b V = ⊕_n F_{b-n} V ∩ V(n)`. -/
theorem iSup_whittakerBifiltration_eq (M : FilteredWeakGaModule k V)
    (hex : ∀ v, ∃ p, v ∈ M.filt p) (b : ℤ) :
    ⨆ a, M.whittakerBifiltration a b =
      (⨆ n, M.filt (b - n) ⊓ M.grading n).map M.whittakerKernel.mkQ := by
  simp only [FilteredWeakGaModule.whittakerBifiltration, ← Submodule.map_iSup]
  congr 1
  refine le_antisymm (iSup_le fun a => iSup_le fun n => le_iSup_of_le n ?_)
    (iSup_le fun n => fun v hv => ?_)
  · exact inf_le_inf_right _ inf_le_right
  · obtain ⟨p, hp⟩ := hex v
    exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem n ⟨⟨hp, hv.1⟩, hv.2⟩)

end Whittaker

end KazhdanKostantSanity
