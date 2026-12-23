import Canon.RepresentationTheory.Smooth.EndomorphismModule
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

open Multiplicative Matrix

noncomputable section

namespace EndomorphismModuleSanity

/-- Every discrete group is an l-group (`⊥` is a compact open subgroup). -/
theorem isLocallyProfiniteGroup_of_discrete (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsLocallyProfiniteGroup G :=
  { toIsTopologicalGroup :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    exists_compact_open_subgroup_subset := fun U hU =>
      ⟨⊥, by rw [Subgroup.coe_bot]; exact isCompact_singleton, isOpen_discrete _,
        by rw [Subgroup.coe_bot]; exact Set.singleton_subset_iff.2 (mem_of_mem_nhds hU)⟩ }

/-- `(ℤ_2, +)` is an l-group (compact and totally disconnected). -/
theorem padicIntTwo_isLocallyProfiniteGroup : IsLocallyProfiniteGroup (Multiplicative ℤ_[2]) :=
  { toIsTopologicalGroup := inferInstance
    toT2Space := inferInstanceAs (T2Space ℤ_[2])
    exists_compact_open_subgroup_subset := fun U hU => by
      obtain ⟨V, hVU, hVo, h1⟩ := mem_nhds_iff.1 hU
      obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVo h1
      exact ⟨H.toSubgroup, H.toOpenSubgroup.isClosed.isCompact, H.toOpenSubgroup.isOpen,
        hH.trans hVU⟩ }

instance endomorphismModuleSanityDiscreteInt : IsLocallyProfiniteGroup (Multiplicative ℤ) :=
  isLocallyProfiniteGroup_of_discrete _

instance endomorphismModuleSanityPadicIntTwo : IsLocallyProfiniteGroup (Multiplicative ℤ_[2]) :=
  padicIntTwo_isLocallyProfiniteGroup

/-- `ℤ_2` is not discrete: `{0}` is not open, as `2ⁿ → 0` with `2ⁿ ≠ 0`. -/
theorem not_isOpen_singleton_one_padicIntTwo : ¬ IsOpen ({1} : Set (Multiplicative ℤ_[2])) := by
  intro h
  have h' : IsOpen ({0} : Set ℤ_[2]) := h
  have hx : ‖((2 : ℕ) : ℤ_[2])‖ < 1 := by rw [PadicInt.norm_p]; norm_num
  obtain ⟨m, hm⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx).eventually_mem (h'.mem_nhds rfl)).exists
  exact pow_ne_zero m (Nat.cast_ne_zero.2 two_ne_zero) hm

/-- The character `n ↦ 2ⁿ` of the discrete group `Multiplicative ℤ` on `ℚ`. -/
def twoPow : Representation ℚ (Multiplicative ℤ) ℚ where
  toFun g := ((2 : ℚ) ^ toAdd g) • LinearMap.id
  map_one' := LinearMap.ext fun x => by simp
  map_mul' g h := LinearMap.ext fun x => by
    simp only [toAdd_mul, zpow_add₀ (two_ne_zero' ℚ), LinearMap.smul_apply, LinearMap.id_apply,
      Module.End.mul_apply, smul_eq_mul]
    ring

theorem twoPow_apply (g : Multiplicative ℤ) (x : ℚ) : twoPow g x = (2 : ℚ) ^ toAdd g * x :=
  rfl

/-- The right regular representation `(g · f)(x) = f(xg)` of `(ℤ_2, +)` on `ℤ_2 → ℚ`. -/
def rightReg : Representation ℚ (Multiplicative ℤ_[2]) (Multiplicative ℤ_[2] → ℚ) where
  toFun g :=
    { toFun := fun f x => f (x * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => funext fun x => by simp
  map_mul' g h := LinearMap.ext fun f => funext fun x => by simp [mul_assoc]

theorem rightReg_apply (g : Multiplicative ℤ_[2]) (f : Multiplicative ℤ_[2] → ℚ)
    (x : Multiplicative ℤ_[2]) : rightReg g f x = f (x * g) :=
  rfl

/-- The rank-one endomorphism `f ↦ f(1) · 1` of `ℤ_2 → ℚ`. -/
def evalOneConst : Module.End ℚ (Multiplicative ℤ_[2] → ℚ) :=
  LinearMap.smulRight (LinearMap.proj 1) (fun _ => 1)

theorem evalOneConst_apply (f : Multiplicative ℤ_[2] → ℚ) (x : Multiplicative ℤ_[2]) :
    evalOneConst f x = f 1 :=
  by simp [evalOneConst]

/-- On the character `n ↦ 2ⁿ`, `(1, g)` acts on `End(ℚ) = ℚ` by precomposition with
`ρ(g)⁻¹`, i.e. by `2^{-n}`: `(1, 1) · id = (1/2) id` for `g = ofAdd 1`.
Catalogue: nt-def-g-g-module-of-endomorphisms-and-its-smooth-part-end-sm-v. -/
theorem twoPow_endProd_snd :
    twoPow.endProd (1, ofAdd 1) LinearMap.id = (2⁻¹ : ℚ) • LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  simp only [Representation.endProd_apply, map_one, LinearMap.comp_apply, LinearMap.id_apply,
    Module.End.one_apply, twoPow_apply, LinearMap.smul_apply, smul_eq_mul, toAdd_inv, toAdd_ofAdd,
    zpow_neg, zpow_one]

/-- Agreement: the first factor `G × 1` acts by postcomposition, i.e. as Mathlib's `linHom` from
the trivial representation to `ρ`.
Catalogue: nt-def-g-g-module-of-endomorphisms-and-its-smooth-part-end-sm-v. -/
theorem endProd_fst_eq_linHom {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V]
    [Module k V] (ρ : Representation k G V) (g : G) :
    ρ.endProd (g, 1) = Representation.linHom (Representation.trivial k G V) ρ g := by
  refine LinearMap.ext fun T => LinearMap.ext fun v => ?_
  simp

/-- Degenerate case (discrete `G`, where `{1}` is compact open): the identity of the character
`n ↦ 2ⁿ` is smooth, although it is not `G`-invariant (`ρ(g) ∘ id ≠ id`).
Catalogue: nt-def-g-g-module-of-endomorphisms-and-its-smooth-part-end-sm-v. -/
theorem id_mem_smoothEnd_twoPow : (LinearMap.id : Module.End ℚ ℚ) ∈ twoPow.smoothEnd :=
  ⟨⊥, by rw [Subgroup.coe_bot]; exact isCompact_singleton, isOpen_discrete _, fun g hg => by
    rw [Subgroup.mem_bot.1 hg, map_one]; exact ⟨one_mul _, mul_one _⟩⟩

open Classical in
/-- Non-instance: on functions on the non-discrete l-group `ℤ_2` with right translation, the
rank-one map `f ↦ f(1) · 1` is left-invariant under all of `G` but not right-invariant under any
compact open subgroup, so it is not smooth.
Catalogue: nt-def-g-g-module-of-endomorphisms-and-its-smooth-part-end-sm-v. -/
theorem evalOneConst_not_mem_smoothEnd :
    (∀ g, rightReg g * evalOneConst = evalOneConst) ∧ evalOneConst ∉ rightReg.smoothEnd := by
  refine ⟨fun g => LinearMap.ext fun f => funext fun x => ?_, ?_⟩
  · simp only [Module.End.mul_apply, rightReg_apply, evalOneConst_apply]
  · rintro ⟨K, -, hKo, hK⟩
    apply not_isOpen_singleton_one_padicIntTwo
    have hsub : (K : Set (Multiplicative ℤ_[2])) = {1} := by
      refine Set.Subset.antisymm (fun g hg => ?_) (Set.singleton_subset_iff.2 K.one_mem)
      have h := congrArg (fun S : Module.End ℚ (Multiplicative ℤ_[2] → ℚ) =>
        S (fun x => if x = 1 then (1 : ℚ) else 0) 1) (hK g hg).2
      simp only [Module.End.mul_apply, evalOneConst_apply, rightReg_apply, one_mul] at h
      rw [Set.mem_singleton_iff]
      by_contra hg1
      rw [if_neg hg1] at h
      simp at h
    rw [← hsub]
    exact hKo

/-- Degenerate case `n = 0`: `ϖ⁰ = 1`, reduction modulo the unit ideal is trivial, and
`K_0 = GL_ι(O)` (its image in `GL_ι(F)`).
Catalogue: nt-con-principal-congruence-subgroup. -/
theorem localPrincipalCongruenceSubgroup_zero (ι : Type*) [Fintype ι] [DecidableEq ι]
    (O : Type*) [CommRing O] {F : Type*} [CommRing F] [Algebra O F] (ϖ : O) :
    GeneralLinearGroup.localPrincipalCongruenceSubgroup ι O (F := F) ϖ 0 =
      Subgroup.map (GeneralLinearGroup.map (algebraMap O F)) ⊤ := by
  unfold GeneralLinearGroup.localPrincipalCongruenceSubgroup
  congr 1
  ext g
  simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
  have : Subsingleton (O ⧸ Ideal.span {ϖ ^ 0}) :=
    Ideal.Quotient.subsingleton_iff.2 (by rw [pow_zero, Ideal.span_singleton_one])
  exact Units.ext (Matrix.ext fun _ _ => Subsingleton.elim _ _)

/-- In `GL_1(ℚ_2)` with `ϖ = 2`, `-1 ≡ 1 mod 2`, so `-1 ∈ K_1`.
Catalogue: nt-con-principal-congruence-subgroup. -/
theorem neg_one_mem_localPrincipalCongruenceSubgroup_one :
    (-1 : GL (Fin 1) ℚ_[2]) ∈
      GeneralLinearGroup.localPrincipalCongruenceSubgroup (Fin 1) ℤ_[2] (2 : ℤ_[2]) 1 := by
  have hq : (-1 : ℤ_[2] ⧸ Ideal.span {(2 : ℤ_[2]) ^ 1}) = 1 := by
    simpa using (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨-1, by ring⟩ :
      (-1 : ℤ_[2]) - 1 ∈ Ideal.span {(2 : ℤ_[2]) ^ 1}))
  refine ⟨-1, MonoidHom.mem_ker.2 (Units.ext (Matrix.ext fun i j => ?_)),
    Units.ext (Matrix.ext fun i j => ?_)⟩
  · fin_cases i; fin_cases j; simpa using hq
  · fin_cases i; fin_cases j; simp

/-- In `GL_1(ℚ_2)` with `ϖ = 2`, `-1 ≢ 1 mod 4`, so `-1 ∉ K_2` (`K_2 ≠ K_1`).
Catalogue: nt-con-principal-congruence-subgroup. -/
theorem neg_one_not_mem_localPrincipalCongruenceSubgroup_two :
    (-1 : GL (Fin 1) ℚ_[2]) ∉
      GeneralLinearGroup.localPrincipalCongruenceSubgroup (Fin 1) ℤ_[2] (2 : ℤ_[2]) 2 := by
  rintro ⟨h, hker, hmap⟩
  have h1 : (h : Matrix (Fin 1) (Fin 1) ℤ_[2]) 0 0 = -1 := by
    have := congrArg (fun g : GL (Fin 1) ℚ_[2] => (g : Matrix (Fin 1) (Fin 1) ℚ_[2]) 0 0) hmap
    exact PadicInt.ext (by simpa using this)
  have h2 : Ideal.Quotient.mk (Ideal.span {(2 : ℤ_[2]) ^ 2})
      ((h : Matrix (Fin 1) (Fin 1) ℤ_[2]) 0 0) = Ideal.Quotient.mk _ 1 := by
    have := congrArg (fun g : GL (Fin 1) (ℤ_[2] ⧸ Ideal.span {(2 : ℤ_[2]) ^ 2}) =>
      (g : Matrix (Fin 1) (Fin 1) (ℤ_[2] ⧸ Ideal.span {(2 : ℤ_[2]) ^ 2})) 0 0)
      (MonoidHom.mem_ker.1 hker)
    simpa using this
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, h1] at h2
  obtain ⟨c, hc⟩ := h2
  have h3 := congrArg (PadicInt.toZModPow (p := 2) 2) hc
  simp only [map_sub, map_neg, map_one, map_mul, map_pow, map_ofNat] at h3
  have h4 : (2 : ZMod (2 ^ 2)) ^ 2 = 0 := by decide
  rw [h4, zero_mul] at h3
  exact absurd h3 (by decide)

end EndomorphismModuleSanity

