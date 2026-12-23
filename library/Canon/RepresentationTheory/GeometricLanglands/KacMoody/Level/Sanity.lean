import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Level
import Canon.RepresentationTheory.Lie.HarishChandraIsomorphism.Sanity
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.Casimir
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.HighestWeight
import Canon.Lemmas.ComplementaryLemmas.HarishChandra.WeylGroup
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.SugawaraDegree

noncomputable section

universe u v

open Module

namespace LieAlgebra

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g]

/-- The critical level is self-dual: `crit' = crit`.
Catalogue: rt-def-dual-level. -/
theorem dualLevel_kacMoodyForm : dualLevel (kacMoodyForm k g) = kacMoodyForm k g := by
  rw [dualLevel, two_smul]; abel

/-- `κ'` is the reflection of `κ` about `crit`: `κ' - crit = -(κ - crit)`.
Catalogue: rt-def-reflected-level. -/
theorem dualLevel_sub_kacMoodyForm (κ : LinearMap.BilinForm k g) :
    dualLevel κ - kacMoodyForm k g = -(κ - kacMoodyForm k g) := by
  rw [dualLevel, two_smul]; abel

/-- `κ ↦ κ'` is an involution.
Catalogue: rt-def-dual-level. -/
theorem dualLevel_dualLevel (κ : LinearMap.BilinForm k g) : dualLevel (dualLevel κ) = κ := by
  simp only [dualLevel, two_smul]; abel

omit [FiniteDimensional k g] in
variable (k g) in
/-- `CompletedCenter` depends on the level only. -/
theorem completedCenter_congr {κ κ' : LinearMap.BilinForm k g} (e : κ = κ')
    (h₁ : κ.lieInvariant g) (h₂ : κ.IsSymm) (h₁' : κ'.lieInvariant g) (h₂' : κ'.IsSymm) :
    FormalAffineKacMoody.CompletedCenter k g κ h₁ h₂ =
      FormalAffineKacMoody.CompletedCenter k g κ' h₁' h₂' := by
  subst e; rfl

variable (k g) in
/-- `Z` is the centre at the level `c = -½ κ_Kil`.
Catalogue: rt-def-center-z-completed-twisted-enveloping-algebra. -/
theorem criticalCompletedCenter_eq_killing : ∃ h₁ h₂, criticalCompletedCenter k g =
    FormalAffineKacMoody.CompletedCenter k g (-(2 : k)⁻¹ • killingForm k g) h₁ h₂ :=
  ⟨_, _, rfl⟩

variable (k g) in
/-- Degenerate: for nilpotent `𝔤` (Killing form zero) `Z` is the centre at level `0`.
Catalogue: rt-def-center-z-completed-twisted-enveloping-algebra. -/
theorem criticalCompletedCenter_of_isNilpotent [LieModule.IsNilpotent g g] :
    ∃ h₁ h₂, criticalCompletedCenter k g = FormalAffineKacMoody.CompletedCenter k g 0 h₁ h₂ := by
  have e : kacMoodyForm k g = 0 := by simp [kacMoodyForm]
  exact ⟨fun _ _ _ ↦ by simp, ⟨fun _ _ ↦ rfl⟩, completedCenter_congr k g e _ _ _ _⟩

variable (k g) in
/-- Non-degenerate: for semisimple `𝔤` (`IsKilling`, `𝔤 ≠ 0`) `Z` is the centre at a nonzero
level, since the Killing form is nondegenerate, hence nonzero.
Catalogue: rt-def-center-z-completed-twisted-enveloping-algebra. -/
theorem criticalCompletedCenter_of_isKilling [IsKilling k g] [Nontrivial g] :
    ∃ κ h₁ h₂, κ ≠ 0 ∧ criticalCompletedCenter k g =
      FormalAffineKacMoody.CompletedCenter k g κ h₁ h₂ := by
  refine ⟨kacMoodyForm k g, _, _, fun h ↦ ?_, rfl⟩
  have hK : killingForm k g = 0 := by
    have h2 : (-(2 : k)⁻¹) ≠ 0 := by norm_num
    simpa [kacMoodyForm, h2] using h
  have htop := IsKilling.ker_killingForm_eq_bot (R := k) (L := g)
  rw [hK, LinearMap.ker_zero] at htop
  exact top_ne_bot htop

end LieAlgebra

namespace RootPairing

section General

variable {ι k M N : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  (P : RootPairing ι k M N)

/-- `κ̌ - κ_crit(ǧ)` is inverse to `κ - κ_crit(𝔤)` under `𝔱 ≅ ť`.
Catalogue: rt-def-feigin-frenkel-dual-level. -/
theorem feiginFrenkelDualLevel_sub_apply [Fintype ι] [FiniteDimensional k N]
    (κ : LinearMap.BilinForm k N)
    (hκ : (κ - P.criticalCoweightForm).Nondegenerate) (n n' : N) :
    (P.feiginFrenkelDualLevel κ hκ - P.flip.criticalCoweightForm) (P.levelEquiv _ hκ n)
      (P.levelEquiv _ hκ n') = (κ - P.criticalCoweightForm) n n' := by
  simp [feiginFrenkelDualLevel]

/-- `δ` is a positive root.
Catalogue: rt-def-real-imaginary-roots-affine-kac-moody-algebra. -/
theorem delta_mem_affinePositiveRoots (b : P.Base) :
    ((0 : M), (0 : k), (1 : k)) ∈ P.affinePositiveRoots b :=
  Set.mem_union_right _ ⟨1, one_pos, by simp⟩

/-- `δ` has multiplicity `ℓ = dim 𝔥`.
Catalogue: rt-def-real-imaginary-roots-affine-kac-moody-algebra. -/
theorem affineRootMultiplicity_delta [CharZero k] :
    P.affineRootMultiplicity ((0 : M), (0 : k), (1 : k)) = finrank k M := by
  have h1 : ((0 : M), (0 : k), (1 : k)) ∉ P.affineRealRoots := by
    rintro ⟨i, n, h⟩; exact P.ne_zero i (congrArg Prod.fst h).symm
  have h2 : ((0 : M), (0 : k), (1 : k)) ∈ affineImaginaryRoots k M := ⟨1, one_ne_zero, by simp⟩
  simp [affineRootMultiplicity, h1, h2]

/-- The positive roots with zero finite part are the `nδ`, `n > 0`.
Catalogue: rt-def-real-imaginary-roots-affine-kac-moody-algebra. -/
theorem eq_delta_of_mem_affinePositiveRoots [CharZero k] {b : P.Base} {β : M × k × k}
    (hβ : β ∈ P.affinePositiveRoots b) (h0 : β.1 = 0) : ∃ n : ℕ, 0 < n ∧ β = (0, 0, (n : k)) := by
  rcases hβ with ⟨i, n, -, rfl⟩ | h
  · exact absurd h0 (P.ne_zero i)
  · exact h

/-- Non-instance: `0` is not a positive root.
Catalogue: rt-def-real-imaginary-roots-affine-kac-moody-algebra. -/
theorem zero_not_mem_affinePositiveRoots [CharZero k] (b : P.Base) :
    (0 : M × k × k) ∉ P.affinePositiveRoots b := by
  rintro (⟨i, n, -, h⟩ | ⟨n, hn, h⟩)
  · exact P.ne_zero i (by simpa using (congrArg Prod.fst h).symm)
  · have := congrArg (fun x : M × k × k ↦ x.2.2) h
    exact hn.ne' (by simpa using this.symm)

/-- `δ ≥ 0` in the dominance order.
Catalogue: rt-def-real-imaginary-roots-affine-kac-moody-algebra. -/
theorem affineDominates_delta_zero (b : P.Base) :
    P.AffineDominates b ((0 : M), (0 : k), (1 : k)) 0 := by
  simpa [AffineDominates] using AddSubmonoid.subset_closure (P.delta_mem_affinePositiveRoots b)

/-- The form on `𝔥̂*` is symmetric when `B` is.
Catalogue: rt-def-hyperplane-h-m. -/
theorem affineForm_isSymm {B : LinearMap.BilinForm k M} (hB : B.IsSymm) :
    (affineForm k B).IsSymm :=
  ⟨fun x y ↦ by simp only [affineForm, LinearMap.mk₂_apply, hB.eq x.1 y.1]; ring⟩

/-- For `β = nδ` imaginary, `H_{β,m}` is the critical level `(λ̂ + ρ̂, δ) = 0`, for every
`m`.
Catalogue: rt-def-hyperplane-h-m. -/
theorem mem_kacKazhdanSet_imaginary [CharZero k] (B : LinearMap.BilinForm k M) (ρ wt : M × k × k)
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    wt ∈ (affineForm k B).kacKazhdanSet ρ (0, 0, (n : k)) m ↔ wt.2.1 + ρ.2.1 = 0 := by
  simp [LinearMap.BilinForm.kacKazhdanSet, affineForm]
  rw [← add_mul, mul_eq_zero, Nat.cast_eq_zero, or_iff_left hn.ne']

/-- At critical level, `λ̂ ∈ H_{α+nδ,m}` iff `2(λ̄ + ρ̄, α) = m(α, α)`, whatever `n`.
Catalogue: rt-def-hyperplane-h-m. -/
theorem mem_kacKazhdanSet_real_of_critical (B : LinearMap.BilinForm k M) (ρ wt : M × k × k)
    (α : M) (n : k) (m : ℕ) (hc : wt.2.1 + ρ.2.1 = 0) :
    wt ∈ (affineForm k B).kacKazhdanSet ρ (α, 0, n) m ↔ 2 * B (wt.1 + ρ.1) α = m * B α α := by
  simp only [LinearMap.BilinForm.kacKazhdanSet, Set.mem_ofPred_eq, affineForm, LinearMap.mk₂_apply,
    map_add, LinearMap.add_apply]
  constructor <;> intro h
  · linear_combination h - 2 * n * hc
  · linear_combination h + 2 * n * hc

variable [Fintype ι] [CharZero k] [P.IsCrystallographic] [P.IsIrreducible] [P.IsReduced]
  (b : P.Base) (wt : M × k × k)

end General

section SlTwo

/-- Multiplication is a perfect pairing of `ℚ` with itself. -/
instance : (LinearMap.mul ℚ ℚ).IsPerfPair where
  bijective_left := ⟨fun a b h ↦ by simpa using congrArg (fun f : ℚ →ₗ[ℚ] ℚ ↦ f 1) h,
    fun f ↦ ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩
  bijective_right := ⟨fun a b h ↦ by simpa using congrArg (fun f : ℚ →ₗ[ℚ] ℚ ↦ f 1) h,
    fun f ↦ ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩

/-- The roots `±α = ±2` of `𝔰𝔩₂` in `𝔱* = ℚ`. -/
def slTwoRoot : Fin 2 ↪ ℚ :=
  ⟨![2, -2], by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h)⟩

/-- The coroots `±α^∨ = ±1` of `𝔰𝔩₂` in `𝔱 = ℚ`. -/
def slTwoCoroot : Fin 2 ↪ ℚ :=
  ⟨![1, -1], by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h)⟩

/-- `slTwoRoot` on indices. -/
theorem slTwoRoot_apply (i : Fin 2) : slTwoRoot i = ![2, -2] i := rfl

/-- `slTwoCoroot` on indices. -/
theorem slTwoCoroot_apply (i : Fin 2) : slTwoCoroot i = ![1, -1] i := rfl

/-- The root datum of `𝔰𝔩₂` over `ℚ`, pairing `⟨x, y⟩ = xy`, `α = 2`, `α^∨ = 1`. -/
noncomputable def slTwoDatum : RootPairing (Fin 2) ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  root := slTwoRoot
  coroot := slTwoCoroot
  root_coroot_two i := by fin_cases i <;> norm_num [slTwoRoot_apply, slTwoCoroot_apply]
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> norm_num [slTwoRoot_apply, slTwoCoroot_apply]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> norm_num [slTwoRoot_apply, slTwoCoroot_apply]

/-- The pairing. -/
theorem slTwoDatum_apply (x y : ℚ) : slTwoDatum.toLinearMap x y = x * y := rfl

/-- `α(x) = 2x`. -/
theorem slTwoDatum_root'_zero (x : ℚ) : slTwoDatum.root' 0 x = 2 * x := rfl

/-- `(-α)(x) = -2x`. -/
theorem slTwoDatum_root'_one (x : ℚ) : slTwoDatum.root' 1 x = -2 * x := rfl

/-- `α^∨(x) = x`. -/
theorem slTwoDatum_coroot'_zero (x : ℚ) : slTwoDatum.coroot' 0 x = x * 1 := rfl

/-- `(-α^∨)(x) = -x`. -/
theorem slTwoDatum_coroot'_one (x : ℚ) : slTwoDatum.coroot' 1 x = x * -1 := rfl

/-- The pairings `⟨α_i, α_j^∨⟩ = ±2` are integers. -/
instance : slTwoDatum.IsCrystallographic :=
  ⟨fun i j ↦ ⟨![![2, -2], ![-2, 2]] i j, by
    change _ = slTwoRoot i * slTwoCoroot j
    fin_cases i <;> fin_cases j <;> norm_num [slTwoRoot_apply, slTwoCoroot_apply]⟩⟩

/-- A root pairing on `ℚ` is irreducible, `ℚ` having no subspace but `0` and `ℚ`. -/
theorem isIrreducible_rat {ι : Type*} (P : RootPairing ι ℚ ℚ ℚ) : P.IsIrreducible where
  nontrivial := inferInstance
  nontrivial' := inferInstance
  eq_top_of_invtSubmodule_reflection q _ hq := (Ideal.eq_bot_or_top q).resolve_left hq
  eq_top_of_invtSubmodule_coreflection q _ hq := (Ideal.eq_bot_or_top q).resolve_left hq

/-- `𝔰𝔩₂` is simple: its root datum is irreducible. -/
instance : slTwoDatum.IsIrreducible := isIrreducible_rat _

/-- `𝔰𝔩₂` is simple: its root datum is reduced, the roots being `±α`. -/
instance : slTwoDatum.IsReduced :=
  ⟨fun i j _ ↦ by
    change slTwoRoot i = slTwoRoot j ∨ slTwoRoot i = -slTwoRoot j
    fin_cases i <;> fin_cases j <;> norm_num [slTwoRoot_apply]⟩

/-- The base `{α}` of `𝔰𝔩₂`. -/
noncomputable def slTwoBase : slTwoDatum.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (slTwoDatum.ne_zero 0)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (slTwoDatum.ne_zero' 0)
  root_mem_or_neg_mem i := by
    have h0 : slTwoDatum.root 0 ∈
        AddSubmonoid.closure (slTwoDatum.root '' ↑({0} : Finset (Fin 2))) :=
      AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩
    fin_cases i
    · exact Or.inl h0
    · refine Or.inr ?_
      convert h0 using 1
      change -slTwoRoot 1 = slTwoRoot 0
      norm_num [slTwoRoot_apply]
  coroot_mem_or_neg_mem i := by
    have h0 : slTwoDatum.coroot 0 ∈
        AddSubmonoid.closure (slTwoDatum.coroot '' ↑({0} : Finset (Fin 2))) :=
      AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩
    fin_cases i
    · exact Or.inl h0
    · refine Or.inr ?_
      convert h0 using 1
      change -slTwoCoroot 1 = slTwoCoroot 0
      norm_num [slTwoCoroot_apply]

/-- The normalised form `κ₀(x, y) = 2xy` on `𝔱 = ℚ`, `κ₀(α^∨, α^∨) = 2`. -/
noncomputable def slTwoForm : LinearMap.BilinForm ℚ ℚ := (2 : ℚ) • LinearMap.mul ℚ ℚ

/-- `κ₀ - κ_crit = 6xy`, i.e. `κ_crit = -2κ₀` (`h∨ = 2`). -/
theorem slTwoForm_sub_apply (x y : ℚ) :
    (slTwoForm - slTwoDatum.criticalCoweightForm) x y = 6 * x * y := by
  simp only [slTwoForm, criticalCoweightForm, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.mul_apply', smul_eq_mul, corootForm_apply_apply, Fin.sum_univ_two,
    slTwoDatum_root'_zero, slTwoDatum_root'_one]
  ring

/-- The critical level of `ǧ` on `ť = ℚ` is `-xy`. -/
theorem slTwoDatum_flip_criticalCoweightForm (x y : ℚ) :
    slTwoDatum.flip.criticalCoweightForm x y = -(x * y) := by
  change (-(2 : ℚ)⁻¹ • slTwoDatum.RootForm) x y = _
  rw [LinearMap.smul_apply, LinearMap.smul_apply, rootForm_apply_apply, Fin.sum_univ_two,
    slTwoDatum_coroot'_zero x, slTwoDatum_coroot'_zero y, slTwoDatum_coroot'_one x,
    slTwoDatum_coroot'_one y, smul_eq_mul]
  ring

/-- `κ₀ - κ_crit` is nondegenerate. -/
theorem slTwoForm_nondegenerate :
    (slTwoForm - slTwoDatum.criticalCoweightForm).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have h := hx 1
    rw [slTwoForm_sub_apply] at h
    simpa using h
  · have h := hy 1
    rw [slTwoForm_sub_apply] at h
    simpa using h

/-- Test (Feigin–Frenkel): for `𝔰𝔩₂` at level `k = 1`, `κ̌ = ǩ κ₀^∨` with
`(k + h∨)(ǩ + h∨) = 1`, so `ǩ = -5/3` and `κ̌(1, 1) = ǩ · ½ = -5/6`.
Catalogue: rt-def-feigin-frenkel-dual-level. -/
theorem slTwo_feiginFrenkelDualLevel :
    slTwoDatum.feiginFrenkelDualLevel slTwoForm slTwoForm_nondegenerate 1 1 = -5 / 6 := by
  have e : (slTwoDatum.levelEquiv _ slTwoForm_nondegenerate).symm 1 = 6⁻¹ := by
    rw [LinearEquiv.symm_apply_eq, levelEquiv, LinearEquiv.trans_apply,
      LinearEquiv.eq_symm_apply]
    ext
    rw [LinearMap.toPerfPair_apply, LinearMap.BilinForm.toDual_def, slTwoForm_sub_apply,
      slTwoDatum_apply]
    norm_num
  rw [feiginFrenkelDualLevel, LinearMap.add_apply, LinearMap.add_apply, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_coe, e, slTwoForm_sub_apply, slTwoDatum_flip_criticalCoweightForm]
  norm_num

end SlTwo

section Torus

/-- The root datum of the rank-one torus over `ℚ`: no roots, pairing `⟨x, y⟩ = xy`. -/
noncomputable def torusDatum : RootPairing Empty ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  root := ⟨Empty.elim, fun a ↦ a.elim⟩
  coroot := ⟨Empty.elim, fun a ↦ a.elim⟩
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The torus has no roots, so it is crystallographic. -/
instance : torusDatum.IsCrystallographic := ⟨fun i ↦ i.elim⟩

/-- The rank-one torus is irreducible. -/
instance : torusDatum.IsIrreducible := isIrreducible_rat _

/-- The torus has no roots, so it is reduced. -/
instance : torusDatum.IsReduced := ⟨fun i ↦ i.elim⟩

/-- The empty base of the torus. -/
noncomputable def torusBase : torusDatum.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

end Torus

end RootPairing

namespace ComplementaryLemmas.CriticalCenter

open LieAlgebra LieAlgebra.IsKilling FormalAffineKacMoody KacMoodyModules Sugawara
open scoped IsMulCommutative

section Degree

variable {K : Type u} [Field K] [CharZero K] {L : Type v} [LieRing L] [LieAlgebra K L]
  {κ : LinearMap.BilinForm K L} {hκ : κ.lieInvariant L} {hκs : κ.IsSymm}
  {z : CompletedCenter K L κ hκ hκs} {m n : ℤ}

/-- The left ideal of the affine algebra that `t ^ N 𝔤[[t]]` generates. -/
def congruenceIdeal (κ : LinearMap.BilinForm K L) (hκ : κ.lieInvariant L) (hκs : κ.IsSymm) (N : ℕ) :
    Submodule (Enveloping K L κ hκ hκs) (Enveloping K L κ hκ hκs) :=
  Submodule.span _ (loop K L κ hκ hκs '' FormalLoopAlgebra.congruence K L N)

/-- The operator `L₀` keeps this left ideal. -/
theorem energy_mem_congruenceIdeal {N : ℕ} {a : Enveloping K L κ hκ hκs}
    (ha : a ∈ congruenceIdeal κ hκ hκs N) : energy κ hκ hκs a ∈ congruenceIdeal κ hκ hκs N := by
  induction ha using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x hx hx' =>
    rw [smul_eq_mul, energy_mul]
    exact add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hx')
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rw [energy_loop]
    exact neg_mem (Submodule.subset_span ⟨_, (euler_mem_congruence hu).1, rfl⟩)

/-- The quotient by this left ideal is a smooth module. -/
theorem isSmooth_congruenceIdeal (N : ℕ) :
    IsSmooth K L κ hκ hκs (Enveloping K L κ hκ hκs ⧸ congruenceIdeal κ hκ hκs N) := by
  refine isSmooth_of_span_eq_top (s := {Submodule.Quotient.mk 1}) (eq_top_iff.2 fun v _ ↦ ?_)
    (Set.singleton_subset_iff.2 ⟨N, fun u hu ↦ ?_⟩)
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact Submodule.mem_span_singleton.2 ⟨a, by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]⟩
  · rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨u, hu, rfl⟩

/-- An element of the centre with two degrees kills the generator of this module. -/
theorem centerAction_mk_one_eq_zero (hm : HasDegree m z) (hn : HasDegree n z) (h : m ≠ n) (N : ℕ) :
    centerAction z (isSmooth_congruenceIdeal N) (Submodule.Quotient.mk 1) = 0 := by
  let D : Enveloping K L κ hκ hκs ⧸ congruenceIdeal κ hκ hκs N →+
      Enveloping K L κ hκ hκs ⧸ congruenceIdeal κ hκ hκs N :=
    QuotientAddGroup.map _ _ (energy κ hκ hκs).toAddMonoidHom fun _ ↦ energy_mem_congruenceIdeal
  have hD (a : Enveloping K L κ hκ hκs) (x) : D (a • x) = energy κ hκ hκs a • x + a • D x := by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (energy_mul a b)
  have h1 : D (Submodule.Quotient.mk 1) = 0 :=
    congrArg Submodule.Quotient.mk ((congrArg _ (map_one (algebraMap K _)).symm).trans
      (derivation_algebraMap (A := Enveloping K L κ hκ hκs) energy_mul 1))
  have h2 := (hm.map_centerAction (isSmooth_congruenceIdeal N) hD h1).symm.trans
    (hn.map_centerAction (isSmooth_congruenceIdeal N) hD h1)
  rw [← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K, ← sub_eq_zero, ← sub_smul,
    smul_eq_zero, sub_eq_zero, Int.cast_inj] at h2
  exact h2.resolve_left h

/-- An element of the centre that is not zero has at most one degree. -/
theorem eq_zero_of_hasDegree (hm : HasDegree m z) (hn : HasDegree n z) (h : m ≠ n) : z = 0 := by
  have key (M : SmoothModule K L κ hκ hκs) (x : M.obj) : centerAction z M.property x = 0 := by
    obtain ⟨N, hN⟩ := M.property x
    let F : Enveloping K L κ hκ hκs ⧸ congruenceIdeal κ hκ hκs N →ₗ[Enveloping K L κ hκ hκs]
        M.obj :=
      Submodule.liftQ _ (LinearMap.toSpanSingleton _ M.obj x) <| Submodule.span_le.2 <| by
        rintro _ ⟨u, hu, rfl⟩
        exact hN u hu
    have hF : F (Submodule.Quotient.mk 1) = x := one_smul _ x
    have h3 := map_centerAction z (isSmooth_congruenceIdeal N) M.property F
      (Submodule.Quotient.mk 1)
    rw [centerAction_mk_one_eq_zero hm hn h, map_zero, hF] at h3
    exact h3.symm
  exact CategoryTheory.CatCenter.ext _ _ fun M ↦
    CategoryTheory.ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (key M)))

end Degree

section Center

variable {K : Type u} [Field K] [CharZero K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {z w : criticalCompletedCenter K L} {n : ℤ}
  {hκ : (kacMoodyForm K L).lieInvariant L} {hκs : (kacMoodyForm K L).IsSymm}

/-- The class in `Z₀` of an element of degree zero. -/
def zeroClass (hz : HasDegree 0 z) : DegreeZeroCenter K L :=
  Ideal.Quotient.mk _ ⟨z, hz⟩

/-- An element of degree zero acts through its image in `Z(𝔤)` on every vector of a smooth module
that `t 𝔤[[t]]` kills, as on the part of degree zero of a Wakimoto module.
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
theorem app_eq_toCenter_smul (hz : HasDegree 0 z) (M : SmoothModule K L (kacMoodyForm K L) hκ hκs)
    (m : M.obj) (hm : ∀ u ∈ FormalLoopAlgebra.congruence K L 1,
      loop K L (kacMoodyForm K L) hκ hκs u • m = 0) :
    (z.app M).hom m =
      constantLoops (kacMoodyForm K L) hκ hκs (zeroClass hz).toCenter • m :=
  app_eq_degreeZeroMap_smul K L (kacMoodyForm K L) _ _ ⟨z, hz⟩ M m hm

/-- On the module induced from a representation `V` of `𝔤` the elements of degree zero act on `V`
through `Z(𝔤)`.
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
theorem centerAction_toInduced (hz : HasDegree 0 z) (V : Type (max u v)) [AddCommGroup V]
    [Module (UniversalEnvelopingAlgebra K L) V] (x : V) :
    centerAction z (isSmooth_induced V) (toInduced (kacMoodyForm K L) hκ hκs V x) =
      toInduced (kacMoodyForm K L) hκ hκs V
        (((zeroClass hz).toCenter : UniversalEnvelopingAlgebra K L) • x) :=
  (app_eq_toCenter_smul hz ⟨ModuleCat.of _ _, isSmooth_induced V⟩ (toInduced _ hκ hκs V x)
    fun _ hu ↦ loop_smul_toInduced_eq_zero hu x).trans (constantLoops_smul_toInduced _ x)

/-- The image in `Z(𝔤)` is the only element of `U(𝔤)` through which an element of degree zero acts
on these vectors.
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
theorem toCenter_eq (hz : HasDegree 0 z) {c : UniversalEnvelopingAlgebra K L}
    (hc : ∀ (M : SmoothModule K L (kacMoodyForm K L) hκ hκs) (m : M.obj),
      (∀ u ∈ FormalLoopAlgebra.congruence K L 1,
        loop K L (kacMoodyForm K L) hκ hκs u • m = 0) →
      (z.app M).hom m = constantLoops (kacMoodyForm K L) hκ hκs c • m) :
    ((zeroClass hz).toCenter : UniversalEnvelopingAlgebra K L) = c := by
  have h := centerAction_toInduced (hκ := hκ) (hκs := hκs) hz (UniversalEnvelopingAlgebra K L) 1
  have h' : centerAction z (isSmooth_induced (UniversalEnvelopingAlgebra K L))
      (toInduced (kacMoodyForm K L) hκ hκs _ 1) =
        constantLoops (kacMoodyForm K L) hκ hκs c • toInduced _ hκ hκs _ 1 :=
    hc ⟨ModuleCat.of _ _, isSmooth_induced _⟩ (toInduced _ hκ hκs _ 1) fun _ hu ↦
      loop_smul_toInduced_eq_zero hu 1
  rw [h, constantLoops_smul_toInduced, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h'
  exact toInduced_injective (kacMoodyForm K L) hκ hκs _ h'

/-- The product of an element of negative degree with one of the opposite degree is zero in `Z₀`.
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
theorem zeroClass_mul_eq_zero (hz : HasDegree n z) (hw : HasDegree (-n) w) (hn : n < 0) :
    zeroClass (z := z * w) (by simpa using hz.mul hw) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 <| (Submodule.mem_iInf _).2 fun _ ↦
    Submodule.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨n, hn, hz⟩))

end Center

section Sugawara

variable {K : Type u} [Field K] [CharZero K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  {hκ : (kacMoodyForm K L).lieInvariant L} {hκs : (kacMoodyForm K L).IsSymm}

/-- Example: for semisimple `𝔤` the Segal–Sugawara element of the vector field `t∂_t` has degree
zero and goes to the Casimir element of the Killing form.
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
theorem toCenter_sugawara (hz : HasDegree 0 (centralElement K L hκ hκs PowerSeries.X)) :
    ((zeroClass hz).toCenter : UniversalEnvelopingAlgebra K L) = killingCasimir K L :=
  toCenter_eq hz fun M _ ↦ centralElement_X_app M

/-- The Segal–Sugawara element of the vector field `t∂_t` has degree zero. -/
theorem hasDegree_sugawara : HasDegree 0 (centralElement K L hκ hκs PowerSeries.X) := by
  simpa using hasDegree_centralElement (hκ := hκ) (hκs := hκs) 1

variable (K L) in
/-- Example: for `𝔤 ≠ 0` semisimple the image of `Z₀` in `Z(𝔤)` has more than the scalars.
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
theorem exists_toCenter_ne_algebraMap [Nontrivial L] :
    ∃ z : DegreeZeroCenter K L, ∀ c : K, z.toCenter ≠ algebraMap K _ c :=
  ⟨zeroClass hasDegree_sugawara, fun c h ↦
    killingCasimir_ne_algebraMap c ((toCenter_sugawara _).symm.trans (congrArg Subtype.val h))⟩

variable {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- The values at `λ` are an algebra map: `Z₀` maps to the algebra of functions on `𝔥*`.
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
theorem exists_algHom_toFunctions (l : Dual K H) :
    ∃ φ : DegreeZeroCenter K L →ₐ[K] K, ∀ z, φ z = z.toFunctions H b l := by
  obtain ⟨φ, hφ⟩ := HarishChandra.exists_algHom_infinitesimalCharacter b l
  exact ⟨φ.comp DegreeZeroCenter.toCenter, fun z ↦ hφ _⟩

/-- The functions on `𝔥*` given by `Z₀` are invariant under the Weyl group.
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
theorem toFunctions_smul (w : (rootSystem H).weylGroup) (z : DegreeZeroCenter K L) (l : Dual K H) :
    z.toFunctions H b (w • l) = z.toFunctions H b l :=
  HarishChandra.infinitesimalCharacter_smul w l _

/-- The value at `λ` is the scalar by which an element of degree zero acts on a vector of highest
weight `λ - ρ`, as in the contragredient Verma module.
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
theorem centerAction_highest {z : criticalCompletedCenter K L} (hz : HasDegree 0 z)
    {V : Type (max u v)} [AddCommGroup V] [Module K V] [Module (UniversalEnvelopingAlgebra K L) V]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) V] {x : V} {l : Dual K H}
    (hn : ∀ α : H.root, b.IsPos α → ∀ y ∈ LieAlgebra.rootSpace H (α.1 : H → K),
      UniversalEnvelopingAlgebra.ι K y • x = 0)
    (hx : ∀ h : H, UniversalEnvelopingAlgebra.ι K (h : L) • x = (l - b.rho) h • x) :
    centerAction z (isSmooth_induced V) (toInduced (kacMoodyForm K L) hκ hκs V x) =
      toInduced (kacMoodyForm K L) hκ hκs V ((zeroClass hz).toFunctions H b l • x) := by
  rw [centerAction_toInduced hz, HarishChandra.smul_highest hn hx, sub_add_cancel]
  rfl

/-- Example: the Segal–Sugawara element of degree zero goes to the function `(λ, λ) - (ρ, ρ)`, by
which the Casimir element acts in highest weight `λ - ρ`. Here `(·, ·)` is the form on `𝔥*` dual to
the Killing form.
Catalogue: rt-def-degree-zero-reduced-center-z-0-map-weyl-invariant-functions-. -/
theorem toFunctions_sugawara (hz : HasDegree 0 (centralElement K L hκ hκs PowerSeries.X))
    (l : Dual K H) : DegreeZeroCenter.toFunctions H b (Ideal.Quotient.mk _ ⟨_, hz⟩) l =
      l ((cartanEquivDual H).symm l) - b.rho ((cartanEquivDual H).symm b.rho) :=
  (congrArg (infinitesimalCharacter H b l) (Subtype.ext (toCenter_sugawara hz))).trans
    (HarishChandra.infinitesimalCharacter_killingCasimir b l)

end Sugawara

end ComplementaryLemmas.CriticalCenter

end
