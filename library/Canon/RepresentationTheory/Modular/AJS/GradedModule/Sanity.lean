import Canon.RepresentationTheory.Modular.AJS.GradedModule
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported

universe w

open GradedModule CategoryTheory DualNumber WeaklyEquivariantModuleCat

namespace AJSGradedModuleSanity

instance fact_one_lt_three : Fact (1 < 3) := ⟨by decide⟩

section Hom

variable {Y R A M N : Type*} [AddCommGroup Y] [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [AddCommMonoid N] [Module A N] [Module R N]
  [IsScalarTower R A N]

/-- `Hom_A(M,N)_μ = Hom^0_A(M(μ), N)` (AJS E.1(2), first equality).
Catalogue: rt-def-graded-hom-module. -/
theorem homWeight_weightShift_zero (ℳ : Y → Submodule R M) (𝒩 : Y → Submodule R N) (μ : Y) :
    homWeight (A := A) (weightShift ℳ μ) 𝒩 0 = homWeight ℳ 𝒩 μ := by
  ext f
  constructor
  · intro h ν m hm
    have h' : f m ∈ 𝒩 (ν + μ + 0) := h (ν + μ) m (by simpa [weightShift] using hm)
    simpa using h'
  · intro h ν m hm
    have h' : f m ∈ 𝒩 (ν - μ + μ) := h (ν - μ) m hm
    simpa using h'

/-- `Hom_A(M,N)_μ = Hom^0_A(M, N(-μ))` (AJS E.1(2), second equality).
Catalogue: rt-def-graded-hom-module. -/
theorem homWeight_zero_weightShift_neg (ℳ : Y → Submodule R M) (𝒩 : Y → Submodule R N) (μ : Y) :
    homWeight (A := A) ℳ (weightShift 𝒩 (-μ)) 0 = homWeight ℳ 𝒩 μ := by
  ext f
  constructor
  · intro h ν m hm
    have h' : f m ∈ weightShift 𝒩 (-μ) (ν + 0) := h ν m hm
    simpa [weightShift] using h'
  · intro h ν m hm
    have h' : f m ∈ 𝒩 (ν + μ) := h ν m hm
    simpa [weightShift] using h'

/-- For `Y = ℤ`, `Hom_A(M,N)_n` is Fiebig's `Hom^n_A(M,N) = Hom_A(M, N{n})`.
Catalogue: rt-def-graded-hom-module. -/
theorem homWeight_eq_homOfDegree (ℳ : ℤ → Submodule R M) (𝒩 : ℤ → Submodule R N) (n : ℤ) :
    homWeight (A := A) ℳ 𝒩 n = homOfDegree ℳ 𝒩 n := by
  ext f
  exact Iff.rfl

end Hom

/-- `⊕_{i ∈ ℤ} ℚ e_i` with `M_i = ℚ e_i`. -/
abbrev lineGrading : ℤ → Submodule ℚ (ℤ →₀ ℚ) := fun i => Finsupp.supported ℚ ℚ ({i} : Set ℤ)

/-- `e_i ↦ e_{2i}`, homogeneous of no single degree. -/
noncomputable abbrev doubling : (ℤ →₀ ℚ) →ₗ[ℚ] (ℤ →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ (fun i : ℤ => 2 * i)

/-- For `M` not finitely generated, `Hom^•_A(M,N) ≠ Hom_A(M,N)`: the map `e_i ↦ e_{2i}` of
`⊕_i ℚ e_i` is not a finite sum of homogeneous maps.
Catalogue: rt-def-graded-hom-module. -/
theorem doubling_not_mem_gradedHom : doubling ∉ gradedHom (A := ℚ) lineGrading lineGrading := by
  classical
  intro hf
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, ∀ i,
      ↑(doubling (Finsupp.single i 1)).support ⊆ (fun μ => i + μ) '' (S : Set ℤ) := by
    refine Submodule.iSup_induction (motive := fun g : (ℤ →₀ ℚ) →ₗ[ℚ] (ℤ →₀ ℚ) =>
      ∃ S : Finset ℤ, ∀ i, ↑(g (Finsupp.single i 1)).support ⊆ (fun μ => i + μ) '' (S : Set ℤ))
      _ hf ?_ ?_ ?_
    · intro μ g hg
      refine ⟨{μ}, fun i => ?_⟩
      have h : g (Finsupp.single i 1) ∈ lineGrading (i + μ) :=
        hg i _ (Finsupp.single_mem_supported ℚ (1 : ℚ) (Set.mem_singleton i))
      rw [Finsupp.mem_supported] at h
      simpa using h
    · exact ⟨∅, fun i => by simp⟩
    · rintro g g' ⟨S, hS⟩ ⟨S', hS'⟩
      refine ⟨S ∪ S', fun i => ?_⟩
      refine (Finset.coe_subset.2 Finsupp.support_add).trans ?_
      rw [Finset.coe_union]
      exact Set.union_subset ((hS i).trans (Set.image_mono (by simp)))
        ((hS' i).trans (Set.image_mono (by simp)))
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset S
  have h2 : 2 * i ∈ (fun μ => i + μ) '' (S : Set ℤ) :=
    hS i (by simp [doubling, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single])
  obtain ⟨μ, hμ, hμe⟩ := h2
  have hμi : μ = i := by simp only at hμe; omega
  exact hi (hμi ▸ Finset.mem_coe.1 hμ)

/-- BM's shift `M(1)^i = M^{i+1}` (`GradedModule.shift ℳ 1`) is AJS's `M(-1)`:
`shift ℳ n = weightShift ℳ (-n)`.
Catalogue: rt-not-grading-shift-m. -/
theorem shift_eq_weightShift_neg {M σ : Type*} [SetLike σ M] (ℳ : ℤ → σ) (n : ℤ) :
    GradedModule.shift ℳ n = weightShift ℳ (-n) := by
  funext i
  simp [GradedModule.shift, weightShift]

section Completion

/-- `ℚ` in every degree. -/
abbrev constGrading : ℤ → Submodule ℚ ℚ := fun _ => ⊤

/-- The family `Σ_{i ≥ r} 1`. -/
def tail (r : ℤ) : (i : ℤ) → constGrading i :=
  fun i => ⟨if r ≤ i then 1 else 0, Submodule.mem_top⟩

/-- The constant family `(1)_{i ∈ ℤ}`. -/
def ones : (i : ℤ) → constGrading i := fun _ => ⟨1, Submodule.mem_top⟩

/-- Test (AJS E.7): for every `r`, the family `Σ_{i≥r} 1`, with infinitely many nonzero terms,
lies in `M̂` (so `M̂ ⊇ ∏_{i≥r} M_i`, not only `⊕_i M_i`).
Catalogue: rt-con-completion-z-graded-module-respect-grading-filtration. -/
theorem tail_mem_completion (r : ℤ) : tail r ∈ completion constGrading :=
  Submodule.mem_iSup_of_mem r fun i hi => Subtype.ext (by simp [tail, not_le.2 hi])

/-- The constant family `1` (unbounded below) is not in `M̂`: `M̂ ≠ ∏_{i ∈ ℤ} M_i`.
Catalogue: rt-con-completion-z-graded-module-respect-grading-filtration. -/
theorem ones_not_mem_completion : ones ∉ completion constGrading := by
  intro h
  have hd : Directed (· ≤ ·) (completionFiltration constGrading) := fun j j' =>
    ⟨min j j', fun m hm i hi => hm i (hi.trans_le (min_le_left _ _)),
      fun m hm i hi => hm i (hi.trans_le (min_le_right _ _))⟩
  obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed _ hd).1 h
  have h1 := congrArg Subtype.val (hj (j - 1) (by omega))
  simp [ones] at h1

/-- The filtration decreases: `∏_{i≥j} M_i ⊆ ∏_{i≥j-1} M_i`.
Catalogue: rt-con-completion-z-graded-module-respect-grading-filtration. -/
theorem completionFiltration_le_pred {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (ℳ : ℤ → Submodule R M) (j : ℤ) :
    completionFiltration ℳ j ≤ completionFiltration ℳ (j - 1) :=
  fun _ hm i hi => hm i (by omega)

end Completion

section Conc

variable {R M X : Type*} [Ring R] [AddCommGroup M] [Module R M] [DecidableEq X]

/-- The grading with all of `M` in degree `ν`. -/
def conc (ν : X) : X → Submodule R M := fun i => if i = ν then ⊤ else ⊥

/-- The grading `conc ν` is a direct sum decomposition. -/
theorem conc_isInternal (ν : X) : DirectSum.IsInternal (conc (R := R) (M := M) ν) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun i => ?_, eq_top_iff.2 (le_iSup_of_le ν (by simp [conc]))⟩
  by_cases h : i = ν
  · subst h
    have hb : (⨆ (j) (_ : j ≠ i), conc (R := R) (M := M) i j) = ⊥ :=
      iSup₂_eq_bot.2 fun j hj => if_neg hj
    rw [hb]
    exact disjoint_bot_right
  · simp only [conc, if_neg h, disjoint_bot_left]

noncomputable instance (ν : X) : DirectSum.Decomposition (conc (R := R) (M := M) ν) :=
  (conc_isInternal ν).chooseDecomposition

end Conc

instance conc_gradedSMul {k U M X : Type*} [CommRing k] [Ring U] [Algebra k U] [AddCommGroup M]
    [Module U M] [Module k M] [IsScalarTower k U M] [AddCommGroup X] [DecidableEq X] (ν : X) :
    SetLike.GradedSMul (conc (R := k) (M := U) (0 : X)) (conc (R := k) (M := M) ν) where
  smul_mem := by
    intro i j a m ha hm
    rw [vadd_eq_add]
    by_cases hi : i = 0
    · subst hi
      rw [zero_add]
      by_cases hj : j = ν
      · simp [conc, hj]
      · simp only [conc, if_neg hj, Submodule.mem_bot] at hm ⊢
        rw [hm, smul_zero]
    · simp only [conc, if_neg hi, Submodule.mem_bot] at ha
      rw [ha, zero_smul]
      exact zero_mem _

section Equivariant

variable {k U X c : Type*} [CommRing k] [Ring U] [Algebra k U] [AddCommGroup X] [DecidableEq X]
  [AddCommGroup c] [Module k c] {𝒰 : X → Submodule k U}

/-- `α_C(x)` acts on the weight space `M_ν` by the scalar `dν(x)`.
Catalogue: rt-def-enlarged-equivariant-module-categories-mod-fg. -/
theorem torusDerivative_of_mem (d : X →+ Module.Dual k c) (M : WeaklyEquivariantModuleCat.{w} 𝒰)
    {ν : X} {m : M.carrier} (hm : m ∈ M.grading ν) (x : c) :
    torusDerivative d M x m = d ν x • m := by
  rw [torusDerivative, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hm]
  exact DirectSum.toModule_lof (M := fun i => M.grading i) k ν ⟨m, hm⟩

/-- Condition (i): a module lying entirely in weight `0` is killed by every weight vector of `U`
of nonzero weight.
Catalogue: rt-def-weakly-equivariant-categories-mod-c-fg. -/
theorem smul_eq_zero_of_grading_zero_eq_top (M : WeaklyEquivariantModuleCat.{w} 𝒰)
    (hM : M.grading 0 = ⊤) {α : X} (hα : α ≠ 0) {u : U} (hu : u ∈ 𝒰 α) (m : M.carrier) :
    u • m = 0 := by
  have hm0 : m ∈ M.grading 0 := by rw [hM]; exact Submodule.mem_top
  have h1 := SetLike.GradedSMul.smul_mem (A := 𝒰) (B := M.grading) hu hm0
  rw [vadd_eq_add, add_zero] at h1
  have h0 : u • m ∈ M.grading 0 := by rw [hM]; exact Submodule.mem_top
  rw [← DirectSum.decompose_of_mem_same M.grading h1]
  exact DirectSum.decompose_of_mem_ne M.grading h0 hα.symm

/-- Condition (i) excludes objects: if `1 ∈ U` has a nonzero weight `α`, every object is zero
(`m ∈ M_ν` gives `m = 1 • m ∈ M_{α+ν}`, and `M_ν ∩ M_{α+ν} = 0`).
Catalogue: rt-def-weakly-equivariant-categories-mod-c-fg. -/
theorem subsingleton_of_one_mem_weight {α : X} (hα : α ≠ 0) (h1 : (1 : U) ∈ 𝒰 α)
    (M : WeaklyEquivariantModuleCat.{w} 𝒰) : Subsingleton M.carrier := by
  have hhom : ∀ ν, ∀ m ∈ M.grading ν, m = 0 := by
    intro ν m hm
    have hs := SetLike.GradedSMul.smul_mem (A := 𝒰) (B := M.grading) h1 hm
    rw [vadd_eq_add, one_smul] at hs
    rw [← DirectSum.decompose_of_mem_same M.grading hs]
    exact DirectSum.decompose_of_mem_ne M.grading hm (by simpa using hα)
  have hall : ∀ m : M.carrier, m = 0 := fun m => by
    induction m using DirectSum.Decomposition.inductionOn M.grading with
    | zero => rfl
    | @homogeneous ν m => exact hhom ν m m.2
    | add m m' hm hm' => rw [hm, hm', add_zero]
  exact ⟨fun a b => by rw [hall a, hall b]⟩

/-- The zero module, placed in weight `0`. -/
noncomputable abbrev zeroObj (𝒰 : X → Submodule k U) : WeaklyEquivariantModuleCat.{w} 𝒰 where
  carrier := PUnit
  grading := conc 0
  gradedSMul := ⟨fun _ _ _ _ _ _ => by rw [Subsingleton.elim (_ • _) 0]; exact zero_mem _⟩

/-- The zero object `zeroObj 𝒰` of the category `mod^{C,fg}(U)` of weakly equivariant modules is
a zero object: every object has exactly one morphism to it and exactly one morphism from it.
Catalogue: rt-def-weakly-equivariant-categories-mod-c-fg. -/
theorem zeroObj_unique_hom (M : WeaklyEquivariantModuleCat.{w} 𝒰) :
    Nonempty (Unique (M ⟶ zeroObj 𝒰)) ∧ Nonempty (Unique (zeroObj 𝒰 ⟶ M)) := by
  refine ⟨⟨⟨⟨⟨0, fun _ _ _ => ?_⟩⟩, fun f => ?_⟩⟩, ⟨⟨⟨⟨0, fun _ _ _ => zero_mem _⟩⟩,
    fun f => ?_⟩⟩⟩
  · rw [LinearMap.zero_apply]; exact zero_mem _
  · exact Hom.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  · refine Hom.ext (LinearMap.ext fun x => ?_)
    rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- Degenerate case `C = 1` (`X = Unit`): every `U`-linear map between objects is a morphism, so
`mod^{C,fg}(U)` is `mod^{fg}(U)`.
Catalogue: rt-def-weakly-equivariant-categories-mod-c-fg. -/
theorem exists_hom_of_unit {𝒰₁ : Unit → Submodule k U}
    (M N : WeaklyEquivariantModuleCat.{w} 𝒰₁) (f : M.carrier →ₗ[U] N.carrier) :
    ∃ g : M ⟶ N, g.hom = f := by
  have htop : ∀ n : N.carrier, n ∈ N.grading () := fun n => by
    induction n using DirectSum.Decomposition.inductionOn N.grading with
    | zero => exact zero_mem _
    | homogeneous m => exact m.2
    | add m m' hm hm' => exact add_mem hm hm'
  exact ⟨⟨f, fun _ _ _ => htop _⟩, rfl⟩

/-- `mod^gr(U) ⊆ mod^{fg}(U, C)`: if `α_g = α_C` then `α_g - α_C` is nilpotent.
Catalogue: rt-def-graded-enhancement-mod-gr. -/
theorem isNilpotentTwist_of_isTorusCompatible (φ : c →ₗ[k] U) (d : X →+ Module.Dual k c)
    (M : WeaklyEquivariantModuleCat.{w} 𝒰) (h : IsTorusCompatible φ d M) :
    IsNilpotentTwist φ d M := by
  intro x
  have h0 : DistribSMul.toLinearMap k M.carrier (φ x) - torusDerivative d M x = 0 := by
    refine LinearMap.ext fun m => ?_
    induction m using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp
    | @homogeneous ν m =>
      rw [LinearMap.sub_apply, DistribSMul.toLinearMap_apply, torusDerivative_of_mem d M m.2,
        h ν m m.2 x, sub_self, LinearMap.zero_apply]
    | add m m' hm hm' => simp only [map_add, hm, hm', LinearMap.zero_apply, add_zero]
  rw [h0]
  exact IsNilpotent.zero

end Equivariant

section Examples

/-- `k = F_3`. -/
abbrev F3 : Type := ZMod 3

/-- `d : ℤ = X*(G_m) → c^*`, `dν(x) = ν x` on `c = k`; `dν = 0` iff `3 ∣ ν`. -/
def dF : ℤ →+ Module.Dual F3 F3 where
  toFun n := (n : F3) • LinearMap.id
  map_zero' := by simp
  map_add' a b := by simp [add_smul]

/-- The value of `dF`. -/
theorem dF_apply (n : ℤ) (x : F3) : dF n x = n * x := rfl

/-- `U = k` in weight `0`. -/
abbrev weightsF : ℤ → Submodule F3 F3 := conc 0

/-- The module `k` placed in weight `ν`, with `c` acting through `φ = id`. -/
noncomputable abbrev objF (ν : ℤ) : WeaklyEquivariantModuleCat weightsF where
  carrier := F3
  grading := conc ν

/-- Grading preservation excludes maps: the identity of `k`, a `U`-linear map, is not a morphism
from `k` in weight `1` to `k` in weight `2` (it sends `M_1 = k` outside `N_1 = 0`).
Catalogue: rt-def-weakly-equivariant-categories-mod-c-fg. -/
theorem not_exists_hom_objF_one_two_id : ¬ ∃ f : objF 1 ⟶ objF 2, f.hom = LinearMap.id := by
  rintro ⟨f, hf⟩
  have h := f.map_grading 1 1 (by simp [objF, conc])
  rw [hf] at h
  simp [objF, conc] at h

/-- The module `k` in weight `1`, on which `c` acts by `x ↦ x = d1(x)`, is in `mod^gr`.
Catalogue: rt-def-graded-enhancement-mod-gr. -/
theorem objF_one_isTorusCompatible :
    IsTorusCompatible (𝒰 := weightsF) (LinearMap.id : F3 →ₗ[F3] F3) dF (objF 1) := by
  intro ν m hm x
  by_cases hν : ν = 1
  · subst hν
    show x * m = dF 1 x * m
    simp [dF_apply]
  · have : m = 0 := by simpa [objF, conc, hν] using hm
    simp [this]

/-- The same module in weight `0` is not in `mod^gr`: its `X`-grading does not induce the canonical
`X/p`-grading (`c` acts by `1 ≠ d0`).
Catalogue: rt-def-graded-enhancement-mod-gr. -/
theorem objF_zero_not_isTorusCompatible :
    ¬ IsTorusCompatible (𝒰 := weightsF) (LinearMap.id : F3 →ₗ[F3] F3) dF (objF 0) := by
  intro h
  have h1 : (1 : F3) * 1 = dF 0 1 * 1 := h 0 1 (by simp [objF, conc]) 1
  simp at h1

/-- In weight `1`, `α_g - α_C = 0` is nilpotent: the object is in `mod^{fg}(U, C)`.
Catalogue: rt-def-enlarged-equivariant-module-categories-mod-fg. -/
theorem objF_one_isNilpotentTwist :
    IsNilpotentTwist (𝒰 := weightsF) (LinearMap.id : F3 →ₗ[F3] F3) dF (objF 1) := by
  intro x
  have h0 : DistribSMul.toLinearMap F3 (objF 1).carrier ((LinearMap.id : F3 →ₗ[F3] F3) x) -
      torusDerivative dF (objF 1) x = 0 := by
    refine LinearMap.ext fun m => ?_
    rw [LinearMap.sub_apply, torusDerivative_of_mem dF (objF 1) (ν := 1) (by simp [objF, conc]) x]
    show x * m - dF 1 x * m = 0
    simp [dF_apply]
  rw [h0]
  exact IsNilpotent.zero

/-- In weight `0`, `α_g(1) - α_C(1) = id` is not nilpotent: the object is not in `mod^{fg}(U, C)`.
Catalogue: rt-def-enlarged-equivariant-module-categories-mod-fg. -/
theorem objF_zero_not_isNilpotentTwist :
    ¬ IsNilpotentTwist (𝒰 := weightsF) (LinearMap.id : F3 →ₗ[F3] F3) dF (objF 0) := by
  intro h
  have h0 : DistribSMul.toLinearMap F3 (objF 0).carrier ((LinearMap.id : F3 →ₗ[F3] F3) 1) -
      torusDerivative dF (objF 0) 1 = 1 := by
    refine LinearMap.ext fun m => ?_
    rw [LinearMap.sub_apply, torusDerivative_of_mem dF (objF 0) (ν := 0) (by simp [objF, conc]) 1]
    show 1 * m - dF 0 1 * m = m
    simp
  exact not_isNilpotent_one (h0 ▸ h 1)

/-- `U = k[ε]`, in weight `0`. -/
abbrev weightsU : ℤ → Submodule F3 (DualNumber F3) := conc 0

/-- `φ(x) = x(1 + ε)`, not semisimple on `U`. -/
noncomputable def φU : F3 →ₗ[F3] DualNumber F3 := LinearMap.toSpanSingleton F3 _ (1 + ε)

/-- The free module `U` placed in weight `1`. -/
noncomputable abbrev objU : WeaklyEquivariantModuleCat weightsU where
  carrier := DualNumber F3
  grading := conc 1

/-- `α_g(x) - α_C(x) = x ε` is nilpotent on `objU`, which is thus in `mod^{fg}(U, C)`.
Catalogue: rt-def-enlarged-equivariant-module-categories-mod-fg. -/
theorem objU_isNilpotentTwist : IsNilpotentTwist (𝒰 := weightsU) φU dF objU := by
  intro x
  have ht : ∀ n : DualNumber F3, torusDerivative dF objU x n = x • n := fun n => by
    rw [torusDerivative_of_mem dF objU (ν := 1) (by simp [objU, conc]) x]
    simp [dF_apply]
  refine ⟨2, LinearMap.ext fun m => ?_⟩
  simp only [pow_two, Module.End.mul_apply, LinearMap.sub_apply, ht,
    DistribSMul.toLinearMap_apply, φU, LinearMap.toSpanSingleton_apply, LinearMap.zero_apply]
  simp only [smul_eq_mul, Algebra.smul_def]
  linear_combination (algebraMap F3 (DualNumber F3) x) ^ 2 * m *
    (eps_mul_eps : (ε * ε : DualNumber F3) = 0)

/-- `objU` is not in `mod^gr`: `φ(1) = 1 + ε` does not act as `d1(1) = 1`.
Catalogue: rt-def-graded-enhancement-mod-gr. -/
theorem objU_not_isTorusCompatible : ¬ IsTorusCompatible (𝒰 := weightsU) φU dF objU := by
  intro h
  have h1 := congrArg TrivSqZeroExt.snd (h 1 1 (by simp [objU, conc]) 1)
  simp [φU, dF_apply, Algebra.smul_def] at h1

/-- `objU` is an object of `mod^{fg}(U, C)`.
Catalogue: rt-def-enlarged-equivariant-module-categories-mod-fg. -/
theorem objU_mem_enlarged : ∃ M : EnlargedEquivariantModuleCat weightsU φU dF, M.obj = objU :=
  ⟨⟨objU, objU_isNilpotentTwist⟩, rfl⟩

/-- `objU` is not an object of `mod^gr(U)`: the enlargement is strict.
Catalogue: rt-def-graded-enhancement-mod-gr. -/
theorem objU_not_mem_gradedEnhancement (M : GradedEnhancementModuleCat weightsU φU dF) :
    M.obj ≠ objU :=
  fun h => objU_not_isTorusCompatible (h ▸ M.property)

end Examples

section Restricted

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `g = gl_1 = End(k)` over `k = F_3`, all of it the torus `t`. -/
abbrev gF : Type := Module.End F3 F3

/-- The root grading of `gl_1`: `g_0 = t = g`, no roots. -/
abbrev rootsF : ℤ → Submodule F3 gF := conc 0

/-- `h ↦ h(1)`, the coordinate on `t`. -/
def evF : rootsF 0 →ₗ[F3] F3 where
  toFun h := (h : gF) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `dν(h) = ν · h(1)`. -/
def dT : ℤ →+ Module.Dual F3 (rootsF 0) where
  toFun n := (n : F3) • evF
  map_zero' := by simp
  map_add' a b := by simp [add_smul]

/-- The one-dimensional module of weight `1` (`h` acting by `h(1)`) is a `(G_1)T`-module for the
`[p]`-map `f ↦ f^3` of `gl_1`.
Catalogue: rt-def-t-module-g-t-module. -/
theorem restrictedTorusModule_weight_one :
    Nonempty (LieModule.RestrictedTorusModule F3 gF F3 ℤ (fun f => f ^ 3) rootsF dT) := by
  refine ⟨⟨conc 1, inferInstance, ?_, ?_, ?_⟩⟩
  · intro x
    simp [ZMod.ringChar_zmod_n, LieModule.toEnd_module_end]
  · intro α ν x hx m hm
    by_cases hα : α = 0
    · subst hα
      rw [zero_add]
      by_cases hν : ν = 1
      · simp [conc, hν]
      · have : m = 0 := by simpa [conc, hν] using hm
        simp [this]
    · have : x = 0 := by simpa [conc, hα] using hx
      simp [this]
  · intro ν m hm h
    by_cases hν : ν = 1
    · subst hν
      have hh : (h : gF) m = m * (h : gF) 1 := by simpa using (h : gF).map_smul m 1
      rw [Module.End.lie_apply, hh]
      simp [dT, evF, mul_comm]
    · have : m = 0 := by simpa [conc, hν] using hm
      simp [this]

/-- No `(G_1)T`-module structure puts `k` in weight `0`: `t` would act by `d0 = 0`, not as `gl_1`.
Catalogue: rt-def-t-module-g-t-module. -/
theorem restrictedTorusModule_grading_ne_conc_zero (pMap : gF → gF)
    (S : LieModule.RestrictedTorusModule F3 gF F3 ℤ pMap rootsF dT) : S.grading ≠ conc 0 := by
  intro hS
  have h := S.weight 0 1 (by rw [hS]; simp [conc]) ⟨1, by simp [conc]⟩
  simp [dT] at h

/-- For the `[p]`-map `0`, `k` is not restricted (`1^3 ≠ 0`): no `(G_1)T`-module structure.
Catalogue: rt-def-t-module-g-t-module. -/
theorem restrictedTorusModule_isEmpty_of_pMap_zero :
    IsEmpty (LieModule.RestrictedTorusModule F3 gF F3 ℤ (fun _ => 0) rootsF dT) := by
  refine ⟨fun S => ?_⟩
  have h := S.restricted 1
  simp [ZMod.ringChar_zmod_n, LieModule.toEnd_module_end] at h

end Restricted

end AJSGradedModuleSanity

