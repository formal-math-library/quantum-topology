/-
Tests for the category `Rep_ħ G` of locally finite modules over the h-adic quantum group.
-/
import Canon.QuantumGroup.HadicLocallyFiniteRep
import Canon.QuantumGroup.HadicWeightRep.Sanity
import Canon.QuantumGroup.HadicWeightRepTensor
import Canon.Lemmas.QuantumGroup.HadicDiagRep
import Canon.Lemmas.QuantumGroup.HadicGl3Vector
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Nakayama

/-!
# Tests for the category `Rep_ħ G`

* Morphisms: they are the linear maps that commute with the action
  (`exists_category_hom_iff`), composed as maps; they preserve weights and the kernels of the
  `E i` and `F i`, and form a module over `ℂ⟦X⟧` (`exists_category_hom_add_smul`).
* The constants of the relations: `q_μ² = q ^ (μ, μ)` (`qRoot_mul_self`), `a_μμ = 2`
  (`cartanNumber_self`) and `a_μν = -1`, `a_νμ = -2` in type `B₂` (`cartanNumber_of_typeB`);
  the element `h` with `K_μ = exp (ħ H h)` exists and is unique
  (`existsUnique_forall_apply_eq_pairing`).
* The Serre relations in rank two: `E i` and `E j` commute for orthogonal roots
  (`E_mul_E_comm_of_pairing_eq_zero`), and `E_i² E_j - (q_i + q_i⁻¹) E_i E_j E_i + E_j E_i² = 0`
  for `a_ij = -1` (`serre_E_of_two_mul_pairing_eq_neg`); `E i` and `F j` commute for `i ≠ j`
  (`E_mul_F_comm_of_ne`).
* Tensor products: the tensor product of two weight representations of finite rank is an
  object, with the action through the coproduct (`ofWeightRep_tensorObj_apply_tmul`,
  `ofWeightRep_tensorObj_sl2Fund_E_apply`).
* A group of rank two: the vector representation of `U_ħ(𝔤𝔩₃)` is an object of `Rep_ħ GL₃`
  with three weights (`weightSpace_ofWeightRep_gl3Vector_ne_bot_iff`), on which `E_0` and `E_1`
  do not commute (`ofWeightRep_gl3Vector_E_mul_E_apply`, `exists_E_mul_E_ne`) and
  `[E_0, F_0] = diag (1, -1, 0)` (`ofWeightRep_gl3Vector_lie_E_F_apply`); on every object of
  `Rep_ħ GL₃` the Serre relations have exponent two (`serre_E_gl3`).
* Objects: they have no torsion (`smul_eq_zero_iff`), satisfy the relations of `U_ħ(𝔤)`
  (`H_add`, `H_smul`, `H_mul_comm`, `lie_H_E`, `lie_H_F`, `serre_E`, `serre_F`, and
  `exists_lie_E_F_apply_sub_eq`, which on a weight vector is the relation `lie_E_F_apply` with
  `K_i = q ^ (l, α i)`), and are locally finite (`not_linearIndependent_H_pow_apply`,
  `not_linearIndependent_E_pow_apply`, `not_linearIndependent_F_pow_apply`); an object is the
  directed union of its finite-rank submodules (`exists_isFiniteSubmodule_of_pair`).
* The reduction modulo `ħ` integrates to the group: the weights of an object lie in `Λ`
  (`mem_of_weightSpace_ne_bot`, `weightSpace_eq_bot_of_evenLattice`), and a nilpotent operator
  of `𝔥` vanishes modulo `ħ` (`exists_H_apply_eq_X_smul_of_H_mul_H_eq_zero`).
* The weight representations of finite rank form a full subcategory (`ofWeightRep`, through
  `isFiniteSubmodule_range`; `exists_category_hom_ofWeightRep_iff`,
  `ofWeightRepFunctorFullyFaithful`), which contains the fundamental representation of
  `U_ħ(𝔰𝔩₂)`; its endomorphisms are the scalars (`category_hom_sl2Fund_apply`).  They are the
  objects that are finitely generated and spanned by weight vectors
  (`finite_and_iSup_weightSpace_iff_exists_ofWeightRep_iso`).
* Direct sums: the direct sum of two objects is an object (`prod`, through
  `isFiniteSubmodule_prod`) and is their product in the category
  (`existsUnique_category_hom_prod`, `exists_category_hom_prod_inl_inr_fst_snd`).
* Objects of infinite rank: the torsion-free modules with zero action
  (`exists_linearEquiv_zero_iff`) and the regular representation of `𝔾_m` (`gmRegular`,
  `not_finite_gmRegular`).
* Objects that are not weight representations: for the torus `𝔾_m`, a character that depends
  on `ħ` (`gmHbarCharacter`, `weightSpace_gmHbarCharacter`) and a deformation of the trivial
  representation of rank two that is not semisimple (`gmJordan`,
  `iSup_weightSpace_gmJordan_ne_top`); for any datum, the twist of an object by a character of
  the centre that depends on `ħ` (`twist`, `twist_H_apply_of_mem_weightSpace`).
* What is not an object: modules with torsion (`not_nonempty_linearEquiv_quotient_X`), weights
  outside `Λ` (`weightSpace_eq_bot_of_evenLattice`), a Jordan block that does not depend on
  `ħ` (`not_forall_H_apply_eq_toLin'`).
-/

namespace QuantumGroup

namespace HadicLocallyFiniteRep

open PowerSeries CategoryTheory HadicWeightRep

noncomputable section

section Truncation

variable {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]

/-- The truncation of `exp (ħ A)` on a vector that `A` multiplies by a complex number `c`: the
truncation of the series `q ^ c = exp (c ħ)`. -/
theorem expTrunc_apply_of_apply_eq (n : ℕ) {A : Module.End ℂ⟦X⟧ M} {c : ℂ} {v : M}
    (h : A v = C c • v) :
    expTrunc n A v = (∑ m ∈ Finset.range n, C ((m.factorial : ℂ)⁻¹) * X ^ m * C c ^ m) • v := by
  have hpow : ∀ m : ℕ, (A ^ m) v = C c ^ m • v := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, Module.End.one_apply, one_smul]
    | succ m ih => rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ,
        mul_comm]
  rw [expTrunc, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [LinearMap.smul_apply, hpow, smul_smul]

/-- The series `q ^ c = exp (c ħ)` and its truncation at order `n` differ by a multiple of
`ħ^n`. -/
theorem X_pow_dvd_hadicPow_sub (c : ℂ) (n : ℕ) :
    (X : ℂ⟦X⟧) ^ n ∣ (hadicPow c : ℂ⟦X⟧) -
      ∑ m ∈ Finset.range n, C ((m.factorial : ℂ)⁻¹) * X ^ m * C c ^ m := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro k hk
  rw [map_sub, coeff_hadicPow, map_sum, Finset.sum_eq_single k]
  · rw [← map_pow, mul_assoc, mul_comm (X ^ k), ← mul_assoc, ← map_mul, coeff_C_mul_X_pow,
      if_pos rfl, div_eq_mul_inv, mul_comm, sub_self]
  · intro m _ hm
    rw [← map_pow, mul_assoc, mul_comm (X ^ m), ← mul_assoc, ← map_mul, coeff_C_mul_X_pow,
      if_neg (Ne.symm hm)]
  · intro h
    exact absurd (Finset.mem_range.mpr hk) h

end Truncation

section Submodule

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α]

/-! ### The constants `q_i` and `a_ij` of the relations -/

/-- The unit `q_μ` is a square root of `q ^ (μ, μ)`: for a root of square length `2` it is
`q`. -/
theorem qRoot_mul_self (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (μ : Module.Dual ℂ 𝔥) :
    qRoot B μ * qRoot B μ = hadicPow (B μ μ) := by
  rw [qRoot, ← hadicPow_add, add_halves]

/-- The diagonal Cartan numbers are `2`. -/
theorem cartanNumber_self (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (μ : Module.Dual ℂ 𝔥)
    (h : B μ μ ≠ 0) : cartanNumber B μ μ = 2 := by
  rw [cartanNumber, pairing_self, mul_div_assoc, div_self h, mul_one]

/-- The Cartan numbers are not symmetric: for a long root `μ` and a short root `ν` of type `B₂`,
with `(μ, μ) = 4`, `(ν, ν) = 2` and `(μ, ν) = -2`, they are `a_μν = -1` and `a_νμ = -2`. -/
theorem cartanNumber_of_typeB (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    (μ ν : Module.Dual ℂ 𝔥) (hμ : B μ μ = 4) (hν : B ν ν = 2) (hμν : pairing B μ ν = -2) :
    cartanNumber B μ ν = -1 ∧ cartanNumber B ν μ = -2 := by
  rw [cartanNumber, cartanNumber, pairing_comm B ν μ, hμ, hν, hμν]
  norm_num

/-- The Cartan number of the simple root of `𝔰𝔩₂` with itself is `2` and `q_α = q`: the form
`sl2Form` gives the root the square length `2`. -/
theorem qRoot_sl2Form_sl2Root : qRoot sl2Form (sl2Root ()) = hadicPow 1 := by
  rw [qRoot, ← pairing_self, pairing_sl2Form, sl2Root_apply]
  norm_num

/-! ### Weight representations of finite rank give finite-rank submodules -/

-- In this namespace `weightSpace` and its lemmas are those of the operators of `𝔥`, not those of
-- `QuantumGroup.weightSpace`.
export QuantumGroup.HadicWeightRep (weightSpace mem_weightSpace_iff iSupIndep_weightSpace)

section OfFiniteRank

variable [Fact (∀ i, α i ∈ Λ)]

/-- On a weight representation of finite rank, `K μ` is the exponential of `ħ H h`, for the
element `h` of `𝔥` with `l h = (l, μ)` for all `l`: it agrees with the truncation at order `n`
modulo `ħ^n`. -/
theorem exists_K_apply_sub_expTrunc (W : HadicWeightRep Λ B α) (μ : Module.Dual ℂ 𝔥) (h : 𝔥)
    (hh : ∀ l, l h = pairing B l μ) (n : ℕ) (w : W.M) :
    ∃ u : W.M, W.K μ w - expTrunc n (W.H h) w = (X : ℂ⟦X⟧) ^ n • u := by
  have hw : w ∈ ⨆ l, weightSpace W.H l := W.iSup_weightSpace ▸ Submodule.mem_top
  refine Submodule.iSup_induction (motive := fun w => ∃ u : W.M,
    W.K μ w - expTrunc n (W.H h) w = (X : ℂ⟦X⟧) ^ n • u) _ hw (fun l v hv => ?_)
    ⟨0, by rw [map_zero, map_zero, sub_zero, smul_zero]⟩ ?_
  · obtain ⟨t, ht⟩ := X_pow_dvd_hadicPow_sub (pairing B l μ) n
    refine ⟨t • v, ?_⟩
    rw [W.K_apply μ l v hv, expTrunc_apply_of_apply_eq n
      (by rw [mem_weightSpace_iff.mp hv h, hh l] : W.H h v = C (pairing B l μ) • v), ← sub_smul,
      ht, mul_smul]
  · rintro a b ⟨u, hu⟩ ⟨u', hu'⟩
    exact ⟨u + u', by rw [map_add, map_add, smul_add, ← hu, ← hu']; abel⟩

end OfFiniteRank

/-- The image of a weight representation of finite rank with weights in `Λ` under an injective
linear map that carries its operators to those of a module `M` is a finite-rank submodule of
`M` over `U_ħ(𝔤)` whose reduction modulo `ħ` integrates to the group: a weight representation
over `ℂ⟦X⟧` is an instance of the wider notion, with weights that do not depend on `ħ`. -/
theorem isFiniteSubmodule_range {Λ' : AddSubgroup (Module.Dual ℂ 𝔥)} [Fact (∀ i, α i ∈ Λ')]
    (W : HadicWeightRep Λ' B α) (hW : ∀ l, weightSpace W.H l ≠ ⊥ → l ∈ Λ)
    {M : Type*} [AddCommGroup M]
    [Module ℂ⟦X⟧ M] {H : 𝔥 → Module.End ℂ⟦X⟧ M} {E F : ι → Module.End ℂ⟦X⟧ M}
    (j : W.M →ₗ[ℂ⟦X⟧] M) (hj : Function.Injective j) (hH : ∀ x, j ∘ₗ W.H x = H x ∘ₗ j)
    (hE : ∀ i, j ∘ₗ W.E i = E i ∘ₗ j) (hF : ∀ i, j ∘ₗ W.F i = F i ∘ₗ j) :
    IsFiniteSubmodule Λ B α H E F (LinearMap.range j) := by
  have cH : ∀ x w, H x (j w) = j (W.H x w) := fun x w => (LinearMap.congr_fun (hH x) w).symm
  have cE : ∀ i w, E i (j w) = j (W.E i w) := fun i w => (LinearMap.congr_fun (hE i) w).symm
  have cF : ∀ i w, F i (j w) = j (W.F i w) := fun i w => (LinearMap.congr_fun (hF i) w).symm
  refine ⟨Module.Free.of_equiv (LinearEquiv.ofInjective j hj),
    Module.Finite.equiv (LinearEquiv.ofInjective j hj), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨fun x => ⟨W.H x w, (cH x w).symm⟩, fun i => ⟨W.E i w, (cE i w).symm⟩,
      fun i => ⟨W.F i w, (cF i w).symm⟩⟩
  · rintro _ ⟨w, rfl⟩
    refine ⟨fun x y => ?_, fun c x => ?_, fun x y => ?_⟩
    · rw [cH, cH, cH, H_add_eq, LinearMap.add_apply, map_add]
    · rw [cH, cH, H_smul_eq, LinearMap.smul_apply, map_smul]
    · rw [cH, cH, cH, cH, ← Module.End.mul_apply, H_mul_comm, Module.End.mul_apply]
  · rintro _ ⟨w, rfl⟩ x i
    constructor
    · rw [cE, cH, cH, cE, ← map_sub, ← map_smul, ← Module.End.mul_apply, ← Module.End.mul_apply,
        ← LinearMap.sub_apply, W.lie_H_E, LinearMap.smul_apply]
    · rw [cF, cH, cH, cF, ← map_sub, ← map_smul, ← map_neg, ← Module.End.mul_apply,
        ← Module.End.mul_apply, ← LinearMap.sub_apply, W.lie_H_F, LinearMap.neg_apply,
        LinearMap.smul_apply]
  · rintro _ ⟨w, rfl⟩ i i' h hh n
    change ∃ u ∈ LinearMap.range j,
      ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) •
          (E i (F i' (j w)) - F i' (E i (j w))) -
        (if i = i' then expTrunc n (H h) (j w) - expTrunc n (-H h) (j w) else 0) =
      (X : ℂ⟦X⟧) ^ n • u
    have hT : ∀ (A : Module.End ℂ⟦X⟧ W.M) (A' : Module.End ℂ⟦X⟧ M), j ∘ₗ A = A' ∘ₗ j →
        expTrunc n A' (j w) = j (expTrunc n A w) := by
      intro A A' hA
      rw [expTrunc, expTrunc, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, apply_pow_of_comp j hA]
    have hneg : j ∘ₗ (-W.H h) = (-H h) ∘ₗ j := by
      rw [LinearMap.comp_neg, LinearMap.neg_comp, hH]
    have hrel := congrArg (fun T : Module.End ℂ⟦X⟧ W.M => T w) (W.lie_E_F i i')
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply] at hrel
    rw [cF, cE, cE, cF, ← map_sub, ← map_smul, hrel, hT _ _ (hH h), hT _ _ hneg]
    by_cases hi : i = i'
    · rw [if_pos hi, if_pos hi]
      obtain ⟨u, hu⟩ := exists_K_apply_sub_expTrunc W (α i) h hh n w
      obtain ⟨u', hu'⟩ := exists_K_apply_sub_expTrunc W (-α i) (-h)
        (fun l => by rw [map_neg, hh l, pairing, pairing, map_neg, map_neg, LinearMap.neg_apply]
                     ring) n w
      have hHneg : W.H (-h) = -W.H h := map_neg W.H h
      rw [hHneg] at hu'
      refine ⟨j (u - u'), ⟨_, rfl⟩, ?_⟩
      rw [← map_sub, ← map_sub, ← map_smul, LinearMap.sub_apply, smul_sub, ← hu, ← hu']
      congr 1
      abel
    · rw [if_neg hi, if_neg hi]
      exact ⟨0, Submodule.zero_mem _, by rw [LinearMap.zero_apply, map_zero, sub_zero,
        smul_zero]⟩
  · rintro _ ⟨w, rfl⟩ i i' hi n _ hn
    change qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (E i) (E i') (j w) = 0 ∧
      qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (F i) (F i') (j w) = 0
    constructor
    · rw [← apply_qSerre_of_comp j (hE i) (hE i'), W.serre_E i i' hi n hn,
        LinearMap.zero_apply, map_zero]
    · rw [← apply_qSerre_of_comp j (hF i) (hF i'), W.serre_F i i' hi n hn,
        LinearMap.zero_apply, map_zero]
  · rintro _ ⟨w, rfl⟩
    have hw : w ∈ ⨆ l, weightSpace W.H l := W.iSup_weightSpace ▸ Submodule.mem_top
    refine Submodule.iSup_induction (motive := fun w => j w ∈
      ⨆ l : Λ, residualWeightSpace H (LinearMap.range j) l) _ hw (fun l v hv => ?_)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    by_cases hv0 : v = 0
    · rw [hv0, map_zero]
      exact Submodule.zero_mem _
    · have hl : l ∈ Λ := hW l
        ((Submodule.ne_bot_iff _).mpr ⟨v, hv, hv0⟩)
      refine Submodule.mem_iSup_of_mem ⟨l, hl⟩ ⟨⟨v, rfl⟩, fun x => ⟨0, Submodule.zero_mem _, ?_⟩⟩
      rw [cH, mem_weightSpace_iff.mp hv x, map_smul, sub_self, smul_zero]


/-! ### Weights modulo `ħ` -/

section Residual

variable {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] {H : 𝔥 → Module.End ℂ⟦X⟧ M}
  {N : Submodule ℂ⟦X⟧ M}

/-- A vector that has the weight `l` modulo `ħ` in a submodule has it in every larger one. -/
theorem residualWeightSpace_mono {N' : Submodule ℂ⟦X⟧ M} (h : N ≤ N') (l : Module.Dual ℂ 𝔥) :
    residualWeightSpace H N l ≤ residualWeightSpace H N' l := fun _ hv =>
  ⟨h hv.1, fun x => (hv.2 x).imp fun _ hw => ⟨h hw.1, hw.2⟩⟩

/-- The multiples of `ħ` have every weight modulo `ħ`. -/
theorem X_smul_mem_residualWeightSpace (hN : ∀ v ∈ N, ∀ x, H x v ∈ N) (l : Module.Dual ℂ 𝔥)
    {w : M} (hw : w ∈ N) : (X : ℂ⟦X⟧) • w ∈ residualWeightSpace H N l :=
  ⟨N.smul_mem _ hw, fun x => ⟨H x w - C (l x) • w, N.sub_mem (hN w hw x) (N.smul_mem _ hw), by
    rw [map_smul, smul_comm (C (l x)) X w, smul_sub]⟩⟩

/-- The operators `H x - c` preserve the vectors that have the weight `l` modulo `ħ`, when the
operators `H x` commute on `N`. -/
theorem H_apply_sub_mem_residualWeightSpace (hN : ∀ v ∈ N, ∀ x, H x v ∈ N)
    (hc : ∀ v ∈ N, ∀ x y, H x (H y v) = H y (H x v)) (l : Module.Dual ℂ 𝔥) (x : 𝔥) (c : ℂ)
    {v : M} (hv : v ∈ residualWeightSpace H N l) :
    H x v - C c • v ∈ residualWeightSpace H N l := by
  obtain ⟨hvN, h⟩ := hv
  refine ⟨N.sub_mem (hN v hvN x) (N.smul_mem _ hvN), fun y => ?_⟩
  obtain ⟨w, hw, e⟩ := h y
  refine ⟨H x w - C c • w, N.sub_mem (hN w hw x) (N.smul_mem _ hw), ?_⟩
  have h1 : H y (H x v - C c • v) - C (l y) • (H x v - C c • v) =
      H x (H y v - C (l y) • v) - C c • (H y v - C (l y) • v) := by
    rw [map_sub, map_smul, map_sub, map_smul, hc v hvN y x, smul_sub, smul_sub,
      smul_comm (C (l y)) (C c) v]
    abel
  rw [h1, e, map_smul, smul_comm (C c) X w, smul_sub]

/-- Weight spaces modulo `ħ` of different weights are independent modulo `ħ`: a vector of `N`
that has the weight `l` modulo `ħ` and is a sum of vectors that have weights other than `l`
modulo `ħ` is a multiple of `ħ`. -/
theorem exists_sum_eq_X_smul_of_mem_residualWeightSpace (hN : ∀ v ∈ N, ∀ x, H x v ∈ N)
    (hc : ∀ v ∈ N, ∀ x y, H x (H y v) = H y (H x v)) {l : Module.Dual ℂ 𝔥} {σ : Type*}
    (wt : σ → Module.Dual ℂ 𝔥) (S : Finset σ) (hwt : ∀ s ∈ S, wt s ≠ l) (f : σ → M)
    (hf : ∀ s ∈ S, f s ∈ residualWeightSpace H N (wt s))
    (hsum : ∑ s ∈ S, f s ∈ residualWeightSpace H N l) :
    ∃ w ∈ N, ∑ s ∈ S, f s = (X : ℂ⟦X⟧) • w := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨0, N.zero_mem, by rw [Finset.sum_empty, smul_zero]⟩
  | insert a S ha ih =>
    obtain ⟨x, hx⟩ : ∃ x, wt a x ≠ l x := by
      by_contra hall
      exact hwt a (Finset.mem_insert_self a S)
        (LinearMap.ext fun x => by_contra fun hx => hall ⟨x, hx⟩)
    obtain ⟨w₁, hw₁, e₁⟩ := (hf a (Finset.mem_insert_self a S)).2 x
    have hg : ∑ s ∈ S, (H x (f s) - C (wt a x) • f s) ∈ residualWeightSpace H N l := by
      have h2 := Submodule.sub_mem _
        (H_apply_sub_mem_residualWeightSpace hN hc l x (wt a x) hsum)
        (X_smul_mem_residualWeightSpace hN l hw₁)
      rw [← e₁, Finset.sum_insert ha, map_add, smul_add, add_sub_add_comm,
        add_sub_cancel_left, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h2
      exact h2
    obtain ⟨w₂, hw₂, e₂⟩ := ih (fun s hs => hwt s (Finset.mem_insert_of_mem hs))
      (fun s => H x (f s) - C (wt a x) • f s)
      (fun s hs => H_apply_sub_mem_residualWeightSpace hN hc (wt s) x (wt a x)
        (hf s (Finset.mem_insert_of_mem hs))) hg
    obtain ⟨w₃, hw₃, e₃⟩ := hsum.2 x
    have hne : l x - wt a x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    refine ⟨C (l x - wt a x)⁻¹ • (w₁ + w₂ - w₃),
      N.smul_mem _ (N.sub_mem (N.add_mem hw₁ hw₂) hw₃), ?_⟩
    have h3 : C (l x - wt a x) • ∑ s ∈ insert a S, f s = (X : ℂ⟦X⟧) • (w₁ + w₂ - w₃) := by
      rw [smul_sub, smul_add, ← e₁, ← e₂, ← e₃, Finset.sum_insert ha, Finset.sum_sub_distrib,
        ← map_sum, ← Finset.smul_sum, map_add, map_sub, sub_smul, smul_add, smul_add]
      abel
    rw [smul_comm, ← h3, smul_smul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul]

end Residual

/-! ### Direct sums of finite-rank submodules -/

section Prod

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ⟦X⟧ M₁] [AddCommGroup M₂] [Module ℂ⟦X⟧ M₂]

/-- The powers of a direct sum of two operators act on each summand. -/
theorem prodMap_pow_apply (A₁ : Module.End ℂ⟦X⟧ M₁) (A₂ : Module.End ℂ⟦X⟧ M₂) (m : ℕ)
    (v : M₁ × M₂) : ((A₁.prodMap A₂ : Module.End ℂ⟦X⟧ (M₁ × M₂)) ^ m) v =
      ((A₁ ^ m) v.1, (A₂ ^ m) v.2) := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ, pow_succ]; rfl

/-- The truncated exponential of a direct sum of two operators acts on each summand. -/
theorem expTrunc_prodMap_apply (n : ℕ) (A₁ : Module.End ℂ⟦X⟧ M₁) (A₂ : Module.End ℂ⟦X⟧ M₂)
    (v : M₁ × M₂) : expTrunc n (A₁.prodMap A₂ : Module.End ℂ⟦X⟧ (M₁ × M₂)) v =
      (expTrunc n A₁ v.1, expTrunc n A₂ v.2) := by
  simp only [expTrunc, LinearMap.sum_apply, LinearMap.smul_apply, prodMap_pow_apply]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    rfl
  · rw [Prod.snd_sum]
    rfl

/-- The direct sum of two finite-rank submodules over `U_ħ(𝔤)`, in the direct sum of the two
modules with the operators acting on each summand, is a finite-rank submodule. -/
theorem isFiniteSubmodule_prod {H₁ : 𝔥 → Module.End ℂ⟦X⟧ M₁} {E₁ F₁ : ι → Module.End ℂ⟦X⟧ M₁}
    {H₂ : 𝔥 → Module.End ℂ⟦X⟧ M₂} {E₂ F₂ : ι → Module.End ℂ⟦X⟧ M₂} {N₁ : Submodule ℂ⟦X⟧ M₁}
    {N₂ : Submodule ℂ⟦X⟧ M₂} (h₁ : IsFiniteSubmodule Λ B α H₁ E₁ F₁ N₁)
    (h₂ : IsFiniteSubmodule Λ B α H₂ E₂ F₂ N₂) :
    IsFiniteSubmodule Λ B α (fun x => (H₁ x).prodMap (H₂ x)) (fun i => (E₁ i).prodMap (E₂ i))
      (fun i => (F₁ i).prodMap (F₂ i)) (N₁.prod N₂) := by
  obtain ⟨hfree₁, hfin₁, hstab₁, hlin₁, hlie₁, hef₁, hserre₁, hres₁⟩ := h₁
  obtain ⟨hfree₂, hfin₂, hstab₂, hlin₂, hlie₂, hef₂, hserre₂, hres₂⟩ := h₂
  let e : (N₁.prod N₂) ≃ₗ[ℂ⟦X⟧] N₁ × N₂ :=
    { toFun := fun v => (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
      invFun := fun w => ⟨(w.1.1, w.2.1), ⟨w.1.2, w.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hinl : ∀ (A₁ : Module.End ℂ⟦X⟧ M₁) (A₂ : Module.End ℂ⟦X⟧ M₂),
      LinearMap.inl ℂ⟦X⟧ M₁ M₂ ∘ₗ A₁ = A₁.prodMap A₂ ∘ₗ LinearMap.inl ℂ⟦X⟧ M₁ M₂ :=
    fun A₁ A₂ => LinearMap.ext fun u => by simp
  have hinr : ∀ (A₁ : Module.End ℂ⟦X⟧ M₁) (A₂ : Module.End ℂ⟦X⟧ M₂),
      LinearMap.inr ℂ⟦X⟧ M₁ M₂ ∘ₗ A₂ = A₁.prodMap A₂ ∘ₗ LinearMap.inr ℂ⟦X⟧ M₁ M₂ :=
    fun A₁ A₂ => LinearMap.ext fun u => by simp
  have hsplit : ∀ v : M₁ × M₂, v = LinearMap.inl ℂ⟦X⟧ M₁ M₂ v.1 + LinearMap.inr ℂ⟦X⟧ M₁ M₂ v.2 :=
    fun v => by simp
  refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro v ⟨hv₁, hv₂⟩
    exact ⟨fun x => ⟨(hstab₁ _ hv₁).1 x, (hstab₂ _ hv₂).1 x⟩,
      fun i => ⟨(hstab₁ _ hv₁).2.1 i, (hstab₂ _ hv₂).2.1 i⟩,
      fun i => ⟨(hstab₁ _ hv₁).2.2 i, (hstab₂ _ hv₂).2.2 i⟩⟩
  · rintro v ⟨hv₁, hv₂⟩
    exact ⟨fun x y => Prod.ext ((hlin₁ _ hv₁).1 x y) ((hlin₂ _ hv₂).1 x y),
      fun c x => Prod.ext ((hlin₁ _ hv₁).2.1 c x) ((hlin₂ _ hv₂).2.1 c x),
      fun x y => Prod.ext ((hlin₁ _ hv₁).2.2 x y) ((hlin₂ _ hv₂).2.2 x y)⟩
  · rintro v ⟨hv₁, hv₂⟩ x i
    exact ⟨Prod.ext (hlie₁ _ hv₁ x i).1 (hlie₂ _ hv₂ x i).1,
      Prod.ext (hlie₁ _ hv₁ x i).2 (hlie₂ _ hv₂ x i).2⟩
  · rintro v ⟨hv₁, hv₂⟩ i j h hh n
    obtain ⟨w₁, hw₁, e₁⟩ := hef₁ _ hv₁ i j h hh n
    obtain ⟨w₂, hw₂, e₂⟩ := hef₂ _ hv₂ i j h hh n
    refine ⟨(w₁, w₂), ⟨hw₁, hw₂⟩, ?_⟩
    have hneg : -((H₁ h).prodMap (H₂ h)) = ((-H₁ h).prodMap (-H₂ h) :
        Module.End ℂ⟦X⟧ (M₁ × M₂)) := LinearMap.ext fun u => rfl
    simp only [hneg, expTrunc_prodMap_apply]
    by_cases hij : i = j
    · rw [if_pos hij] at e₁ e₂ ⊢
      exact Prod.ext e₁ e₂
    · rw [if_neg hij] at e₁ e₂ ⊢
      exact Prod.ext e₁ e₂
  · rintro v ⟨hv₁, hv₂⟩ i j hij n hB hn
    rw [hsplit v, map_add, map_add]
    constructor
    · rw [← apply_qSerre_of_comp _ (hinl (E₁ i) (E₂ i)) (hinl (E₁ j) (E₂ j)),
        ← apply_qSerre_of_comp _ (hinr (E₁ i) (E₂ i)) (hinr (E₁ j) (E₂ j)),
        (hserre₁ _ hv₁ i j hij n hB hn).1, (hserre₂ _ hv₂ i j hij n hB hn).1, map_zero, map_zero,
        add_zero]
    · rw [← apply_qSerre_of_comp _ (hinl (F₁ i) (F₂ i)) (hinl (F₁ j) (F₂ j)),
        ← apply_qSerre_of_comp _ (hinr (F₁ i) (F₂ i)) (hinr (F₁ j) (F₂ j)),
        (hserre₁ _ hv₁ i j hij n hB hn).2, (hserre₂ _ hv₂ i j hij n hB hn).2, map_zero, map_zero,
        add_zero]
  · rintro v ⟨hv₁, hv₂⟩
    rw [hsplit v]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.iSup_induction (motive := fun u => LinearMap.inl ℂ⟦X⟧ M₁ M₂ u ∈
        ⨆ l : Λ, residualWeightSpace (fun x => (H₁ x).prodMap (H₂ x)) (N₁.prod N₂) l) _
        (hres₁ _ hv₁) (fun l u hu => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      refine Submodule.mem_iSup_of_mem l ⟨⟨hu.1, N₂.zero_mem⟩, fun x => ?_⟩
      obtain ⟨w, hw, e⟩ := hu.2 x
      exact ⟨(w, 0), ⟨hw, N₂.zero_mem⟩, Prod.ext e (by simp)⟩
    · refine Submodule.iSup_induction (motive := fun u => LinearMap.inr ℂ⟦X⟧ M₁ M₂ u ∈
        ⨆ l : Λ, residualWeightSpace (fun x => (H₁ x).prodMap (H₂ x)) (N₁.prod N₂) l) _
        (hres₂ _ hv₂) (fun l u hu => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      refine Submodule.mem_iSup_of_mem l ⟨⟨N₁.zero_mem, hu.1⟩, fun x => ?_⟩
      obtain ⟨w, hw, e⟩ := hu.2 x
      exact ⟨(0, w), ⟨N₁.zero_mem, hw⟩, Prod.ext (by simp) e⟩

end Prod

end Submodule

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] [Module.Finite ℂ 𝔥] {ι : Type*}
  [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α]

/-! ### Morphisms -/

/-- The morphisms of `Rep_ħ G` from `M` to `N` are the linear maps that commute with the
operators `H x`, `E i` and `F i`. -/
theorem exists_category_hom_iff (M N : HadicLocallyFiniteRep Λ B α) (f : M.M →ₗ[ℂ⟦X⟧] N.M) :
    (∃ g : category.Hom M N, g.hom = f) ↔
      (∀ x, f ∘ₗ M.H x = N.H x ∘ₗ f) ∧ (∀ i, f ∘ₗ M.E i = N.E i ∘ₗ f) ∧
        ∀ i, f ∘ₗ M.F i = N.F i ∘ₗ f :=
  ⟨fun ⟨g, hg⟩ => hg ▸ ⟨g.comm_H, g.comm_E, g.comm_F⟩, fun h => ⟨⟨f, h.1, h.2.1, h.2.2⟩, rfl⟩⟩

/-- In `Rep_ħ G` morphisms are composed as maps. -/
theorem category_comp_hom {M N P : HadicLocallyFiniteRep Λ B α} (f : category.Hom M N)
    (g : category.Hom N P) (v : M.M) : (category.comp f g).hom v = g.hom (f.hom v) :=
  rfl

/-- In `Rep_ħ G` the identity morphism of an object is the identity map. -/
theorem category_id_hom (M : HadicLocallyFiniteRep Λ B α) (v : M.M) :
    (category.id M).hom v = v :=
  rfl

/-- A morphism of `Rep_ħ G` sends the vectors of weight `l` to vectors of weight `l`. -/
theorem category_hom_apply_mem_weightSpace {M N : HadicLocallyFiniteRep Λ B α}
    (f : category.Hom M N) {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) :
    f.hom v ∈ weightSpace N.H l :=
  apply_mem_weightSpace_of_comp f.hom f.comm_H hv

/-- A morphism of `Rep_ħ G` sends the vectors that `E i` kills to vectors that `E i` kills. -/
theorem category_hom_E_apply_eq_zero {M N : HadicLocallyFiniteRep Λ B α} (f : category.Hom M N)
    (i : ι) {v : M.M} (hv : M.E i v = 0) : N.E i (f.hom v) = 0 := by
  rw [← LinearMap.comp_apply, ← f.comm_E i, LinearMap.comp_apply, hv, map_zero]

/-- A morphism of `Rep_ħ G` sends the vectors that `F i` kills to vectors that `F i` kills. -/
theorem category_hom_F_apply_eq_zero {M N : HadicLocallyFiniteRep Λ B α} (f : category.Hom M N)
    (i : ι) {v : M.M} (hv : M.F i v = 0) : N.F i (f.hom v) = 0 := by
  rw [← LinearMap.comp_apply, ← f.comm_F i, LinearMap.comp_apply, hv, map_zero]

/-- The morphisms of `Rep_ħ G` from `M` to `N` form a submodule of the linear maps over
`ℂ⟦X⟧`: sums and multiples by power series of morphisms are morphisms, and so is zero.  The
category is linear over `ℂ⟦X⟧`. -/
theorem exists_category_hom_add_smul {M N : HadicLocallyFiniteRep Λ B α} (f g : category.Hom M N)
    (c : ℂ⟦X⟧) : ∃ k : category.Hom M N, k.hom = f.hom + c • g.hom :=
  ⟨⟨f.hom + c • g.hom,
    fun x => by rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp,
      LinearMap.comp_smul, f.comm_H, g.comm_H],
    fun i => by rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp,
      LinearMap.comp_smul, f.comm_E, g.comm_E],
    fun i => by rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp,
      LinearMap.comp_smul, f.comm_F, g.comm_F]⟩, rfl⟩

/-! ### The structure of an object -/

/-- An object of `Rep_ħ G` has no torsion over `ℂ⟦X⟧`: it is a union of free modules. -/
theorem smul_eq_zero_iff (M : HadicLocallyFiniteRep Λ B α) (c : ℂ⟦X⟧) (v : M.M) :
    c • v = 0 ↔ c = 0 ∨ v = 0 := by
  constructor
  · intro h
    obtain ⟨N, hv, hfree, -⟩ := M.exists_isFiniteSubmodule v
    have h' : c • (⟨v, hv⟩ : N) = 0 := Subtype.ext h
    rcases smul_eq_zero.mp h' with h | h
    · exact Or.inl h
    · exact Or.inr (congrArg Subtype.val h)
  · rintro (rfl | rfl)
    · exact zero_smul _ _
    · exact smul_zero _

/-- In an object of `Rep_ħ G` a vector that `ħ` kills is zero: a module with `ħ`-torsion, such
as a representation of the classical Lie algebra on a complex vector space, is not an object. -/
theorem eq_zero_of_X_smul_eq_zero (M : HadicLocallyFiniteRep Λ B α) (v : M.M)
    (h : (X : ℂ⟦X⟧) • v = 0) : v = 0 :=
  ((smul_eq_zero_iff M X v).mp h).resolve_left PowerSeries.X_ne_zero

/-! ### The relations of the quantum group -/

/-- The action of `𝔥` on an object of `Rep_ħ G` is additive. -/
theorem H_add (M : HadicLocallyFiniteRep Λ B α) (x y : 𝔥) : M.H (x + y) = M.H x + M.H y := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨N, hv, -, -, -, hlin, -⟩ := M.exists_isFiniteSubmodule v
  exact (hlin v hv).1 x y

/-- The action of `𝔥` on an object of `Rep_ħ G` is linear over `ℂ`. -/
theorem H_smul (M : HadicLocallyFiniteRep Λ B α) (c : ℂ) (x : 𝔥) :
    M.H (c • x) = C c • M.H x := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨N, hv, -, -, -, hlin, -⟩ := M.exists_isFiniteSubmodule v
  exact (hlin v hv).2.1 c x

/-- The operators of `𝔥` on an object of `Rep_ħ G` commute with each other. -/
theorem H_mul_comm (M : HadicLocallyFiniteRep Λ B α) (x y : 𝔥) :
    M.H x * M.H y = M.H y * M.H x := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨N, hv, -, -, -, hlin, -⟩ := M.exists_isFiniteSubmodule v
  exact (hlin v hv).2.2 x y

/-- On an object of `Rep_ħ G`, `[H x, E i] = α i x • E i`. -/
theorem lie_H_E (M : HadicLocallyFiniteRep Λ B α) (x : 𝔥) (i : ι) :
    M.H x * M.E i - M.E i * M.H x = C (α i x) • M.E i := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨N, hv, -, -, -, -, hlie, -⟩ := M.exists_isFiniteSubmodule v
  exact (hlie v hv x i).1

/-- On an object of `Rep_ħ G`, `[H x, F i] = -α i x • F i`. -/
theorem lie_H_F (M : HadicLocallyFiniteRep Λ B α) (x : 𝔥) (i : ι) :
    M.H x * M.F i - M.F i * M.H x = -(C (α i x) • M.F i) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨N, hv, -, -, -, -, hlie, -⟩ := M.exists_isFiniteSubmodule v
  exact (hlie v hv x i).2

/-- In an object of `Rep_ħ G` the operator `E i` sends the vectors of weight `l` to vectors of
weight `l + α i`. -/
theorem E_apply_mem_weightSpace (M : HadicLocallyFiniteRep Λ B α) (i : ι)
    {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) :
    M.E i v ∈ weightSpace M.H (l + α i) := by
  refine mem_weightSpace.mpr fun x => ?_
  have h := LinearMap.congr_fun (lie_H_E M x i) v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h
  rw [mem_weightSpace.mp hv x, map_smul] at h
  rw [LinearMap.add_apply, map_add, add_smul]
  exact sub_eq_iff_eq_add'.mp h

/-- In an object of `Rep_ħ G` the operator `F i` sends the vectors of weight `l` to vectors of
weight `l - α i`. -/
theorem F_apply_mem_weightSpace (M : HadicLocallyFiniteRep Λ B α) (i : ι)
    {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) :
    M.F i v ∈ weightSpace M.H (l - α i) := by
  refine mem_weightSpace.mpr fun x => ?_
  have h := LinearMap.congr_fun (lie_H_F M x i) v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    LinearMap.neg_apply] at h
  rw [mem_weightSpace.mp hv x, map_smul] at h
  rw [LinearMap.sub_apply, map_sub, sub_smul, sub_eq_add_neg]
  exact sub_eq_iff_eq_add'.mp h

/-- The quantum Serre relations between the `E i` hold on an object of `Rep_ħ G`. -/
theorem serre_E (M : HadicLocallyFiniteRep Λ B α) (i j : ι) (hij : i ≠ j) (n : ℕ)
    (hB : B (α i) (α i) ≠ 0) (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i)) :
    qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (M.E i) (M.E j) = 0 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨N, hv, -, -, -, -, -, -, hserre, -⟩ := M.exists_isFiniteSubmodule v
  exact (hserre v hv i j hij n hB hn).1

/-- The quantum Serre relations between the `F i` hold on an object of `Rep_ħ G`. -/
theorem serre_F (M : HadicLocallyFiniteRep Λ B α) (i j : ι) (hij : i ≠ j) (n : ℕ)
    (hB : B (α i) (α i) ≠ 0) (hn : (n : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i)) :
    qSerre ℂ⟦X⟧ (hadicPow (B (α i) (α i) / 2)) n (M.F i) (M.F j) = 0 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨N, hv, -, -, -, -, -, -, hserre, -⟩ := M.exists_isFiniteSubmodule v
  exact (hserre v hv i j hij n hB hn).2

/-- The quantum Serre relation for two orthogonal simple roots, `a_ij = 0`: `E i` and `E j`
commute.  A module with two orthogonal simple roots on which they do not commute is not an
object. -/
theorem E_mul_E_comm_of_pairing_eq_zero (M : HadicLocallyFiniteRep Λ B α) (i j : ι) (hij : i ≠ j)
    (hi : B (α i) (α i) ≠ 0) (h0 : pairing B (α i) (α j) = 0) :
    M.E i * M.E j = M.E j * M.E i := by
  have h := serre_E M i j hij 1 hi (by rw [h0]; simp)
  rw [qSerre_one_eq] at h
  exact sub_eq_zero.mp h

/-- The quantum Serre relation for two orthogonal simple roots: `F i` and `F j` commute. -/
theorem F_mul_F_comm_of_pairing_eq_zero (M : HadicLocallyFiniteRep Λ B α) (i j : ι) (hij : i ≠ j)
    (hi : B (α i) (α i) ≠ 0) (h0 : pairing B (α i) (α j) = 0) :
    M.F i * M.F j = M.F j * M.F i := by
  have h := serre_F M i j hij 1 hi (by rw [h0]; simp)
  rw [qSerre_one_eq] at h
  exact sub_eq_zero.mp h

/-- The quantum Serre relation for two simple roots with `a_ij = -1`, that is
`2 (α i, α j) = -(α i, α i)`, as for the two simple roots of `𝔰𝔩₃` and for the long root `α i`
and the short root `α j` of type `B₂`: `E_i² E_j - (q_i + q_i⁻¹) E_i E_j E_i + E_j E_i² = 0`.
The relation is quadratic in the root whose square length is in the denominator of `a_ij`. -/
theorem serre_E_of_two_mul_pairing_eq_neg (M : HadicLocallyFiniteRep Λ B α) (i j : ι)
    (hij : i ≠ j) (hi : B (α i) (α i) ≠ 0) (h2 : 2 * pairing B (α i) (α j) = -B (α i) (α i)) :
    M.E i ^ 2 * M.E j - ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) +
      (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) • (M.E i * M.E j * M.E i) +
        M.E j * M.E i ^ 2 = 0 := by
  have hn : ((2 : ℕ) : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i) := by
    rw [h2, neg_div, div_self hi]
    norm_num
  have h := serre_E M i j hij 2 hi hn
  rw [qSerre_two_hadicPow] at h
  exact h

/-- The quantum Serre relation for two simple roots with `a_ij = -1`:
`F_i² F_j - (q_i + q_i⁻¹) F_i F_j F_i + F_j F_i² = 0`. -/
theorem serre_F_of_two_mul_pairing_eq_neg (M : HadicLocallyFiniteRep Λ B α) (i j : ι)
    (hij : i ≠ j) (hi : B (α i) (α i) ≠ 0) (h2 : 2 * pairing B (α i) (α j) = -B (α i) (α i)) :
    M.F i ^ 2 * M.F j - ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) +
      (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) • (M.F i * M.F j * M.F i) +
        M.F j * M.F i ^ 2 = 0 := by
  have hn : ((2 : ℕ) : ℂ) = 1 - 2 * pairing B (α i) (α j) / B (α i) (α i) := by
    rw [h2, neg_div, div_self hi]
    norm_num
  have h := serre_F M i j hij 2 hi hn
  rw [qSerre_two_hadicPow] at h
  exact h

/-- Every simple root `μ` has its coroot in `𝔥`: the element `h` with `l h = (l, μ)` for all
linear forms `l`, whose exponential `exp (ħ H h)` is `K_μ`. -/
theorem exists_forall_apply_eq_pairing (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    (μ : Module.Dual ℂ 𝔥) : ∃ h : 𝔥, ∀ l : Module.Dual ℂ 𝔥, l h = pairing B l μ := by
  let φ : Module.Dual ℂ (Module.Dual ℂ 𝔥) :=
    (2 : ℂ)⁻¹ • (B.flip μ + B μ)
  refine ⟨(Module.evalEquiv ℂ 𝔥).symm φ, fun l => ?_⟩
  have h := congrArg (fun ψ : Module.Dual ℂ (Module.Dual ℂ 𝔥) => ψ l)
    ((Module.evalEquiv ℂ 𝔥).apply_symm_apply φ)
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply] at h
  rw [h, pairing]
  simp only [φ, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.BilinForm.flip_apply,
    smul_eq_mul]
  ring

/-- The element `h` of `𝔥` with `l h = (l, μ)` for all `l` is unique. -/
theorem existsUnique_forall_apply_eq_pairing (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    (μ : Module.Dual ℂ 𝔥) : ∃! h : 𝔥, ∀ l : Module.Dual ℂ 𝔥, l h = pairing B l μ := by
  obtain ⟨h, hh⟩ := exists_forall_apply_eq_pairing B μ
  refine ⟨h, hh, fun h' hh' => ?_⟩
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ (h' - h)).mp fun l => ?_)
  rw [map_sub, hh, hh', sub_self]

/-- In a free module over `ℂ⟦X⟧` a vector that every power of `ħ` divides is zero. -/
theorem eq_zero_of_forall_exists_X_pow_smul {N : Type*} [AddCommGroup N] [Module ℂ⟦X⟧ N]
    [Module.Free ℂ⟦X⟧ N] (u : N) (h : ∀ n : ℕ, ∃ w : N, u = (X : ℂ⟦X⟧) ^ n • w) : u = 0 := by
  let b := Module.Free.chooseBasis ℂ⟦X⟧ N
  refine b.repr.map_eq_zero_iff.mp (Finsupp.ext fun i => PowerSeries.ext fun k => ?_)
  obtain ⟨w, hw⟩ := h (k + 1)
  rw [hw, map_smul, Finsupp.smul_apply, smul_eq_mul, PowerSeries.coeff_X_pow_mul',
    if_neg (by omega), Finsupp.zero_apply, map_zero]

/-- The relation `(q_i - q_i⁻¹) [E i, F j] = δ_ij (K_i - K_i⁻¹)` of `U_ħ(𝔤)` holds on an object
of `Rep_ħ G` modulo every power of `ħ`, with `K_i = exp (ħ H h)` for the element `h` of `𝔥`
with `l h = (l, α i)` for all `l`. -/
theorem exists_lie_E_F_apply_sub_eq (M : HadicLocallyFiniteRep Λ B α) (i j : ι) (h : 𝔥)
    (hh : ∀ l, l h = pairing B l (α i)) (n : ℕ) (v : M.M) :
    ∃ w : M.M,
      ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) •
          (M.E i (M.F j v) - M.F j (M.E i v)) -
        (if i = j then expTrunc n (M.H h) v - expTrunc n (-M.H h) v else 0) =
      (X : ℂ⟦X⟧) ^ n • w := by
  obtain ⟨N, hv, -, -, -, -, -, hef, -⟩ := M.exists_isFiniteSubmodule v
  obtain ⟨w, -, hw⟩ := hef v hv i j h hh n
  exact ⟨w, hw⟩

/-- On a vector `v` of weight `l` of an object of `Rep_ħ G`,
`(q_i - q_i⁻¹) [E i, F j] v = δ_ij (q ^ (l, α i) - q ^ (-(l, α i))) v`: the relation
`[E i, F j] = δ_ij (K_i - K_i⁻¹) / (q_i - q_i⁻¹)` of `U_ħ(𝔤)`, in which `K_i = exp (ħ h_i)`
multiplies `v` by `q ^ (l, α i)`. -/
theorem lie_E_F_apply (M : HadicLocallyFiniteRep Λ B α) (i j : ι) {l : Module.Dual ℂ 𝔥}
    {v : M.M} (hv : v ∈ weightSpace M.H l) :
    ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) •
        (M.E i (M.F j v) - M.F j (M.E i v)) =
      if i = j then ((hadicPow (pairing B l (α i)) : ℂ⟦X⟧) -
        (hadicPow (-pairing B l (α i)) : ℂ⟦X⟧)) • v else 0 := by
  obtain ⟨N, hvN, hfree, -, hstab, -, -, hef, -⟩ := M.exists_isFiniteSubmodule v
  obtain ⟨h, hh⟩ := exists_forall_apply_eq_pairing B (α i)
  have hHv : M.H h v = C (pairing B l (α i)) • v := by rw [mem_weightSpace.mp hv h, hh l]
  have hHv' : (-M.H h) v = C (-pairing B l (α i)) • v := by
    rw [LinearMap.neg_apply, hHv, map_neg, neg_smul]
  have hE : ∀ i, ∀ u ∈ N, M.E i u ∈ N := fun i u hu => (hstab u hu).2.1 i
  have hF : ∀ i, ∀ u ∈ N, M.F i u ∈ N := fun i u hu => (hstab u hu).2.2 i
  set d : M.M := ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) -
      (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) • (M.E i (M.F j v) - M.F j (M.E i v)) -
    (if i = j then ((hadicPow (pairing B l (α i)) : ℂ⟦X⟧) -
      (hadicPow (-pairing B l (α i)) : ℂ⟦X⟧)) • v else 0) with hd
  have hdN : d ∈ N := by
    refine N.sub_mem (N.smul_mem _ (N.sub_mem (hE i _ (hF j _ hvN)) (hF j _ (hE i _ hvN)))) ?_
    split_ifs
    · exact N.smul_mem _ hvN
    · exact N.zero_mem
  have hdiv : ∀ n : ℕ, ∃ w ∈ N, d = (X : ℂ⟦X⟧) ^ n • w := by
    intro n
    obtain ⟨w, hwN, hw⟩ := hef v hvN i j h hh n
    change ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) •
        (M.E i (M.F j v) - M.F j (M.E i v)) -
      (if i = j then expTrunc n (M.H h) v - expTrunc n (-M.H h) v else 0) =
        (X : ℂ⟦X⟧) ^ n • w at hw
    by_cases hij : i = j
    · obtain ⟨t, ht⟩ := X_pow_dvd_hadicPow_sub (pairing B l (α i)) n
      obtain ⟨t', ht'⟩ := X_pow_dvd_hadicPow_sub (-pairing B l (α i)) n
      refine ⟨w - t • v + t' • v, N.add_mem (N.sub_mem hwN (N.smul_mem _ hvN))
        (N.smul_mem _ hvN), ?_⟩
      rw [if_pos hij, expTrunc_apply_of_apply_eq n hHv, expTrunc_apply_of_apply_eq n hHv'] at hw
      rw [hd, if_pos hij, eq_add_of_sub_eq hw, eq_add_of_sub_eq' ht, eq_add_of_sub_eq' ht']
      simp only [sub_smul, add_smul, mul_smul, smul_add, smul_sub]
      abel
    · refine ⟨w, hwN, ?_⟩
      rw [if_neg hij] at hw
      rw [hd, if_neg hij, ← hw]
  have hd0 : (⟨d, hdN⟩ : N) = 0 := eq_zero_of_forall_exists_X_pow_smul _ fun n => by
    obtain ⟨w, hwN, hw⟩ := hdiv n
    exact ⟨⟨w, hwN⟩, Subtype.ext hw⟩
  exact sub_eq_zero.mp (congrArg Subtype.val hd0)

/-- The cross relation of `U_ħ(𝔤)`: on an object of `Rep_ħ G` the operators `E i` and `F j` of
two different simple roots commute, when `(α i, α i)` is not zero. -/
theorem E_mul_F_comm_of_ne (M : HadicLocallyFiniteRep Λ B α) {i j : ι} (hij : i ≠ j)
    (hB : B (α i) (α i) ≠ 0) : M.E i * M.F j = M.F j * M.E i := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨N, hvN, hfree, -, hstab, -, -, hef, -⟩ := M.exists_isFiniteSubmodule v
  obtain ⟨h, hh⟩ := exists_forall_apply_eq_pairing B (α i)
  have hE : ∀ i, ∀ u ∈ N, M.E i u ∈ N := fun i u hu => (hstab u hu).2.1 i
  have hF : ∀ i, ∀ u ∈ N, M.F i u ∈ N := fun i u hu => (hstab u hu).2.2 i
  set d : M.M := ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) -
      (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) • (M.E i (M.F j v) - M.F j (M.E i v)) with hd
  have hdN : d ∈ N :=
    N.smul_mem _ (N.sub_mem (hE i _ (hF j _ hvN)) (hF j _ (hE i _ hvN)))
  have hd0 : (⟨d, hdN⟩ : N) = 0 := eq_zero_of_forall_exists_X_pow_smul _ fun n => by
    obtain ⟨w, hwN, hw⟩ := hef v hvN i j h hh n
    change ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) •
        (M.E i (M.F j v) - M.F j (M.E i v)) -
      (if i = j then expTrunc n (M.H h) v - expTrunc n (-M.H h) v else 0) =
        (X : ℂ⟦X⟧) ^ n • w at hw
    rw [if_neg hij, sub_zero] at hw
    exact ⟨⟨w, hwN⟩, Subtype.ext hw⟩
  have hq : (hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧) ≠
      0 := fun h0 => hB (by
    have h1 := hadicPow_coe_injective (sub_eq_zero.mp h0)
    linear_combination h1)
  exact sub_eq_zero.mp (((smul_eq_zero_iff M _ _).mp (congrArg Subtype.val hd0)).resolve_left hq)

/-! ### Local finiteness -/

/-- In an object of `Rep_ħ G` the vectors `v, H x v, (H x)² v, …` are never linearly
independent: `v` lies in a submodule of finite rank that `H x` preserves.  A module on which
`H x` acts freely on some vector, such as the polynomials in a variable that `H x` multiplies
by, is not an object. -/
theorem not_linearIndependent_H_pow_apply (M : HadicLocallyFiniteRep Λ B α) (x : 𝔥) (v : M.M) :
    ¬ LinearIndependent ℂ⟦X⟧ fun n : ℕ => (M.H x ^ n) v := by
  obtain ⟨N, hv, -, hfin, hstab, -⟩ := M.exists_isFiniteSubmodule v
  intro h
  have hmem : ∀ n : ℕ, (M.H x ^ n) v ∈ N := by
    intro n
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact (hstab _ ih).1 x
  have h' : LinearIndependent ℂ⟦X⟧ fun n : ℕ => (⟨(M.H x ^ n) v, hmem n⟩ : N) :=
    LinearIndependent.of_comp N.subtype h
  have := h'.finite
  exact not_finite ℕ

/-- In an object of `Rep_ħ G` the vectors `v, E i v, (E i)² v, …` are never linearly
independent. -/
theorem not_linearIndependent_E_pow_apply (M : HadicLocallyFiniteRep Λ B α) (i : ι) (v : M.M) :
    ¬ LinearIndependent ℂ⟦X⟧ fun n : ℕ => (M.E i ^ n) v := by
  obtain ⟨N, hv, -, hfin, hstab, -⟩ := M.exists_isFiniteSubmodule v
  intro h
  have hmem : ∀ n : ℕ, (M.E i ^ n) v ∈ N := by
    intro n
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact (hstab _ ih).2.1 i
  have h' : LinearIndependent ℂ⟦X⟧ fun n : ℕ => (⟨(M.E i ^ n) v, hmem n⟩ : N) :=
    LinearIndependent.of_comp N.subtype h
  have := h'.finite
  exact not_finite ℕ

/-- In an object of `Rep_ħ G` the vectors `v, F i v, (F i)² v, …` are never linearly
independent: a Verma module, which `F i` generates freely from its highest weight vector, is
not an object. -/
theorem not_linearIndependent_F_pow_apply (M : HadicLocallyFiniteRep Λ B α) (i : ι) (v : M.M) :
    ¬ LinearIndependent ℂ⟦X⟧ fun n : ℕ => (M.F i ^ n) v := by
  obtain ⟨N, hv, -, hfin, hstab, -⟩ := M.exists_isFiniteSubmodule v
  intro h
  have hmem : ∀ n : ℕ, (M.F i ^ n) v ∈ N := by
    intro n
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact (hstab _ ih).2.2 i
  have h' : LinearIndependent ℂ⟦X⟧ fun n : ℕ => (⟨(M.F i ^ n) v, hmem n⟩ : N) :=
    LinearIndependent.of_comp N.subtype h
  have := h'.finite
  exact not_finite ℕ

/-- The finite-rank submodules of an object of `Rep_ħ G` form a directed family: two vectors
lie in one of them, the sum of two finite-rank submodules, which is free because the object has
no torsion.  The object is the directed union of its finite-rank submodules. -/
theorem exists_isFiniteSubmodule_of_pair (M : HadicLocallyFiniteRep Λ B α) (v w : M.M) :
    ∃ N : Submodule ℂ⟦X⟧ M.M, v ∈ N ∧ w ∈ N ∧ IsFiniteSubmodule Λ B α M.H M.E M.F N := by
  obtain ⟨N₁, hv, -, hfin₁, hstab₁, -, -, hef₁, -, hres₁⟩ := M.exists_isFiniteSubmodule v
  obtain ⟨N₂, hw, -, hfin₂, hstab₂, -, -, hef₂, -, hres₂⟩ := M.exists_isFiniteSubmodule w
  have hfin : Module.Finite ℂ⟦X⟧ ↥(N₁ ⊔ N₂) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hfin₁).sup (Module.Finite.iff_fg.mp hfin₂))
  have htf : Module.IsTorsionFree ℂ⟦X⟧ ↥(N₁ ⊔ N₂) :=
    Module.IsTorsionFree.of_smul_eq_zero fun r m h =>
      ((smul_eq_zero_iff M r (m : M.M)).mp (congrArg Subtype.val h)).imp_right
        fun h0 => Subtype.ext h0
  refine ⟨N₁ ⊔ N₂, Submodule.mem_sup_left hv, Submodule.mem_sup_right hw,
    Module.free_of_finite_type_torsion_free', hfin, fun u hu => ?_,
    fun u _ => ⟨fun x y => LinearMap.congr_fun (H_add M x y) u,
      fun c x => LinearMap.congr_fun (H_smul M c x) u,
      fun x y => LinearMap.congr_fun (H_mul_comm M x y) u⟩,
    fun u _ x i => ⟨LinearMap.congr_fun (lie_H_E M x i) u, LinearMap.congr_fun (lie_H_F M x i) u⟩,
    fun u hu i j h hh n => ?_,
    fun u _ i j hij n hB hn => ⟨LinearMap.congr_fun (serre_E M i j hij n hB hn) u,
      LinearMap.congr_fun (serre_F M i j hij n hB hn) u⟩, fun u hu => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    refine ⟨fun x => ?_, fun i => ?_, fun i => ?_⟩
    · rw [map_add]
      exact Submodule.add_mem_sup ((hstab₁ a ha).1 x) ((hstab₂ b hb).1 x)
    · rw [map_add]
      exact Submodule.add_mem_sup ((hstab₁ a ha).2.1 i) ((hstab₂ b hb).2.1 i)
    · rw [map_add]
      exact Submodule.add_mem_sup ((hstab₁ a ha).2.2 i) ((hstab₂ b hb).2.2 i)
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨w₁, hw₁, e₁⟩ := hef₁ a ha i j h hh n
    obtain ⟨w₂, hw₂, e₂⟩ := hef₂ b hb i j h hh n
    refine ⟨w₁ + w₂, Submodule.add_mem_sup hw₁ hw₂, ?_⟩
    rw [smul_add, ← e₁, ← e₂]
    by_cases hij : i = j
    · simp only [if_pos hij, map_add, smul_add, smul_sub]
      abel
    · simp only [if_neg hij, map_add, smul_add, smul_sub]
      abel
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    exact Submodule.add_mem _
      (iSup_mono (fun l : Λ => residualWeightSpace_mono le_sup_left (l : Module.Dual ℂ 𝔥))
        (hres₁ a ha))
      (iSup_mono (fun l : Λ => residualWeightSpace_mono le_sup_right (l : Module.Dual ℂ 𝔥))
        (hres₂ b hb))

/-! ### The weights of an object -/

/-- The weights of an object of `Rep_ħ G` lie in `Λ`, the character lattice of the torus: a
non-zero vector `v` with `H x v = l x • v` for all `x` gives a non-zero vector of weight `l` in
the reduction modulo `ħ` of a submodule of finite rank. -/
theorem mem_of_weightSpace_ne_bot (M : HadicLocallyFiniteRep Λ B α) (l : Module.Dual ℂ 𝔥)
    (h : weightSpace M.H l ≠ ⊥) : l ∈ Λ := by
  classical
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp h
  obtain ⟨N, hvN, hfree, -, hstab, hlin, -, -, -, hres⟩ := M.exists_isFiniteSubmodule v
  by_contra hl
  have hN : ∀ u ∈ N, ∀ x, M.H x u ∈ N := fun u hu => (hstab u hu).1
  have hc : ∀ u ∈ N, ∀ x y, M.H x (M.H y u) = M.H y (M.H x u) := fun u hu => (hlin u hu).2.2
  have hdiv : ∀ n : ℕ, ∃ w ∈ N, w ∈ weightSpace M.H l ∧ v = (X : ℂ⟦X⟧) ^ n • w := by
    intro n
    induction n with
    | zero => exact ⟨v, hvN, hv, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      obtain ⟨w, hwN, hw, e⟩ := ih
      obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ w).mp (hres w hwN)
      have hwl : w ∈ residualWeightSpace M.H N l :=
        ⟨hwN, fun x => ⟨0, N.zero_mem, by rw [mem_weightSpace.mp hw x, sub_self, smul_zero]⟩⟩
      have hsum' : ∑ s ∈ f.support, f s = w := hsum
      obtain ⟨w', hw'N, e'⟩ := exists_sum_eq_X_smul_of_mem_residualWeightSpace (l := l) hN hc
        (fun s : Λ => (s : Module.Dual ℂ 𝔥)) f.support
        (fun s _ hs => hl (by rw [← hs]; exact s.2)) f (fun s _ => hf s)
        (by rw [hsum']; exact hwl)
      rw [hsum'] at e'
      refine ⟨w', hw'N, mem_weightSpace.mpr fun x => ?_, by rw [e, e', smul_smul, pow_succ]⟩
      have h1 := mem_weightSpace.mp hw x
      rw [e', map_smul, smul_comm (C (l x)) X w', ← sub_eq_zero, ← smul_sub] at h1
      exact sub_eq_zero.mp (eq_zero_of_X_smul_eq_zero M _ h1)
  have hv0' : (⟨v, hvN⟩ : N) = 0 := eq_zero_of_forall_exists_X_pow_smul _ fun n => by
    obtain ⟨w, hwN, -, e⟩ := hdiv n
    exact ⟨⟨w, hwN⟩, Subtype.ext e⟩
  exact hv0 (congrArg Subtype.val hv0')

/-- The weights of an object of `Rep_ħ SL₂` are integers. -/
theorem exists_intCast_eq_of_weightSpace_ne_bot
    (M : HadicLocallyFiniteRep sl2Lattice sl2Form sl2Root) (l : Module.Dual ℂ ℂ)
    (h : weightSpace M.H l ≠ ⊥) : ∃ k : ℤ, l 1 = k :=
  mem_of_weightSpace_ne_bot M l h

/-- The group `Λ` restricts the weights: an object of `Rep_ħ PGL₂`, where `Λ` is the root
lattice of `𝔰𝔩₂`, has no vector of the weight `x ↦ x` of the fundamental representation. -/
theorem weightSpace_eq_bot_of_evenLattice
    (M : HadicLocallyFiniteRep sl2EvenLattice sl2Form sl2Root) (l : Module.Dual ℂ ℂ)
    (hl : l 1 = 1) : weightSpace M.H l = ⊥ := by
  by_contra h
  obtain ⟨k, hk⟩ := mem_of_weightSpace_ne_bot M l h
  rw [hl] at hk
  have h2 : ((2 * k : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    exact hk.symm
  have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- The reduction modulo `ħ` of an object of `Rep_ħ G` is semisimple over `𝔥`: an operator
`H x` of square zero vanishes modulo `ħ`. -/
theorem exists_H_apply_eq_X_smul_of_H_mul_H_eq_zero (M : HadicLocallyFiniteRep Λ B α) (x : 𝔥)
    (hx : M.H x * M.H x = 0) (v : M.M) : ∃ w : M.M, M.H x v = (X : ℂ⟦X⟧) • w := by
  obtain ⟨N, hvN, -, -, -, -, -, -, -, hres⟩ := M.exists_isFiniteSubmodule v
  refine Submodule.iSup_induction (motive := fun u => ∃ w : M.M, M.H x u = (X : ℂ⟦X⟧) • w) _
    (hres v hvN) (fun l u hu => ?_) ⟨0, by rw [map_zero, smul_zero]⟩ ?_
  · obtain ⟨w, -, e⟩ := hu.2 x
    by_cases hl : (l : Module.Dual ℂ 𝔥) x = 0
    · exact ⟨w, by rw [← e, hl, map_zero, zero_smul, sub_zero]⟩
    · have h1 := congrArg (M.H x) e
      rw [map_sub, ← Module.End.mul_apply, hx, LinearMap.zero_apply, zero_sub, map_smul,
        map_smul] at h1
      refine ⟨-(C ((l : Module.Dual ℂ 𝔥) x)⁻¹ • M.H x w), ?_⟩
      rw [smul_neg, smul_comm, ← h1, smul_neg, smul_smul, ← map_mul, inv_mul_cancel₀ hl, map_one,
        one_smul, neg_neg]
  · rintro a b ⟨w, hw⟩ ⟨w', hw'⟩
    exact ⟨w + w', by rw [map_add, hw, hw', smul_add]⟩

/-- A Jordan block that does not depend on `ħ` is not an object of `Rep_ħ G`: no element of
`𝔥` acts on an object of rank two by the nilpotent matrix with the rows `0, 1` and `0, 0`.
The reduction modulo `ħ` of such a module would not be semisimple over `𝔥`, so that it would
not integrate to the group. -/
theorem not_forall_H_apply_eq_toLin' (M : HadicLocallyFiniteRep Λ B α)
    (e : M.M ≃ₗ[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) (x : 𝔥) :
    ¬ ∀ v, e (M.H x v) = Matrix.toLin' !![(0 : ℂ⟦X⟧), 1; 0, 0] (e v) := by
  intro h
  change ∀ v, e (M.H x v) = fundE (e v) at h
  have hsq : M.H x * M.H x = 0 := LinearMap.ext fun v => e.injective (by
    rw [Module.End.mul_apply, h, h, fundE_apply, fundE_apply, LinearMap.zero_apply, map_zero]
    ext k
    fin_cases k <;> rfl)
  obtain ⟨w, hw⟩ := exists_H_apply_eq_X_smul_of_H_mul_H_eq_zero M x hsq (e.symm ![0, 1])
  have h1 := congrArg (fun u => PowerSeries.constantCoeff (e u 0)) hw
  simp only [h, e.apply_symm_apply, fundE_apply, map_smul, Pi.smul_apply, smul_eq_mul, map_mul,
    PowerSeries.constantCoeff_X, zero_mul] at h1
  simp at h1

/-! ### Weight representations of finite rank -/

/-- A weight representation of finite rank of `U_ħ(𝔤)` with weights in `Λ` is an object of
`Rep_ħ G`. -/
def ofWeightRep [Fact (∀ i, α i ∈ Λ)] (W : HadicWeightRep Λ B α) : HadicLocallyFiniteRep Λ B α where
  M := W.M
  H := W.H
  E := W.E
  F := W.F
  exists_isFiniteSubmodule := fun v => ⟨LinearMap.range (LinearMap.id : W.M →ₗ[ℂ⟦X⟧] W.M),
    ⟨v, rfl⟩, isFiniteSubmodule_range W W.mem_of_weightSpace_ne_bot LinearMap.id Function.injective_id (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)⟩

/-- The weight representations of finite rank form a full subcategory of `Rep_ħ G`: the
morphisms of `Rep_ħ G` between two of them are their morphisms as weight representations. -/
theorem exists_category_hom_ofWeightRep_iff [Fact (∀ i, α i ∈ Λ)] (W W' : HadicWeightRep Λ B α)
    (f : W.M →ₗ[ℂ⟦X⟧] W'.M) :
    (∃ g : category.Hom (ofWeightRep W) (ofWeightRep W'), g.hom = f) ↔
      ∃ g : W ⟶ W', HadicWeightRep.Hom.hom g = f :=
  ⟨fun ⟨g, hg⟩ => ⟨⟨g.hom, g.comm_H, g.comm_E, g.comm_F⟩, hg⟩,
    fun ⟨g, hg⟩ => ⟨⟨HadicWeightRep.Hom.hom g, g.comm_H, g.comm_E, g.comm_F⟩, hg⟩⟩

/-- The inclusion of the weight representations of finite rank into `Rep_ħ G`. -/
def ofWeightRepFunctor [Fact (∀ i, α i ∈ Λ)] : HadicWeightRep Λ B α ⥤ HadicLocallyFiniteRep Λ B α where
  obj := ofWeightRep
  map f := ⟨HadicWeightRep.Hom.hom f, f.comm_H, f.comm_E, f.comm_F⟩

/-- The inclusion of the weight representations of finite rank into `Rep_ħ G` is full and
faithful. -/
def ofWeightRepFunctorFullyFaithful [Fact (∀ i, α i ∈ Λ)] :
    (ofWeightRepFunctor : HadicWeightRep Λ B α ⥤ HadicLocallyFiniteRep Λ B α).FullyFaithful where
  preimage f := ⟨f.hom, f.comm_H, f.comm_E, f.comm_F⟩

/-- The fundamental representation of `U_ħ(𝔰𝔩₂)` is an object of `Rep_ħ SL₂`, with the two
weights `x ↦ x` and `x ↦ -x`. -/
theorem weightSpace_ofWeightRep_sl2Fund_ne_bot_iff (l : Module.Dual ℂ ℂ) :
    weightSpace (ofWeightRep sl2Fund).H l ≠ ⊥ ↔ l 1 = 1 ∨ l 1 = -1 :=
  weightSpace_sl2Fund_ne_bot_iff l

/-- Schur's lemma in `Rep_ħ SL₂`: a morphism from the fundamental representation of
`U_ħ(𝔰𝔩₂)` to itself multiplies every vector by one scalar. -/
theorem category_hom_sl2Fund_apply
    (f : category.Hom (ofWeightRep sl2Fund) (ofWeightRep sl2Fund)) (v : Fin 2 → ℂ⟦X⟧) :
    f.hom v = f.hom ![1, 0] 0 • v :=
  eq_smul_of_comm_fundH_fundE f.hom (fun w => LinearMap.congr_fun (f.comm_H 1) w)
    (fun w => LinearMap.congr_fun (f.comm_E ()) w) v

/-! ### Tensor products of weight representations -/

/-- The tensor product of two weight representations of finite rank is an object of `Rep_ħ G`,
on which the generators act through the coproduct of `U_ħ(𝔤)`: on `v ⊗ w`, with `w` of weight
`l`, an element `x` of `𝔥` acts by `x v ⊗ w + v ⊗ x w`, and `E i` by
`E_i ⊗ K_i + 1 ⊗ E_i`, that is by `q ^ (l, α i) • (E i v ⊗ w) + v ⊗ E i w`. -/
theorem ofWeightRep_tensorObj_apply_tmul [Fact (∀ i, α i ∈ Λ)] (W W' : HadicWeightRep Λ B α) (x : 𝔥) (i : ι) (v : W.M)
    {l : Module.Dual ℂ 𝔥} {w : W'.M} (hw : w ∈ weightSpace W'.H l) :
    (ofWeightRep (tensorObj W W')).H x (v ⊗ₜ[ℂ⟦X⟧] w) =
        W.H x v ⊗ₜ[ℂ⟦X⟧] w + v ⊗ₜ[ℂ⟦X⟧] W'.H x w ∧
      (ofWeightRep (tensorObj W W')).E i (v ⊗ₜ[ℂ⟦X⟧] w) =
        (hadicPow (pairing B l (α i)) : ℂ⟦X⟧) • (W.E i v ⊗ₜ[ℂ⟦X⟧] w) +
          v ⊗ₜ[ℂ⟦X⟧] W'.E i w := by
  refine ⟨rfl, ?_⟩
  change W.E i v ⊗ₜ[ℂ⟦X⟧] W'.K (α i) w + v ⊗ₜ[ℂ⟦X⟧] W'.E i w = _
  rw [W'.K_apply (α i) l w hw, TensorProduct.tmul_smul]

/-- In the tensor square of the fundamental representation of `U_ħ(𝔰𝔩₂)`, an object of
`Rep_ħ SL₂` of rank four, `E (e_1 ⊗ e_1) = q⁻¹ • (e_0 ⊗ e_1) + e_1 ⊗ e_0`: the action on a
tensor product is not the one of the Lie algebra. -/
theorem ofWeightRep_tensorObj_sl2Fund_E_apply :
    (ofWeightRep (tensorObj sl2Fund sl2Fund)).E ()
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) =
      (hadicPow (-1) : ℂ⟦X⟧) • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) +
        (![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) := by
  have hw : (![0, 1] : Fin 2 → ℂ⟦X⟧) ∈ weightSpace sl2Fund.H (-LinearMap.id) :=
    mem_weightSpace_fundH.mpr ⟨Or.inl rfl, Or.inr (by simp)⟩
  have h := (ofWeightRep_tensorObj_apply_tmul sl2Fund sl2Fund 0 () (![0, 1] : Fin 2 → ℂ⟦X⟧)
    hw).2
  have hp : pairing sl2Form (-LinearMap.id) (sl2Root ()) = -1 := by
    rw [pairing_sl2Form, sl2Root_apply]
    simp
  have hE : sl2Fund.E () (![0, 1] : Fin 2 → ℂ⟦X⟧) = (![1, 0] : Fin 2 → ℂ⟦X⟧) := by
    rw [sl2Fund_E_apply]
    rfl
  rw [hp, hE] at h
  exact h

/-! ### Rank two: the vector representation of `U_ħ(𝔤𝔩₃)` -/

/-- The vector representation of `U_ħ(𝔤𝔩₃)` is an object of `Rep_ħ GL₃`, with the three weights
`x ↦ x 0`, `x ↦ x 1` and `x ↦ x 2`. -/
theorem weightSpace_ofWeightRep_gl3Vector_ne_bot_iff (l : Module.Dual ℂ (Fin 3 → ℂ)) :
    weightSpace (ofWeightRep gl3Vector).H l ≠ ⊥ ↔ ∃ a : Fin 3, l = LinearMap.proj a := by
  constructor
  · intro hl
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hl
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hv0
    exact ⟨a, eq_proj_of_mem_weightSpace_gl3H hv ha⟩
  · rintro ⟨a, rfl⟩
    refine (Submodule.ne_bot_iff _).mpr ⟨Pi.single a 1, single_mem_weightSpace_gl3H a 1, ?_⟩
    intro h
    have h1 : (Pi.single a 1 : Fin 3 → ℂ⟦X⟧) a = (0 : Fin 3 → ℂ⟦X⟧) a := congrFun h a
    rw [Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1

/-- On the vector representation of `U_ħ(𝔤𝔩₃)` the operators of the two simple roots do not
commute: `E_0 E_1` sends the third basis vector to the first, and `E_1 E_0` is zero. -/
theorem ofWeightRep_gl3Vector_E_mul_E_apply (v : Fin 3 → ℂ⟦X⟧) :
    ((ofWeightRep gl3Vector).E 0 * (ofWeightRep gl3Vector).E 1) v = ![v 2, 0, 0] ∧
      (ofWeightRep gl3Vector).E 1 * (ofWeightRep gl3Vector).E 0 = 0 := by
  constructor
  · change gl3E 0 (gl3E 1 v) = _
    rw [gl3E_apply, gl3E_apply]
    funext a
    fin_cases a <;> simp
  · refine LinearMap.ext fun (w : Fin 3 → ℂ⟦X⟧) => ?_
    change gl3E 1 (gl3E 0 w) = (0 : Fin 3 → ℂ⟦X⟧)
    rw [gl3E_apply, gl3E_apply]
    funext a
    fin_cases a <;> simp

/-- On the vector representation of `U_ħ(𝔤𝔩₃)` the commutator `[E_0, F_0]` is
`diag (1, -1, 0)`, the coroot of the first simple root, and `E_0` commutes with `F_1`. -/
theorem ofWeightRep_gl3Vector_lie_E_F_apply (v : Fin 3 → ℂ⟦X⟧) :
    (ofWeightRep gl3Vector).E 0 ((ofWeightRep gl3Vector).F 0 v) -
        (ofWeightRep gl3Vector).F 0 ((ofWeightRep gl3Vector).E 0 v) = ![v 0, -v 1, 0] ∧
      (ofWeightRep gl3Vector).E 0 ((ofWeightRep gl3Vector).F 1 v) =
        (ofWeightRep gl3Vector).F 1 ((ofWeightRep gl3Vector).E 0 v) := by
  constructor
  · change gl3E 0 (gl3F 0 v) - gl3F 0 (gl3E 0 v) = _
    rw [gl3E_apply, gl3F_apply, gl3E_apply, gl3F_apply]
    funext a
    fin_cases a <;> simp
  · change gl3E 0 (gl3F 1 v) = gl3F 1 (gl3E 0 v)
    rw [gl3E_apply, gl3F_apply, gl3E_apply, gl3F_apply]
    funext a
    fin_cases a <;> simp

/-- In rank two the operators of two simple roots need not commute: `Rep_ħ GL₃` has an object
on which `E_0 E_1` is not `E_1 E_0`.  The Serre relation of exponent `1 - a_ij = 2` holds on it,
and the one of exponent `-a_ij = 1`, which says that `E_0` and `E_1` commute, does not. -/
theorem exists_E_mul_E_ne :
    ∃ M : HadicLocallyFiniteRep gl3Lattice gl3Form gl3Root, M.E 0 * M.E 1 ≠ M.E 1 * M.E 0 := by
  refine ⟨ofWeightRep gl3Vector, fun h => ?_⟩
  have h1 := (ofWeightRep_gl3Vector_E_mul_E_apply (Pi.single 2 1)).1
  rw [h, (ofWeightRep_gl3Vector_E_mul_E_apply 0).2] at h1
  have h2 : (0 : Fin 3 → ℂ⟦X⟧) 0 = ![(Pi.single 2 1 : Fin 3 → ℂ⟦X⟧) 2, 0, 0] 0 := congrFun h1 0
  simp at h2

/-- The Serre relations of `GL₃` on every object of `Rep_ħ GL₃`: for the two simple roots,
`E_i² E_j - (q + q⁻¹) E_i E_j E_i + E_j E_i² = 0` with `q = exp ħ`. -/
theorem serre_E_gl3 (M : HadicLocallyFiniteRep gl3Lattice gl3Form gl3Root) {i j : Fin 2}
    (hij : i ≠ j) :
    M.E i ^ 2 * M.E j - ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
      (M.E i * M.E j * M.E i) + M.E j * M.E i ^ 2 = 0 := by
  have h := serre_E_of_two_mul_pairing_eq_neg M i j hij
    (by rw [gl3Form_root_self]; exact two_ne_zero)
    (by rw [pairing_gl3Form_root_root_of_ne hij, gl3Form_root_self, mul_neg, mul_one])
  rwa [gl3Form_root_self, div_self two_ne_zero] at h

/-- A module with `ħ`-torsion is not an object of `Rep_ħ G`: no object has the underlying
module `ℂ⟦X⟧ ⧸ (X) = ℂ`. -/
theorem not_nonempty_linearEquiv_quotient_X (M : HadicLocallyFiniteRep Λ B α) :
    ¬ Nonempty (M.M ≃ₗ[ℂ⟦X⟧] ℂ⟦X⟧ ⧸ Ideal.span {(X : ℂ⟦X⟧)}) := by
  rintro ⟨e⟩
  have h1 : e.symm (Ideal.Quotient.mk _ 1) = 0 := by
    refine eq_zero_of_X_smul_eq_zero M _ ?_
    rw [← map_smul, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self X),
      map_zero]
  have h2 : (Ideal.Quotient.mk (Ideal.span {(X : ℂ⟦X⟧)}) 1) = 0 := by
    rw [← e.apply_symm_apply (Ideal.Quotient.mk _ 1), h1, map_zero]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
  exact PowerSeries.X_prime.not_isUnit (isUnit_of_dvd_one h2)

/-! ### Objects on which the `E i` and `F i` vanish -/

/-- A torsion-free module `V` over `ℂ⟦X⟧`, of any rank, on which `𝔥` acts diagonally with
weights that lie in `Λ` and are orthogonal to the simple roots, is an object of `Rep_ħ G` when
the `E i` and `F i` act by zero: a vector is a finite sum of weight vectors, which span a free
submodule of finite rank.  For a torus, a datum without simple roots, the condition on the
weights is that they lie in `Λ`. -/
def ofDiagonal (V : Type) [AddCommGroup V] [Module ℂ⟦X⟧ V] [Module.IsTorsionFree ℂ⟦X⟧ V]
    (H : 𝔥 → Module.End ℂ⟦X⟧ V)
    (hH : ⨆ l : {l : Module.Dual ℂ 𝔥 // l ∈ Λ ∧ ∀ i, pairing B l (α i) = 0},
      weightSpace H l = ⊤) : HadicLocallyFiniteRep Λ B α where
  M := V
  H := H
  E := fun _ => 0
  F := fun _ => 0
  exists_isFiniteSubmodule := fun v => by
    classical
    have hv : v ∈ ⨆ l : {l : Module.Dual ℂ 𝔥 // l ∈ Λ ∧ ∀ i, pairing B l (α i) = 0},
        weightSpace H l := hH ▸ Submodule.mem_top
    obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).mp hv
    let w : Fin f.support.card → Module.Dual ℂ 𝔥 := fun k => ((f.support.equivFin.symm k).1).1
    have hw : Function.Injective w := fun a b hab =>
      f.support.equivFin.symm.injective (Subtype.ext (Subtype.ext hab))
    let u : Fin f.support.card → V := fun k => f (f.support.equivFin.symm k).1
    have hu : ∀ k, u k ∈ weightSpace H (w k) := fun k => hf _
    have hu0 : ∀ k, u k ≠ 0 := fun k => Finsupp.mem_support_iff.mp (f.support.equivFin.symm k).2
    have hli : LinearIndependent ℂ⟦X⟧ u :=
      ((iSupIndep_weightSpace H).comp hw).linearIndependent _ hu hu0
    have hjH : ∀ (x : 𝔥) (c : Fin f.support.card → ℂ⟦X⟧),
        Fintype.linearCombination ℂ⟦X⟧ u (diagEnd (fun k => C (w k x)) c) =
          H x (Fintype.linearCombination ℂ⟦X⟧ u c) := fun x c => by
      simp only [Fintype.linearCombination_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [diagEnd_apply, mem_weightSpace.mp (hu k) x, smul_smul, mul_comm]
    have hj1 : Fintype.linearCombination ℂ⟦X⟧ u (fun _ => 1) = v := by
      rw [Fintype.linearCombination_apply]
      simp only [one_smul]
      rw [← hsum, Finsupp.sum, ← Finset.sum_coe_sort f.support]
      exact Fintype.sum_equiv f.support.equivFin.symm _ _ fun k => rfl
    exact ⟨LinearMap.range (Fintype.linearCombination ℂ⟦X⟧ u), ⟨fun _ => 1, hj1⟩,
      isFiniteSubmodule_range
        (diagRep (Λ := (⊤ : AddSubgroup (Module.Dual ℂ 𝔥))) w (fun _ => AddSubgroup.mem_top _)
          (fun k => ((f.support.equivFin.symm k).1).2.2))
        (fun l hl => by
          obtain ⟨g, hg, hg0⟩ := (Submodule.ne_bot_iff _).mp hl
          obtain ⟨k, hk⟩ : ∃ k, g k ≠ 0 := Function.ne_iff.mp hg0
          rw [← exists_eq_of_mem_weightSpace_diagEnd w hg hk]
          exact ((f.support.equivFin.symm k).1).2.1)
        (Fintype.linearCombination ℂ⟦X⟧ u)
        (linearIndependent_iff_injective_fintypeLinearCombination.mp hli)
        (fun x => LinearMap.ext fun c => hjH x c)
        (fun _ => LinearMap.ext fun _ => map_zero (Fintype.linearCombination ℂ⟦X⟧ u))
        (fun _ => LinearMap.ext fun _ => map_zero (Fintype.linearCombination ℂ⟦X⟧ u))⟩

/-- A module over `ℂ⟦X⟧` on which the generators of `U_ħ(𝔤)` act by zero is an object of
`Rep_ħ G` exactly when it is torsion-free, whatever its rank: the free modules of infinite rank
qualify, and `ℂ⟦X⟧ ⧸ (X)` does not. -/
theorem exists_linearEquiv_zero_iff (V : Type) [AddCommGroup V] [Module ℂ⟦X⟧ V] :
    (∃ M : HadicLocallyFiniteRep Λ B α, Nonempty (M.M ≃ₗ[ℂ⟦X⟧] V) ∧ (∀ x, M.H x = 0) ∧
        (∀ i, M.E i = 0) ∧ ∀ i, M.F i = 0) ↔ Module.IsTorsionFree ℂ⟦X⟧ V := by
  constructor
  · rintro ⟨M, ⟨e⟩, -⟩
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    have h' : r • e.symm m = 0 := by rw [← map_smul, h, map_zero]
    exact ((smul_eq_zero_iff M r _).mp h').imp_right fun h0 => by
      rw [← e.apply_symm_apply m, h0, map_zero]
  · intro hV
    refine ⟨ofDiagonal V (fun _ => 0) (eq_top_iff.mpr (le_iSup_of_le
      ⟨0, Λ.zero_mem, fun i => pairing_zero_left B (α i)⟩
      fun v _ => mem_weightSpace.mpr fun x => ?_)),
      ⟨LinearEquiv.refl _ _⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, zero_smul]

/-- The operator on the Laurent polynomials `ℤ →₀ ℂ⟦X⟧` that multiplies the monomial of
exponent `n` by `n x`: the action of the element `x` of the Lie algebra of the torus `𝔾_m` on
its ring of functions. -/
def gmH (x : ℂ) : Module.End ℂ⟦X⟧ (ℤ →₀ ℂ⟦X⟧) :=
  Finsupp.lsum ℂ⟦X⟧ fun n : ℤ => C ((n : ℂ) * x) • Finsupp.lsingle n

theorem gmH_single (x : ℂ) (n : ℤ) (c : ℂ⟦X⟧) :
    gmH x (Finsupp.single n c) = C ((n : ℂ) * x) • Finsupp.single n c := by
  rw [gmH, Finsupp.lsum_single]
  rfl

theorem single_mem_weightSpace_gmH (n : ℤ) (c : ℂ⟦X⟧) :
    Finsupp.single n c ∈ weightSpace gmH ((n : ℂ) • (LinearMap.id : Module.Dual ℂ ℂ)) :=
  mem_weightSpace.mpr fun x => by
    rw [gmH_single]
    rfl

/-- A torus has no roots, so every group of weights contains them. -/
instance fact_empty_root_mem (Λ : AddSubgroup (Module.Dual ℂ ℂ)) :
    Fact (∀ i, (fun i : Empty => i.elim : Empty → Module.Dual ℂ ℂ) i ∈ Λ) :=
  ⟨fun i => i.elim⟩

/-- The regular representation of the torus `𝔾_m`, whose character lattice is `sl2Lattice`:
the Laurent polynomials over `ℂ⟦X⟧`, on which the element `x` of the Lie algebra multiplies the
monomial of exponent `n` by `n x`.  It is an object of `Rep_ħ 𝔾_m` of infinite rank, in which
every character of the torus occurs. -/
def gmRegular (B : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ))
    [IsCartanForm B fun i : Empty => i.elim] :
    HadicLocallyFiniteRep sl2Lattice B fun i : Empty => i.elim :=
  ofDiagonal (ℤ →₀ ℂ⟦X⟧) gmH (eq_top_iff.mpr fun v hv => by
    clear hv
    induction v using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | single n c =>
      exact Submodule.mem_iSup_of_mem
        ⟨(n : ℂ) • (LinearMap.id : Module.Dual ℂ ℂ), ⟨n, by simp⟩, fun i => i.elim⟩
        (single_mem_weightSpace_gmH n c))

/-- Every character `x ↦ n x` of the torus `𝔾_m` is a weight of its regular representation, an
object of `Rep_ħ 𝔾_m`: an object can have infinitely many weights. -/
theorem weightSpace_gmRegular_ne_bot (B : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ))
    [IsCartanForm B fun i : Empty => i.elim] (n : ℤ) :
    weightSpace (gmRegular B).H ((n : ℂ) • (LinearMap.id : Module.Dual ℂ ℂ)) ≠ ⊥ :=
  (Submodule.ne_bot_iff _).mpr ⟨Finsupp.single n 1, single_mem_weightSpace_gmH n 1,
    fun h : Finsupp.single n (1 : ℂ⟦X⟧) = 0 => by simpa using DFunLike.congr_fun h n⟩

/-- The regular representation of the torus `𝔾_m` is not finitely generated over `ℂ⟦X⟧`: the
objects of `Rep_ħ G` are not all of finite rank. -/
theorem not_finite_gmRegular (B : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ))
    [IsCartanForm B fun i : Empty => i.elim] :
    ¬ Module.Finite ℂ⟦X⟧ (gmRegular B).M := by
  intro h
  have h1 : Module.Finite ℂ⟦X⟧ (ℤ →₀ ℂ⟦X⟧) := h
  have h2 : Finite ℤ :=
    (Module.finite_finsupp_self_iff.mp h1).resolve_left (not_subsingleton ℂ⟦X⟧)
  exact not_finite ℤ

/-! ### Modules of finite rank over a torus whose weights depend on `ħ` -/

/-- For a torus, a datum without simple roots, a free module of finite rank over `ℂ⟦X⟧` with
commuting operators `H x` that are linear in `x` is an object of `Rep_ħ T` as soon as it is
spanned by vectors that have a weight in `Λ` modulo `ħ`: the operators need not be diagonal,
and their eigenvalues may depend on `ħ`. -/
def ofResidual [IsEmpty ι] (V : Type) [AddCommGroup V] [Module ℂ⟦X⟧ V] [Module.Free ℂ⟦X⟧ V]
    [Module.Finite ℂ⟦X⟧ V] (H : 𝔥 → Module.End ℂ⟦X⟧ V) (hadd : ∀ x y, H (x + y) = H x + H y)
    (hsmul : ∀ (c : ℂ) x, H (c • x) = C c • H x) (hcomm : ∀ x y, H x * H y = H y * H x)
    (hres : ⨆ l : Λ, residualWeightSpace H ⊤ l = ⊤) : HadicLocallyFiniteRep Λ B α where
  M := V
  H := H
  E := fun i => isEmptyElim i
  F := fun i => isEmptyElim i
  exists_isFiniteSubmodule := fun v => ⟨⊤, Submodule.mem_top,
    Module.Free.of_equiv (Submodule.topEquiv (R := ℂ⟦X⟧) (M := V)).symm,
    Module.Finite.equiv (Submodule.topEquiv (R := ℂ⟦X⟧) (M := V)).symm,
    fun _ _ => ⟨fun _ => Submodule.mem_top, fun i => isEmptyElim i, fun i => isEmptyElim i⟩,
    fun u _ => ⟨fun x y => by rw [hadd, LinearMap.add_apply],
      fun c x => by rw [hsmul, LinearMap.smul_apply],
      fun x y => LinearMap.congr_fun (hcomm x y) u⟩,
    fun _ _ _ i => isEmptyElim i, fun _ _ i => isEmptyElim i, fun _ _ i => isEmptyElim i,
    fun u _ => by rw [hres]; exact Submodule.mem_top⟩

/-- The operators `x ↦ x ħ A` on a module `V` over `ℂ⟦X⟧`, for an operator `A`: they are
linear in `x`, commute with each other and vanish modulo `ħ`. -/
def hbarH {V : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] (A : Module.End ℂ⟦X⟧ V) (x : ℂ) :
    Module.End ℂ⟦X⟧ V :=
  (C x * X) • A

/-- For the torus `𝔾_m`, whose character lattice is `sl2Lattice`, a free module `V` of finite
rank over `ℂ⟦X⟧` on which the element `x` of the Lie algebra acts by `x ħ A`, for any operator
`A`: an object of `Rep_ħ 𝔾_m`, whose reduction modulo `ħ` is the trivial representation of the
torus on `V / ħ V`. -/
def gmHbar (B : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ))
    [IsCartanForm B fun i : Empty => i.elim] (V : Type) [AddCommGroup V]
    [Module ℂ⟦X⟧ V] [Module.Free ℂ⟦X⟧ V] [Module.Finite ℂ⟦X⟧ V] (A : Module.End ℂ⟦X⟧ V) :
    HadicLocallyFiniteRep sl2Lattice B fun i : Empty => i.elim :=
  ofResidual V (hbarH A) (fun x y => by rw [hbarH, hbarH, hbarH, map_add, add_mul, add_smul])
    (fun c x => by rw [hbarH, hbarH, smul_eq_mul, map_mul, mul_assoc, mul_smul])
    (fun x y => by rw [hbarH, hbarH, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm])
    (eq_top_iff.mpr fun v _ => Submodule.mem_iSup_of_mem (0 : sl2Lattice)
      ⟨Submodule.mem_top, fun x => ⟨C x • A v, Submodule.mem_top, by
        rw [hbarH, LinearMap.smul_apply, AddSubgroup.coe_zero, LinearMap.zero_apply, map_zero,
          zero_smul, sub_zero, mul_comm, mul_smul]⟩⟩)

theorem gmHbar_H_apply (B : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ))
    [IsCartanForm B fun i : Empty => i.elim] (V : Type) [AddCommGroup V]
    [Module ℂ⟦X⟧ V] [Module.Free ℂ⟦X⟧ V] [Module.Finite ℂ⟦X⟧ V] (A : Module.End ℂ⟦X⟧ V) (x : ℂ)
    (v : V) : (gmHbar B V A).H x v = (C x * X) • A v :=
  rfl

/-- A character of the torus `𝔾_m` that depends on `ħ`: on the module `ℂ⟦X⟧` of rank one the
element `x` of the Lie algebra multiplies by `x ħ`.  It is an object of `Rep_ħ 𝔾_m`, a
deformation of the trivial character. -/
def gmHbarCharacter (B : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ))
    [IsCartanForm B fun i : Empty => i.elim] :
    HadicLocallyFiniteRep sl2Lattice B fun i : Empty => i.elim :=
  gmHbar B ℂ⟦X⟧ 1

theorem gmHbarCharacter_H_apply (B : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ))
    [IsCartanForm B fun i : Empty => i.elim] (x : ℂ)
    (v : ℂ⟦X⟧) : (gmHbarCharacter B).H x v = C x * X * v :=
  rfl

/-- The eigenvalue `x ħ` of the character `gmHbarCharacter` is not a complex number: this
object of `Rep_ħ 𝔾_m` has no weight vector but zero, so that it is not spanned by weight
vectors and is not a weight representation. -/
theorem weightSpace_gmHbarCharacter (B : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ))
    [IsCartanForm B fun i : Empty => i.elim]
    (l : Module.Dual ℂ ℂ) : weightSpace (gmHbarCharacter B).H l = ⊥ := by
  change weightSpace (hbarH (1 : Module.End ℂ⟦X⟧ ℂ⟦X⟧)) l = ⊥
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  have h : C (1 : ℂ) * X * v = C (l 1) * v := mem_weightSpace.mp hv 1
  rw [map_one, one_mul, ← sub_eq_zero, ← sub_mul] at h
  refine (mul_eq_zero.mp h).resolve_left fun h0 => ?_
  have h1 := congrArg (PowerSeries.coeff 1) h0
  simp at h1

/-- A deformation of the trivial representation of the torus `𝔾_m` of rank two that is not
semisimple: the element `x` of the Lie algebra acts on `Fin 2 → ℂ⟦X⟧` by `x ħ` times the
nilpotent matrix with the rows `0, 1` and `0, 0`.  It is an object of `Rep_ħ 𝔾_m`. -/
def gmJordan (B : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ))
    [IsCartanForm B fun i : Empty => i.elim] :
    HadicLocallyFiniteRep sl2Lattice B fun i : Empty => i.elim :=
  gmHbar B (Fin 2 → ℂ⟦X⟧) fundE

theorem gmJordan_H_apply (B : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ))
    [IsCartanForm B fun i : Empty => i.elim] (x : ℂ)
    (v : Fin 2 → ℂ⟦X⟧) : (gmJordan B).H x v = ![C x * X * v 1, 0] := by
  change (C x * X) • fundE v = _
  rw [fundE_apply]
  ext k
  fin_cases k <;> simp

/-- The object `gmJordan` of `Rep_ħ 𝔾_m` is not spanned by weight vectors: the Lie algebra of
the torus does not act diagonally on it, although it does modulo `ħ`. -/
theorem iSup_weightSpace_gmJordan_ne_top (B : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ))
    [IsCartanForm B fun i : Empty => i.elim] :
    ⨆ l, weightSpace (gmJordan B).H l ≠ ⊤ := by
  change ⨆ l, weightSpace (hbarH (fundE : Module.End ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧))) l ≠ ⊤
  intro h
  have hmem : (![0, 1] : Fin 2 → ℂ⟦X⟧) ∈ ⨆ l, weightSpace (hbarH fundE) l :=
    h ▸ Submodule.mem_top
  have key : ∀ v : Fin 2 → ℂ⟦X⟧, v ∈ ⨆ l, weightSpace (hbarH fundE) l → v 1 = 0 := by
    intro v hv
    refine Submodule.iSup_induction (motive := fun v : Fin 2 → ℂ⟦X⟧ => v 1 = 0) _ hv
      (fun l u hu => ?_) rfl (fun a b ha hb => ?_)
    · have h1 : (![C 1 * X * u 1, 0] : Fin 2 → ℂ⟦X⟧) = C (l 1) • u :=
        (gmJordan_H_apply B 1 u).symm.trans (mem_weightSpace.mp hu 1)
      rw [map_one, one_mul] at h1
      have h2 := congrFun h1 0
      have h3 := congrFun h1 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h2 h3
      rcases mul_eq_zero.mp h3.symm with h4 | h4
      · rw [h4, zero_mul] at h2
        exact (mul_eq_zero.mp h2).resolve_left PowerSeries.X_ne_zero
      · exact h4
    · change a 1 + b 1 = 0
      rw [ha, hb, add_zero]
  exact one_ne_zero (key _ hmem)

/-! ### The objects that are weight representations -/

/-- On an object of `Rep_ħ G` that is spanned by its weight vectors there is, for every family
of scalars `c l`, an operator that multiplies the vectors of weight `l` by `c l`.  For
`c l = q ^ (l, μ)` it is the action of `K_μ = exp (ħ h_μ)`. -/
theorem exists_end_apply_eq_smul (M : HadicLocallyFiniteRep Λ B α)
    (hM : ⨆ l, weightSpace M.H l = ⊤) (c : Module.Dual ℂ 𝔥 → ℂ⟦X⟧) :
    ∃ K : Module.End ℂ⟦X⟧ M.M, ∀ l, ∀ v ∈ weightSpace M.H l, K v = c l • v := by
  classical
  have hint : DirectSum.IsInternal (weightSpace M.H) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace M.H) hM
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace M.H)) hint
  refine ⟨e.toLinearMap ∘ₗ DFinsupp.mapRange.linearMap
    (fun l => c l • (LinearMap.id : weightSpace M.H l →ₗ[ℂ⟦X⟧] weightSpace M.H l)) ∘ₗ
      e.symm.toLinearMap, fun l v hv => ?_⟩
  have h1 : e.symm v = DirectSum.of (fun l => weightSpace M.H l) l ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of (weightSpace M.H) l ⟨v, hv⟩).symm
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h1]
  have h2 : DFinsupp.mapRange.linearMap
      (fun l => c l • (LinearMap.id : weightSpace M.H l →ₗ[ℂ⟦X⟧] weightSpace M.H l))
      (DirectSum.of (fun l => weightSpace M.H l) l ⟨v, hv⟩) =
        DirectSum.of (fun l => weightSpace M.H l) l (c l • ⟨v, hv⟩) := by
    rw [DFinsupp.mapRange.linearMap_apply]
    exact DFinsupp.mapRange_single
  rw [h2]
  exact DirectSum.coeLinearMap_of (weightSpace M.H) l _

/-- The objects of `Rep_ħ G` that are finitely generated over `ℂ⟦X⟧` and spanned by their
weight vectors are the weight representations of finite rank: with the full subcategory of
these objects, `Rep_ħ G` gives back the weight representations of finite rank of `U_ħ(𝔤)` with
weights in `Λ`. -/
theorem finite_and_iSup_weightSpace_iff_exists_ofWeightRep_iso [Fact (∀ i, α i ∈ Λ)]
    (M : HadicLocallyFiniteRep Λ B α) :
    Module.Finite ℂ⟦X⟧ M.M ∧ ⨆ l, weightSpace M.H l = ⊤ ↔
      ∃ W : HadicWeightRep Λ B α, Nonempty (ofWeightRep W ≅ M) := by
  constructor
  · rintro ⟨hfin, hM⟩
    have htf : Module.IsTorsionFree ℂ⟦X⟧ M.M :=
      Module.IsTorsionFree.of_smul_eq_zero fun r m h => (smul_eq_zero_iff M r m).mp h
    have hfree : Module.Free ℂ⟦X⟧ M.M := Module.free_of_finite_type_torsion_free'
    choose K hK using fun μ : Module.Dual ℂ 𝔥 =>
      exists_end_apply_eq_smul M hM fun l => (hadicPow (pairing B l μ) : ℂ⟦X⟧)
    refine ⟨
      { M := M.M
        free := hfree
        finite := hfin
        H :=
          { toFun := M.H
            map_add' := H_add M
            map_smul' := H_smul M }
        E := M.E
        F := M.F
        K := K
        iSup_weightSpace := hM
        mem_of_weightSpace_ne_bot := mem_of_weightSpace_ne_bot M
        K_apply := fun μ l v hv => hK μ l v hv
        lie_H_E := lie_H_E M
        lie_H_F := lie_H_F M
        lie_E_F := fun i j => ?_
        serre_E := fun i j hij n hn =>
          serre_E M i j hij n (IsCartanForm.root_self_ne_zero i) hn
        serre_F := fun i j hij n hn =>
          serre_F M i j hij n (IsCartanForm.root_self_ne_zero i) hn },
      ⟨⟨⟨LinearMap.id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
        ⟨LinearMap.id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl, rfl⟩⟩⟩
    refine ext_of_iSup_weightSpace hM fun l v hv => ?_
    have h := lie_E_F_apply M i j hv
    rw [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      h]
    split_ifs with hij
    · rw [LinearMap.sub_apply, hK (α i) l v hv, hK (-α i) l v hv, pairing_neg_right, sub_smul]
    · rw [LinearMap.zero_apply]
  · rintro ⟨W, ⟨e⟩⟩
    have hW : Module.Finite ℂ⟦X⟧ (ofWeightRep W).M := W.finite
    have hsurj : ∀ v : M.M, HadicLocallyFiniteRep.Hom.hom e.hom
        (HadicLocallyFiniteRep.Hom.hom e.inv v) = v := fun v =>
      congrArg (fun f : M ⟶ M => HadicLocallyFiniteRep.Hom.hom f v) e.inv_hom_id
    refine ⟨Module.Finite.of_surjective (HadicLocallyFiniteRep.Hom.hom e.hom) fun v =>
      ⟨HadicLocallyFiniteRep.Hom.hom e.inv v, hsurj v⟩, eq_top_iff.mpr fun v _ => ?_⟩
    have hW' : ⨆ l, weightSpace (ofWeightRep W).H l = ⊤ := W.iSup_weightSpace
    have hw : HadicLocallyFiniteRep.Hom.hom e.inv v ∈ ⨆ l, weightSpace (ofWeightRep W).H l := by
      rw [hW']
      exact Submodule.mem_top
    rw [← hsurj v]
    refine Submodule.iSup_induction (motive := fun w => HadicLocallyFiniteRep.Hom.hom e.hom w ∈
      ⨆ l, weightSpace M.H l) _ hw
      (fun l u hu => Submodule.mem_iSup_of_mem l (category_hom_apply_mem_weightSpace e.hom hu))
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)

/-! ### Twists by characters that depend on `ħ` -/

/-- The twist of an object of `Rep_ħ G` by a character of `𝔥` that depends on `ħ`: for a linear
form `c` on `𝔥` that vanishes on the elements `h` with `l h = (l, α i)` for all `l`, whose
exponentials are the `K_i`, the element `x` of `𝔥` acts by `H x + c x ħ`.  For a reductive
group `c` is a linear form on the Lie algebra of the centre of `G`, and for a torus any linear
form.  The reduction modulo `ħ` does not change, and the twist is again an object. -/
def twist (M : HadicLocallyFiniteRep Λ B α) (c : Module.Dual ℂ 𝔥)
    (hc : ∀ i h, (∀ l, l h = pairing B l (α i)) → c h = 0) : HadicLocallyFiniteRep Λ B α where
  M := M.M
  H := fun x => M.H x + (C (c x) * X) • 1
  E := M.E
  F := M.F
  exists_isFiniteSubmodule := fun v => by
    obtain ⟨N, hv, hfree, hfin, hstab, hlin, hlie, hef, hserre, hres⟩ :=
      M.exists_isFiniteSubmodule v
    refine ⟨N, hv, hfree, hfin, fun u hu => ⟨fun x => ?_, (hstab u hu).2.1, (hstab u hu).2.2⟩,
      fun u hu => ⟨fun x y => ?_, fun a x => ?_, fun x y => ?_⟩, fun u hu x i => ⟨?_, ?_⟩,
      fun u hu i j h hh n => ?_, hserre, fun u hu => ?_⟩
    · exact N.add_mem ((hstab u hu).1 x) (N.smul_mem _ hu)
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
      rw [(hlin u hu).1 x y, map_add, map_add, add_mul, add_smul]
      abel
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
      rw [(hlin u hu).2.1 a x, map_smul, smul_eq_mul, map_mul, smul_add, mul_assoc, mul_smul]
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add,
        map_smul]
      rw [(hlin u hu).2.2 x y, smul_add, smul_add, smul_comm (C (c x) * X) (C (c y) * X) u]
      abel
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add,
        map_smul]
      rw [add_sub_add_right_eq_sub]
      exact (hlie u hu x i).1
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_add,
        map_smul]
      rw [add_sub_add_right_eq_sub]
      exact (hlie u hu x i).2
    · have h0 : M.H h + (C (c h) * X) • (1 : Module.End ℂ⟦X⟧ M.M) = M.H h := by
        rw [hc i h hh, map_zero, zero_mul, zero_smul, add_zero]
      simp only [h0]
      exact hef u hu i j h hh n
    · have hle : ∀ l : Λ, residualWeightSpace M.H N l ≤
          residualWeightSpace (fun x => M.H x + (C (c x) * X) • 1) N l := by
        rintro l w ⟨hw, h⟩
        refine ⟨hw, fun x => ?_⟩
        obtain ⟨w', hw', e⟩ := h x
        refine ⟨w' + C (c x) • w, N.add_mem hw' (N.smul_mem _ hw), ?_⟩
        simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
        rw [add_sub_right_comm, e, smul_add, mul_comm, mul_smul]
      exact iSup_mono hle (hres u hu)

/-- On a vector of weight `l` the twisted action of `x` has the eigenvalue `l x + c x ħ`, a
power series that is not constant when `c x ≠ 0`. -/
theorem twist_H_apply_of_mem_weightSpace (M : HadicLocallyFiniteRep Λ B α)
    (c : Module.Dual ℂ 𝔥) (hc : ∀ i h, (∀ l, l h = pairing B l (α i)) → c h = 0)
    {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) (x : 𝔥) :
    (twist M c hc).H x v = (C (l x) + C (c x) * X) • v := by
  change M.H x v + (C (c x) * X) • v = (C (l x) + C (c x) * X) • v
  rw [mem_weightSpace.mp hv x, add_smul]

/-- The regular representation of the torus `𝔾_m` twisted by the character `x ↦ x ħ`: an
object of `Rep_ħ 𝔾_m` of infinite rank, on which `x` multiplies the monomial of exponent `n`
by `n x + x ħ`. -/
def gmRegularTwist (B : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ))
    [IsCartanForm B fun i : Empty => i.elim] :
    HadicLocallyFiniteRep sl2Lattice B fun i : Empty => i.elim :=
  twist (gmRegular B) LinearMap.id fun i => i.elim

theorem gmRegularTwist_H_single (B : LinearMap.BilinForm ℂ (Module.Dual ℂ ℂ))
    [IsCartanForm B fun i : Empty => i.elim] (x : ℂ) (n : ℤ)
    (c : ℂ⟦X⟧) : (gmRegularTwist B).H x (Finsupp.single n c) =
      (C ((n : ℂ) * x) + C x * X) • Finsupp.single n c := by
  change gmH x (Finsupp.single n c) + (C x * X) • Finsupp.single n c =
    (C ((n : ℂ) * x) + C x * X) • Finsupp.single n c
  rw [gmH_single, add_smul]

/-! ### Direct sums -/

/-- The direct sum of two objects of `Rep_ħ G`: the direct sum of the two modules, on which the
operators act on each summand. -/
def prod (M₁ M₂ : HadicLocallyFiniteRep Λ B α) : HadicLocallyFiniteRep Λ B α where
  M := M₁.M × M₂.M
  H := fun x => (M₁.H x).prodMap (M₂.H x)
  E := fun i => (M₁.E i).prodMap (M₂.E i)
  F := fun i => (M₁.F i).prodMap (M₂.F i)
  exists_isFiniteSubmodule := fun v => by
    obtain ⟨N₁, hv₁, h₁⟩ := M₁.exists_isFiniteSubmodule v.1
    obtain ⟨N₂, hv₂, h₂⟩ := M₂.exists_isFiniteSubmodule v.2
    exact ⟨N₁.prod N₂, ⟨hv₁, hv₂⟩, isFiniteSubmodule_prod h₁ h₂⟩

/-- The direct sum of two objects of `Rep_ħ G` is their product in the category: the two
projections are morphisms, and two morphisms from an object `P` to `M₁` and `M₂` are the
components of exactly one morphism from `P` to the direct sum. -/
theorem existsUnique_category_hom_prod (M₁ M₂ P : HadicLocallyFiniteRep Λ B α)
    (f : category.Hom P M₁) (g : category.Hom P M₂) :
    ∃! k : category.Hom P (prod M₁ M₂), (∀ v, (k.hom v).1 = f.hom v) ∧
      ∀ v, (k.hom v).2 = g.hom v := by
  refine ⟨⟨f.hom.prod g.hom, fun x => ?_, fun i => ?_, fun i => ?_⟩,
    ⟨fun v => rfl, fun v => rfl⟩, fun k hk => Hom.ext (LinearMap.ext fun v =>
      Prod.ext (hk.1 v) (hk.2 v))⟩
  · exact LinearMap.ext fun v => Prod.ext (LinearMap.congr_fun (f.comm_H x) v)
      (LinearMap.congr_fun (g.comm_H x) v)
  · exact LinearMap.ext fun v => Prod.ext (LinearMap.congr_fun (f.comm_E i) v)
      (LinearMap.congr_fun (g.comm_E i) v)
  · exact LinearMap.ext fun v => Prod.ext (LinearMap.congr_fun (f.comm_F i) v)
      (LinearMap.congr_fun (g.comm_F i) v)

/-- The inclusions of two objects of `Rep_ħ G` into their direct sum and the projections of
the direct sum are morphisms. -/
theorem exists_category_hom_prod_inl_inr_fst_snd (M₁ M₂ : HadicLocallyFiniteRep Λ B α) :
    (∃ k : category.Hom M₁ (prod M₁ M₂), ∀ v, k.hom v = (v, 0)) ∧
      (∃ k : category.Hom M₂ (prod M₁ M₂), ∀ v, k.hom v = (0, v)) ∧
        (∃ k : category.Hom (prod M₁ M₂) M₁, ∀ v, k.hom v = v.1) ∧
          ∃ k : category.Hom (prod M₁ M₂) M₂, ∀ v, k.hom v = v.2 :=
  ⟨⟨⟨LinearMap.inl ℂ⟦X⟧ M₁.M M₂.M,
      fun x => LinearMap.ext fun _ => Prod.ext rfl (map_zero (M₂.H x)).symm,
      fun i => LinearMap.ext fun _ => Prod.ext rfl (map_zero (M₂.E i)).symm,
      fun i => LinearMap.ext fun _ => Prod.ext rfl (map_zero (M₂.F i)).symm⟩, fun _ => rfl⟩,
    ⟨⟨LinearMap.inr ℂ⟦X⟧ M₁.M M₂.M,
      fun x => LinearMap.ext fun _ => Prod.ext (map_zero (M₁.H x)).symm rfl,
      fun i => LinearMap.ext fun _ => Prod.ext (map_zero (M₁.E i)).symm rfl,
      fun i => LinearMap.ext fun _ => Prod.ext (map_zero (M₁.F i)).symm rfl⟩, fun _ => rfl⟩,
    ⟨⟨LinearMap.fst ℂ⟦X⟧ M₁.M M₂.M, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩,
    ⟨⟨LinearMap.snd ℂ⟦X⟧ M₁.M M₂.M, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩⟩

end

end HadicLocallyFiniteRep

end QuantumGroup
