import Canon.Lemmas.Soergel.TwistedBimodule
import Canon.RepresentationTheory.Soergel.PolynomialRing
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

open Module CategoryTheory SymmetricAlgebra

namespace PolynomialRing.Sanity

section Grading

variable {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M]

/-- Degree `2n` of the grading is `M^n`. -/
theorem doubledIntGrading_two_mul (n : ℕ) :
    doubledIntGrading k M (2 * n) = LinearMap.range (ι k M) ^ n :=
  le_antisymm (iSup₂_le fun m hm => by
      obtain rfl : m = n := by omega
      exact le_rfl)
    (le_iSup₂_of_le (f := fun (l : ℕ) (_ : 2 * (l : ℤ) = 2 * n) => LinearMap.range (ι k M) ^ l)
      n rfl le_rfl)

/-- `𝔥^*` sits in degree two, `ι γ ∈ R₂`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem ι_mem_doubledIntGrading_two (x : M) : ι k M x ∈ doubledIntGrading k M 2 :=
  Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem (by omega) <| by
    rw [pow_one]; exact LinearMap.mem_range_self _ x

/-- Sanity (grading): there are no negative degrees, `R₋₂ = 0`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem doubledIntGrading_neg_two : doubledIntGrading k M (-2) = ⊥ := by
  rw [doubledIntGrading]
  exact iSup₂_eq_bot.2 fun n hn => absurd hn (by omega)

/-- Sanity (grading): the degree-four component of `1 + γ²` is `γ²` (the decomposition of the
`GradedAlgebra` instance separates degrees `0` and `4`).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem decompose_one_add_sq_four (x : M) :
    (DirectSum.decompose (doubledIntGrading k M) (1 + ι k M x * ι k M x) 4 :
      SymmetricAlgebra k M) = ι k M x * ι k M x := by
  have h2 : ι k M x ∈ doubledIntGrading k M 2 :=
    Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem (by omega) <| by
      rw [pow_one]; exact LinearMap.mem_range_self _ x
  have h1 : (1 : SymmetricAlgebra k M) ∈ doubledIntGrading k M 0 := SetLike.GradedOne.one_mem
  have h4 : ι k M x * ι k M x ∈ doubledIntGrading k M (2 + 2) := SetLike.GradedMul.mul_mem h2 h2
  rw [show (2 : ℤ) + 2 = 4 by norm_num] at h4
  rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
    DirectSum.decompose_of_mem_ne _ h1 (show (0 : ℤ) ≠ 4 by decide),
    DirectSum.decompose_of_mem_same _ h4, zero_add]

end Grading

section Action

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- Action: the contragredient formula `s(γ) = γ - ⟨α_s^∨, γ⟩ α_s` on `𝔥^* ⊆ R`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem polynomialAction_simple_ι (s : B) (γ : Dual k h) :
    P.polynomialAction cs (cs.simple s) (ι k (Dual k h) γ) =
      ι k (Dual k h) γ - γ (P.coroot s) • ι k (Dual k h) (P.root s) := by
  rw [CoxeterMatrix.Realization.polynomialAction_apply, lift_ι_apply, LinearMap.comp_apply,
    ← map_smul (ι k (Dual k h)), ← map_sub (ι k (Dual k h))]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp only [Representation.dual_apply, CoxeterSystem.inv_simple,
    CoxeterMatrix.Realization.representation_simple, Dual.transpose_apply, LinearMap.coe_comp,
    Function.comp_apply, preReflection_apply, map_sub, map_smul, smul_eq_mul, LinearMap.sub_apply,
    LinearMap.smul_apply, sub_right_inj]
  ring

/-- Sanity (action): `s(α_s) = -α_s` in `R`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem polynomialAction_simple_root (s : B) :
    P.polynomialAction cs (cs.simple s) (ι k (Dual k h) (P.root s)) =
      -ι k (Dual k h) (P.root s) := by
  rw [CoxeterMatrix.Realization.polynomialAction_apply, lift_ι_apply, LinearMap.comp_apply,
    ← map_neg (ι k (Dual k h))]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp only [Representation.dual_apply, CoxeterSystem.inv_simple,
    CoxeterMatrix.Realization.representation_simple, Dual.transpose_apply, LinearMap.coe_comp,
    Function.comp_apply, preReflection_apply, map_sub, map_smul, P.root_coroot, smul_eq_mul,
    LinearMap.neg_apply]
  ring

/-- Sanity (action): `W` acts by graded automorphisms, `w(Rᵢ) ⊆ Rᵢ`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem polynomialAction_mem_doubledIntGrading (w : W) {i : ℤ} {r : SymmetricAlgebra k (Dual k h)}
    (hr : r ∈ doubledIntGrading k (Dual k h) i) :
    P.polynomialAction cs w r ∈ doubledIntGrading k (Dual k h) i := by
  by_cases hi : ∃ n : ℕ, 2 * (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    rw [doubledIntGrading_two_mul] at hr ⊢
    induction hr using Submodule.pow_induction_on_left' with
    | algebraMap c =>
      rw [AlgEquiv.commutes, pow_zero]
      exact Submodule.algebraMap_mem c
    | add x y l _ _ ihx ihy =>
      rw [map_add]
      exact add_mem ihx ihy
    | mem_mul m hm l x _ ih =>
      obtain ⟨γ, rfl⟩ := hm
      show _ ∈ _ ^ (l + 1)
      rw [map_mul, pow_succ']
      refine Submodule.mul_mem_mul ?_ ih
      rw [CoxeterMatrix.Realization.polynomialAction_apply, lift_ι_apply]
      exact LinearMap.mem_range_self _ _
  · obtain rfl : r = 0 := (Submodule.mem_bot k).1
      ((iSup₂_le fun n hn => (hi ⟨n, hn⟩).elim : doubledIntGrading k (Dual k h) i ≤ ⊥) hr)
    rw [map_zero]
    exact zero_mem _

end Action

section Modules

/-- In R-Mod, a graded module with a nonzero underlying module cannot have every graded
piece equal to the whole module (the pieces are independent).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem grading_ne_const_top {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (N : GradedLeftModule 𝒜) [Nontrivial N.mod] :
    N.grading ≠ fun _ => ⊤ := by
  intro hN
  obtain ⟨x, hx⟩ := exists_ne (0 : N.mod)
  have hd : Disjoint (N.grading 0) (N.grading 1) :=
    N.isInternal.addSubgroup_iSupIndep.pairwiseDisjoint (show (0 : ℤ) ≠ 1 by decide)
  have h0 : N.grading 0 = ⊤ := congrFun hN 0
  have h1 : N.grading 1 = ⊤ := congrFun hN 1
  rw [h0, h1, disjoint_self] at hd
  have hxb : x ∈ (⊥ : AddSubgroup N.mod) := by
    rw [← hd]
    exact AddSubgroup.mem_top x
  exact hx (AddSubgroup.mem_bot.1 hxb)

/-- The test ring `S(ℚ) ≅ ℚ[t]`. -/
abbrev Rt : Type := SymmetricAlgebra ℚ ℚ

/-- Its grading, with `t` in degree two. -/
abbrev 𝒜t : ℤ → Submodule ℚ Rt := doubledIntGrading ℚ ℚ

/-- The generator `t = ι 1`. -/
noncomputable abbrev t : Rt := ι ℚ ℚ 1

/-- The regular graded module `ℚ[t]`. -/
noncomputable abbrev regular : GradedLeftModule.{0, 0} 𝒜t where
  mod := ModuleCat.of Rt Rt
  grading i := (𝒜t i).toAddSubgroup
  isInternal := DirectSum.Decomposition.isInternal 𝒜t
  smul_mem := fun hr hm => SetLike.GradedMul.mul_mem hr hm

theorem t_ne_zero : t ≠ 0 := by
  intro (h0 : ι ℚ ℚ 1 = 0)
  have := equivMvPolynomial_ι_apply (Basis.singleton Unit ℚ) ()
  rw [Basis.singleton_apply, h0, map_zero] at this
  exact MvPolynomial.X_ne_zero _ this.symm

/-- Sanity (R-Mod): multiplication by `t` is `ℚ[t]`-linear but not a morphism of `R-Mod`
(morphisms have degree zero): no morphism `ℚ[t] → ℚ[t]` sends `1` to `t`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem not_exists_hom_one_eq_t :
    ¬ ∃ f : regular ⟶ regular, (GradedLeftModule.Hom.hom f).hom (1 : Rt) = t := by
  rintro ⟨f, hf⟩
  have h1 : (1 : Rt) ∈ 𝒜t 0 := SetLike.GradedOne.one_mem
  have h := GradedLeftModule.Hom.map_mem f (i := 0) (m := (1 : Rt)) h1
  rw [hf] at h
  have h2 : t ∈ 𝒜t 2 :=
    Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem (by omega) <| by
      rw [pow_one]; exact LinearMap.mem_range_self _ _
  exact absurd (DirectSum.degree_eq_of_mem_mem 𝒜t h2 (h : t ∈ 𝒜t 0) t_ne_zero) (by decide)

/-- The shifted regular graded module `ℚ[t](-2)`: degree `i` is `ℚ[t]_{i-2}`, so `1` sits in
degree two. -/
noncomputable abbrev regularShift : GradedLeftModule.{0, 0} 𝒜t where
  mod := ModuleCat.of Rt Rt
  grading i := (𝒜t (i - 2)).toAddSubgroup
  isInternal := by
    have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝒜t).1
      (DirectSum.Decomposition.isInternal 𝒜t)
    exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
      (𝒜t ∘ Equiv.subRight (2 : ℤ))).2
      ⟨h.1.comp (Equiv.subRight (2 : ℤ)).injective, ((Equiv.subRight 2).iSup_comp).trans h.2⟩
  smul_mem := fun {i j} _ _ hr hm => by
    have := SetLike.GradedMul.mul_mem hr hm
    rwa [show i + (j - 2) = i + j - 2 by ring] at this

/-- Right multiplication by `t` on `ℚ[t]`, as a map of `ModuleCat`. -/
noncomputable def mulTLin : ModuleCat.of Rt Rt ⟶ ModuleCat.of Rt Rt :=
  ModuleCat.ofHom (LinearMap.mulRight Rt t)

/-- Multiplication by `t`, `ℚ[t](-2) → ℚ[t]`, a degree-zero morphism of `R-Mod`: the standard
example of a nonzero morphism from a shift of `R` to `R`. -/
noncomputable def mulT : GradedLeftModule.Hom regularShift regular where
  hom := mulTLin
  map_mem := fun {i} {m} hm => by
    change m * t ∈ 𝒜t i
    have hm' : m ∈ 𝒜t (i - 2) := hm
    have h2 : t ∈ 𝒜t 2 := ι_mem_doubledIntGrading_two (k := ℚ) (1 : ℚ)
    have := SetLike.GradedMul.mul_mem hm' h2
    rwa [show i - 2 + 2 = i by ring] at this

/-- Sanity (R-Mod): `mulT` sends `1` (in degree two of the shift) to `t`, so it is nonzero. -/
theorem mulT_one : (GradedLeftModule.Hom.hom mulT).hom (1 : Rt) = t := one_mul t

/-- Sanity (R-Mod): every morphism `ℚ[t] → ℚ[t](-2)` kills `1`, since `1` has degree zero and
degree zero of `ℚ[t](-2)` is `ℚ[t]₋₂ = 0`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem hom_regular_regularShift_one (f : regular ⟶ regularShift) :
    (GradedLeftModule.Hom.hom f).hom (1 : Rt) = 0 := by
  have h1 : (1 : Rt) ∈ 𝒜t 0 := SetLike.GradedOne.one_mem
  have h := GradedLeftModule.Hom.map_mem f (i := 0) (m := (1 : Rt)) h1
  change _ ∈ doubledIntGrading ℚ ℚ (0 - 2) at h
  rw [show (0 : ℤ) - 2 = -2 by norm_num, doubledIntGrading_neg_two] at h
  exact (Submodule.mem_bot ℚ).1 h

/-- The zero graded module: the zero module with every piece `⊥`. -/
noncomputable abbrev zeroModule : GradedLeftModule.{0, 0} 𝒜t where
  mod := ModuleCat.of Rt PUnit
  grading _ := ⊥
  isInternal := by
    have h : DirectSum.IsInternal fun _ : ℤ =>
        (⊥ : AddSubgroup (ModuleCat.of Rt PUnit)).toIntSubmodule :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
        ⟨fun _ => disjoint_of_subsingleton, Subsingleton.elim _ _⟩
    exact h
  smul_mem := fun _ _ => (AddSubgroup.mem_bot).2 (Subsingleton.elim _ _)

/-- Sanity (R-Mod, degenerate): the zero graded module is a zero object of `R-Mod`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem isZero_zeroModule : Limits.IsZero zeroModule :=
  ⟨fun _ => ⟨⟨⟨0⟩, fun _ => GradedLeftModule.Hom.ext
      ((ModuleCat.isZero_of_subsingleton (ModuleCat.of Rt PUnit)).eq_of_src _ _)⟩⟩,
    fun _ => ⟨⟨⟨0⟩, fun _ => GradedLeftModule.Hom.ext
      ((ModuleCat.isZero_of_subsingleton (ModuleCat.of Rt PUnit)).eq_of_tgt _ _)⟩⟩⟩

/-- Sanity (shift): `ℚ[t]⟦-2⟧ ≅ ℚ[t](-2)`, so the shift `M⟦n⟧ᵢ = Mᵢ₊ₙ` is the source's `M(n)` and
`regularShift` is `R(-2)`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem nonempty_shift_regular_iso_regularShift :
    Nonempty ((shiftFunctor (GradedLeftModule.{0, 0} 𝒜t) (-2 : ℤ)).obj regular ≅ regularShift) :=
  ⟨{ hom := ⟨𝟙 (ModuleCat.of Rt Rt), fun {i m} hm => by
        change m ∈ 𝒜t (i + -2) at hm
        change m ∈ 𝒜t (i - 2)
        rwa [sub_eq_add_neg]⟩
     inv := ⟨𝟙 (ModuleCat.of Rt Rt), fun {i m} hm => by
        change m ∈ 𝒜t (i - 2) at hm
        change m ∈ 𝒜t (i + -2)
        rwa [← sub_eq_add_neg]⟩
     hom_inv_id := GradedLeftModule.Hom.ext (Category.id_comp _)
     inv_hom_id := GradedLeftModule.Hom.ext (Category.id_comp _) }⟩

/-- Multiplication by `t` as a degree-two morphism `ℚ[t] → ℚ[t]`, i.e. an element of the summand
`Hom(ℚ[t], ℚ[t](2)) = ShiftedHom ℚ[t] ℚ[t] 2` of the graded Hom. -/
noncomputable def mulTShifted : ShiftedHom regular regular (2 : ℤ) :=
  (⟨mulTLin, fun {i} {m} hm => by
      change m * t ∈ 𝒜t (i + 2)
      exact SetLike.GradedMul.mul_mem hm (ι_mem_doubledIntGrading_two (k := ℚ) (1 : ℚ))⟩ :
    GradedLeftModule.Hom regular ((shiftFunctor (GradedLeftModule.{0, 0} 𝒜t) (2 : ℤ)).obj regular))

/-- Sanity (graded Hom): multiplication by `t` is a nonzero element of degree two of
`Hom^•(ℚ[t], ℚ[t])`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem mulTShifted_ne_zero : mulTShifted ≠ 0 := by
  intro h0
  have h := congrArg
    (fun f : ShiftedHom regular regular (2 : ℤ) => (GradedLeftModule.Hom.hom f).hom (1 : Rt)) h0
  have h' : (1 : Rt) * t = 0 := h
  exact t_ne_zero ((one_mul t).symm.trans h')

/-- Sanity (graded Hom): degree one of `Hom^•(ℚ[t], ℚ[t])` is zero, since the odd degrees of
`ℚ[t]` vanish.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem shiftedHom_regular_one_eq_zero (f : ShiftedHom regular regular (1 : ℤ)) : f = 0 := by
  have hb : 𝒜t (0 + 1) = ⊥ := by
    change doubledIntGrading ℚ ℚ (0 + 1) = ⊥
    rw [doubledIntGrading]
    exact iSup₂_eq_bot.2 fun n hn => absurd hn (by omega)
  have h1 : (GradedLeftModule.Hom.hom f).hom (1 : Rt) = 0 := by
    have h0 : (1 : Rt) ∈ 𝒜t 0 := SetLike.GradedOne.one_mem
    have h := GradedLeftModule.Hom.map_mem f (i := 0) (m := (1 : Rt)) h0
    change _ ∈ 𝒜t (0 + 1) at h
    rw [hb] at h
    exact (Submodule.mem_bot ℚ (M := Rt)).1 h
  refine GradedLeftModule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun r => ?_))
  have h := map_smul (GradedLeftModule.Hom.hom f).hom (r : Rt) (1 : Rt)
  rw [smul_eq_mul, mul_one, h1, smul_zero] at h
  exact h

open GradedLeftModule in
/-- Sanity (`k`-linear): `c • 𝟙` on `ℚ[t]` is multiplication by the constant `c` (the scoped
`k`-linear structure, opened with `GradedLeftModule`).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem smul_id_regular_one (c : ℚ) :
    (GradedLeftModule.Hom.hom (c • 𝟙 regular)).hom (1 : Rt) = algebraMap ℚ Rt c := by
  change algebraMap ℚ Rt c • (1 : Rt) = _
  rw [smul_eq_mul, mul_one]

/-- Sanity (`k`-linear, `k = ℤ`): the algebra-induced action of `n : ℤ` on morphisms of graded
modules (the scoped `GradedLeftModule.homModule`) is the integer action `n • f` of the additive
group, so the scoped `Linear ℤ` structure agrees propositionally with
`CategoryTheory.Linear.preadditiveIntLinear`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem homModule_smul_int_eq_zsmul {R : Type*} [Ring R] {𝒜 : ℤ → Submodule ℤ R}
    [GradedAlgebra 𝒜] {M N : GradedLeftModule 𝒜} (n : ℤ) (f : M ⟶ N) :
    (GradedLeftModule.homModule M N).toSMul.smul n f = n • f := by
  refine GradedLeftModule.Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun m => ?_
  change algebraMap ℤ R n • f.hom.hom m = (n • f.hom).hom m
  rw [algebraMap_smul, ModuleCat.hom_zsmul, LinearMap.smul_apply]

end Modules

section Bimodules

/-- Sanity (R-Bim shift): an element of degree `d` of a graded bimodule `B` has degree `d - n` in
`B⟦n⟧`, the source's `B(n)` with `B(n)ᵢ = Bᵢ₊ₙ`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem mem_shift_gradedBimodule_of_mem {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (B : GradedBimodule 𝒜) (n : ℤ) {d : ℤ}
    {m : B.bimod} (hm : m ∈ B.grading d) :
    m ∈ ((shiftFunctor (GradedBimodule 𝒜) n).obj B).grading (d - n) := by
  change m ∈ B.grading (d - n + n)
  rwa [sub_add_cancel]

/-- For `k = ℤ`: the algebra-induced action of `n : ℤ` on morphisms of
graded bimodules (the scoped `GradedBimodule.homModule`, through `n ⊗ 1`) is the integer action
`n • f`, so the scoped `Linear ℤ` structure agrees propositionally with
`CategoryTheory.Linear.preadditiveIntLinear`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem gradedBimodule_homModule_smul_int_eq_zsmul {R : Type*} [Ring R]
    {𝒜 : ℤ → Submodule ℤ R} [GradedAlgebra 𝒜] {M N : GradedBimodule 𝒜} (n : ℤ) (f : M ⟶ N) :
    (GradedBimodule.homModule M N).toSMul.smul n f = n • f := by
  refine GradedBimodule.Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun m => ?_
  change algebraMap ℤ (TensorProduct ℤ R Rᵐᵒᵖ) n • f.hom.hom m = (n • f.hom).hom m
  rw [eq_intCast (algebraMap ℤ (TensorProduct ℤ R Rᵐᵒᵖ)) n, Int.cast_smul_eq_zsmul,
    ModuleCat.hom_zsmul, LinearMap.smul_apply]

end Bimodules

section BimoduleShift

open TwistedBimodule MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The regular bimodule `ℚ[x]`, graded by degree, as a graded bimodule over itself. -/
noncomputable def regularBimodule : GradedBimodule.{0, 0} 𝒜 where
  bimod := twisted (AlgHom.id ℚ A) (AlgHom.id ℚ A)
  grading := degGrading _ _
  isGrading :=
    { isInternal := isInternal_degGrading _ _
      left_mem := fun {i j r m} hr hm => by
        rw [mem_degGrading, twisted_smul, twistHom_tmul]
        rw [mem_degGrading] at hm
        simpa using SetLike.mul_mem_graded hr hm
      right_mem := fun {i j r m} hr hm => by
        rw [mem_degGrading, twisted_smul, twistHom_tmul]
        rw [mem_degGrading] at hm
        simpa [mul_comm] using SetLike.mul_mem_graded hm hr }

/-- Sanity (R-Bim shift, link): the shift `B⟦n⟧` of the `HasShift` structure on `R-Bim` is the
functor `GradedBimodule.shift n`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem shiftFunctor_gradedBimodule_eq_shift {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (n : ℤ) :
    shiftFunctor (GradedBimodule 𝒜) n = GradedBimodule.shift n :=
  rfl

/-- Sanity (R-Bim shift, value): in `ℚ[x](2)`, the regular graded bimodule `ℚ[x]` shifted by two,
the unit `1` sits in degree `-2`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem one_mem_shift_two_regular_grading_neg_two :
    (1 : A) ∈ ((GradedBimodule.shift 2).obj regularBimodule).grading (-2) :=
  mem_degGrading.mpr (isWeightedHomogeneous_one (R := ℚ) wt)

/-- In `ℚ[x](2)` the unit `1` no longer sits in degree `0`, whose
piece is the span of `x²`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem one_notMem_shift_two_regular_grading_zero :
    (1 : A) ∉ ((GradedBimodule.shift 2).obj regularBimodule).grading 0 := fun h =>
  absurd (IsWeightedHomogeneous.inj_right one_ne_zero
    (isWeightedHomogeneous_one (R := ℚ) wt) (mem_degGrading.mp h)) (by decide)

/-- R-Bim shift, value: `x²`, of degree two in `ℚ[x]`, has degree zero in `ℚ[x](2)`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem X_sq_mem_shift_two_regular_grading_zero :
    (X () ^ 2 : A) ∈ ((GradedBimodule.shift 2).obj regularBimodule).grading 0 :=
  mem_degGrading.mpr <| by
    have h := (isWeightedHomogeneous_X (R := ℚ) wt ()).pow 2
    simpa using h

/-- For `R-Bim`, the shift does not change the underlying bimodule map.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem shift_map_hom {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] {B C : GradedBimodule 𝒜} (n : ℤ) (f : B ⟶ C) :
    GradedBimodule.Hom.hom ((GradedBimodule.shift n).map f) = GradedBimodule.Hom.hom f :=
  rfl

/-- Sanity (R-Bim shift, additivity): shifting by `n` and then by `m` is shifting by `n + m`, and
shifting by zero changes nothing: `B(n)(m)ᵢ = B(n + m)ᵢ` and `B(0)ᵢ = Bᵢ`.
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem shift_shift_grading {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] (B : GradedBimodule 𝒜) (n m i : ℤ) :
    ((GradedBimodule.shift m).obj ((GradedBimodule.shift n).obj B)).grading i =
        ((GradedBimodule.shift (n + m)).obj B).grading i ∧
      ((GradedBimodule.shift 0).obj B).grading i = B.grading i := by
  refine ⟨?_, ?_⟩
  · change B.grading (i + m + n) = B.grading (i + (n + m))
    rw [add_assoc, add_comm m n]
  · change B.grading (i + 0) = B.grading i
    rw [add_zero]

end BimoduleShift

end PolynomialRing.Sanity
