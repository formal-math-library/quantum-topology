import Canon.Other.Proofs.Subfactor.Tower
import Canon.Other.Proofs.Lemmas.Subfactor.Index

/-!
# Algebra in a basic construction with a finite basis

Let `(P, ι, e)` be a basic construction of `N ⊂ M` in which the trace extends that of `M`, and let
`B` be a finite basis of `M` over `N`. Then `tr (x e) = c tr x`, `c ∑ tr (b b⋆) = 1`, every element
of `P e` lies in `M e`, and a second basic construction gives the relations of Temperley and Lieb
and the basis `{b e}` of `P` over `M`.

## Main results

* `Canon.Subfactor.IsBasicConstruction.tr_mul_proj`
* `Canon.Subfactor.IsBasicConstruction.exists_mul_proj_eq`
* `Canon.Subfactor.IsBasicConstruction.proj_mul_proj'_mul_proj`
-/

open scoped InnerProductSpace

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra ContinuousLinearMap

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} {B : Finset M}
  {P : Type u} [CStarAlgebra P] [FiniteVonNeumannAlgebra P] [IIOneFactor P]
  {ι : M →⋆ₐ[ℂ] P} {e : P}

/-- A functional on `N` of the form `a ↦ tr (a h)`, with `h` in `N`, is tracial only for scalar
`h`. -/
theorem exists_algebraMap_eq_of_tracial (h : N)
    (hh : ∀ a b : N, tr ((a * b : N) * h : N) = tr ((b * a : N) * h : N)) :
    ∃ c : ℂ, algebraMap ℂ N c = h := by
  have hc : h ∈ Set.center N := by
    rw [Semigroup.mem_center_iff]
    intro g
    refine sub_eq_zero.1 (eq_zero_of_trace_star_mul_self_re_le_zero ?_)
    have : tr (star (g * h - h * g) * (g * h - h * g)) = 0 := by
      set y := star (g * h - h * g)
      have h1 : tr (y * (g * h)) = tr (g * y * h) := by
        rw [← mul_assoc]; exact hh y g
      have h2 : tr (y * (h * g)) = tr (g * y * h) := by
        rw [← mul_assoc, tr_mul_comm, ← mul_assoc]
      rw [mul_sub, map_sub, h1, h2, sub_self]
    rw [this]; simp
  rwa [IIOneFactor.center_eq] at hc

namespace IsBasicConstruction

variable (hP : N.IsBasicConstruction ι e)

include hP

omit [FiniteVonNeumannAlgebra P] [IIOneFactor P] in
theorem ext_of_apply {a b : P}
    (h : ∀ φ : P →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M), (∀ x, φ (ι x) = leftMul x) →
      φ e = N.jonesProjection → φ a = φ b) : a = b := by
  obtain ⟨φ, hinj, -, hι, he⟩ := hP
  exact hinj (h φ hι he)

omit [FiniteVonNeumannAlgebra P] [IIOneFactor P] in
theorem proj_star : star e = e :=
  hP.ext_of_apply fun φ _ he => by
    rw [map_star, he, N.isStarProjection_jonesProjection.isSelfAdjoint.star_eq]

omit [FiniteVonNeumannAlgebra P] [IIOneFactor P] in
theorem proj_mul_self : e * e = e :=
  hP.ext_of_apply fun φ _ he => by
    rw [map_mul, he, N.isStarProjection_jonesProjection.isIdempotentElem.eq]

omit [FiniteVonNeumannAlgebra P] [IIOneFactor P] in
theorem proj_mul_ι (a : N) : e * ι (a : M) = ι (a : M) * e :=
  hP.ext_of_apply fun φ hι he => by rw [map_mul, map_mul, hι, he, jonesProjection_mul_leftMul]

omit [FiniteVonNeumannAlgebra P] [IIOneFactor P] in
theorem proj_mul_ι_mul_proj (x : M) : e * ι x * e = ι (N.condExp x : M) * e :=
  hP.ext_of_apply fun φ hι he => by
    simp only [map_mul, hι, he, jonesProjection_mul_leftMul_mul]

omit [FiniteVonNeumannAlgebra P] [IIOneFactor P] in
theorem ι_mul_proj_injective {b b' : M} (h : ι b * e = ι b' * e) : b = b' := by
  obtain ⟨φ, -, -, hι, he⟩ := hP
  have := congrArg (fun p => φ p (toL2 1)) h
  simp only [map_mul, hι, he, mul_apply_eq_comp, jonesProjection_toL2] at this
  have h1 : (N.condExp 1 : M) = 1 := by
    have := N.condExp_coe 1
    simp only [OneMemClass.coe_one] at this
    rw [this]; rfl
  simp only [h1, leftMul_toL2, mul_one] at this
  exact toL2_injective this

omit [FiniteVonNeumannAlgebra P] [IIOneFactor P] in
theorem sum_ι_mul_proj_mul_ι (hB : N.IsPimsnerPopaBasis B) :
    ∑ b ∈ B, ι b * e * ι (star b) = 1 :=
  hP.ext_of_apply fun φ hι he => by
    simp only [map_sum, map_mul, map_one, hι, he]
    exact hB

variable (htr : ∀ x, tr (ι x) = tr x) {N' : Subfactor P} (hN' : (N' : Set P) = Set.range ι)

include htr hN'

/-- The Markov property, up to the value of the constant. -/
theorem exists_tr_mul_proj : ∃ c : ℂ, ∀ x : M, tr (ι x * e) = c * tr x := by
  -- `h` represents `a ↦ tr (a e)` on `N`
  obtain ⟨h, hh⟩ : ∃ h : N, ∀ a : N, tr (ι (a : M) * e) = tr (a * h) := by
    obtain ⟨m, hm⟩ : (N'.condExp e : P) ∈ Set.range ι := hN' ▸ (N'.condExp e).2
    refine ⟨N.condExp m, fun a => ?_⟩
    have hmem : ι (a : M) ∈ N' := by
      rw [← SetLike.mem_coe, hN']; exact ⟨_, rfl⟩
    rw [← N'.trace_mul_condExp ⟨ι (a : M), hmem⟩, ← hm, ← map_mul, htr, ← N.trace_mul_condExp]
    rfl
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_tracial h fun a b => by
    rw [← hh, ← hh]
    simp only [MulMemClass.coe_mul, map_mul]
    rw [mul_assoc, ← hP.proj_mul_ι, ← mul_assoc, tr_mul_comm, ← mul_assoc]
  refine ⟨c, fun x => ?_⟩
  have h1 : tr (ι x * e) = tr (e * ι x * e) := by
    conv_rhs => rw [mul_assoc, tr_mul_comm, mul_assoc, hP.proj_mul_self]
  rw [h1, hP.proj_mul_ι_mul_proj, hh, ← hc, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
    mul_one, map_smul, smul_eq_mul, ← N.trace_condExp x]
  rfl

/-- The Markov property, with the constant computed from a basis. -/
theorem tr_mul_proj {c : ℂ} (hB : N.IsPimsnerPopaBasis B)
    (hc : c * ∑ b ∈ B, tr (b * star b) = 1) (x : M) : tr (ι x * e) = c * tr x := by
  obtain ⟨c', hc'⟩ := hP.exists_tr_mul_proj htr hN'
  have h1 : c' * ∑ b ∈ B, tr (b * star b) = 1 := by
    have := congrArg tr (hP.sum_ι_mul_proj_mul_ι hB)
    rw [map_sum, tr_one] at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tr_mul_comm (ι b * e), ← mul_assoc, ← map_mul, hc', tr_mul_comm b]
  have h0 : ∑ b ∈ B, tr (b * star b) ≠ 0 := fun h => by simp [h] at hc
  rw [hc', mul_right_cancel₀ h0 (h1.trans hc.symm)]

omit [FiniteVonNeumannAlgebra P] [IIOneFactor P] htr hN' in
/-- The push-down: `P e = M e`. -/
theorem exists_mul_proj_eq (hB : N.IsPimsnerPopaBasis B) (y : P) :
    ∃ m : M, y * e = ι m * e := by
  obtain ⟨φ, hinj, hran, hι, he⟩ := hP
  set T := φ y
  have hT : ∀ a : N, T * rightMul (a : M) = rightMul (a : M) * T := by
    refine fun a => N.commute_rightMul_of_mem_basicConstruction ?_ a
    rw [← SetLike.mem_coe, ← hran]
    exact ⟨y, rfl⟩
  set ξ := T (toL2 1) with hξ
  have hTa : ∀ a : N, T (toL2 (a : M)) = rightMul (a : M) ξ := fun a => by
    have := congrFun (congrArg DFunLike.coe (hT a)) (toL2 1)
    simpa using this
  have hη : ∀ b : M, ∃ n : N, toL2 (n : M) = N.jonesProjection (leftMul (star b) ξ) := by
    intro b
    refine (N.exists_toL2_eq (C := ‖leftMul (star b)‖ * ‖T‖) (by positivity)
      (Submodule.starProjection_apply_mem _ _) fun a a' => ?_).imp fun n hn => hn.2
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (N.toL2_mem_l2Subspace _), MulMemClass.coe_mul,
      ← rightMul_toL2, ← adjoint_inner_right]
    refine (norm_inner_le_norm _ _).trans ?_
    have hadj : adjoint (rightMul (a' : M)) = rightMul ((star a' : N) : M) := by
      refine ContinuousLinearMap.ext fun ζ => ?_
      refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
        (ContinuousLinearMap.continuous _) (funext fun x => ?_)) ζ
      simp [adjoint_rightMul_toL2]
    have hle : ‖adjoint (rightMul (a' : M)) (leftMul (star b) ξ)‖ ≤
        ‖leftMul (star b)‖ * ‖T‖ * ‖toL2 (a' : M)‖ := by
      rw [hadj, ← mul_apply_eq_comp, ← leftMul_comp_rightMul, mul_apply_eq_comp, ← hTa]
      refine (le_opNorm _ _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((le_opNorm _ _).trans ?_) (norm_nonneg _)
      rw [StarMemClass.coe_star, norm_toL2_star]
    calc _ ≤ ‖toL2 (a : M)‖ * (‖leftMul (star b)‖ * ‖T‖ * ‖toL2 (a' : M)‖) := by gcongr
      _ = _ := by ring
  choose n hn using hη
  refine ⟨∑ b ∈ B, b * (n b : M), hinj (ContinuousLinearMap.ext fun ζ => ?_)⟩
  refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
    (ContinuousLinearMap.continuous _) (funext fun x => ?_)) ζ
  have hξm : ξ = toL2 (∑ b ∈ B, b * (n b : M)) := by
    have := congrFun (congrArg DFunLike.coe hB) ξ
    simp only [FunLike.coe_sum, Finset.sum_apply, mul_apply_eq_comp,
      one_apply_eq_self] at this
    rw [map_sum]
    conv_lhs => rw [← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← leftMul_toL2, hn]
  simp only [map_mul, hι, he, Function.comp_apply, mul_apply_eq_comp, jonesProjection_toL2]
  rw [show φ y = T from rfl, hTa, hξm, rightMul_toL2, leftMul_toL2]

omit [FiniteVonNeumannAlgebra P] [IIOneFactor P] htr hN' in
/-- The element `e` of the basic construction reverses the push-down. -/
theorem exists_proj_mul_eq (hB : N.IsPimsnerPopaBasis B) (y : P) :
    ∃ m : M, e * y = e * ι m := by
  obtain ⟨m, hm⟩ := hP.exists_mul_proj_eq hB (star y)
  refine ⟨star m, ?_⟩
  have := congrArg star hm
  rwa [star_mul, star_mul, star_star, hP.proj_star, ← map_star] at this

variable {c : ℂ}

omit [IIOneFactor M] hP in
theorem condExp_proj (hM : ∀ x, tr (ι x * e) = c * tr x) :
    (N'.condExp e : P) = c • 1 := by
  suffices N'.condExp e = c • 1 by rw [this]; rfl
  refine N'.condExp_eq_of_trace_mul fun a => ?_
  obtain ⟨z, hz⟩ : (a : P) ∈ Set.range ι := hN' ▸ a.2
  rw [show ((c • 1 : N') : P) = c • 1 from rfl, mul_smul_comm, mul_one, map_smul, smul_eq_mul,
    ← hz, htr, hM]

variable {Q : Type u} [CStarAlgebra Q] {κ : P →⋆ₐ[ℂ] Q} {f : Q}
  (hQ : N'.IsBasicConstruction κ f)

include hQ

omit [IIOneFactor M] hP in
theorem proj'_mul_proj_mul_proj' (hM : ∀ x, tr (ι x * e) = c * tr x) :
    f * κ e * f = c • f := by
  rw [hQ.proj_mul_ι_mul_proj, condExp_proj htr hN' hM, map_smul, map_one, smul_mul_assoc,
    one_mul]

omit [IIOneFactor M] hP in
theorem proj_mul_proj'_mul_proj_of_pushdown (hpush : ∀ y, ∃ m : M, e * y = e * ι m)
    (hM : ∀ x, tr (ι x * e) = c * tr x) : κ e * f * κ e = c • κ e :=
  hQ.ext_of_apply fun φ hκ hf => by
    simp only [map_mul, map_smul, hκ, hf]
    refine ContinuousLinearMap.ext fun ζ => ?_
    refine congrFun (denseRange_toL2.equalizer (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) (funext fun y => ?_)) ζ
    obtain ⟨m, hm⟩ := hpush y
    simp only [Function.comp_apply, mul_apply_eq_comp, smul_apply, leftMul_toL2,
      jonesProjection_toL2]
    have hmem : ι m ∈ N' := by
      rw [← SetLike.mem_coe, hN']; exact ⟨m, rfl⟩
    have h2 := N'.condExp_mul_right e ⟨ι m, hmem⟩
    rw [hm, h2, MulMemClass.coe_mul, condExp_proj htr hN' hM, smul_mul_assoc, one_mul,
      mul_smul_comm, map_smul]

theorem proj_mul_proj'_mul_proj (hB : N.IsPimsnerPopaBasis B)
    (hM : ∀ x, tr (ι x * e) = c * tr x) : κ e * f * κ e = c • κ e :=
  proj_mul_proj'_mul_proj_of_pushdown htr hN' hQ (hP.exists_proj_mul_eq hB) hM

theorem sum_basis (hB : N.IsPimsnerPopaBasis B) (hM : ∀ x, tr (ι x * e) = c * tr x)
    {δ : ℂ} (hδ : δ * star δ * c = 1) :
    ∑ b ∈ B, κ (ι b * (δ • e)) * f * star (κ (ι b * (δ • e))) = 1 := by
  have : ∀ b : M, κ (ι b * (δ • e)) * f * star (κ (ι b * (δ • e))) =
      κ (ι b * e * ι (star b)) := by
    intro b
    have h := hP.proj_mul_proj'_mul_proj htr hN' hQ hB hM
    calc _ = (δ * star δ) • (κ (ι b) * (κ e * f * κ e) * κ (ι (star b))) := by
          rw [← map_star κ, star_mul, star_smul, hP.proj_star, ← map_star ι]
          simp only [map_mul, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
          rw [mul_comm (star δ) δ]
      _ = _ := by
          rw [h, mul_smul_comm, smul_mul_assoc, smul_smul, hδ, one_smul]
          simp only [map_mul]
  simp only [this, ← map_sum, hP.sum_ι_mul_proj_mul_ι hB, map_one]

open Classical in
/-- The elements `δ b e` form a basis of `P` over `M`. -/
theorem isPimsnerPopaBasis_image (hB : N.IsPimsnerPopaBasis B)
    (hM : ∀ x, tr (ι x * e) = c * tr x) {δ : ℂ} (hδ : δ * star δ * c = 1) :
    N'.IsPimsnerPopaBasis (B.image fun b => ι b * (δ • e)) ∧
      ∑ y ∈ B.image (fun b => ι b * (δ • e)), tr (y * star y) = δ * star δ := by
  have hδ0 : δ ≠ 0 := fun h => by simp [h] at hδ
  have hinj : Set.InjOn (fun b => ι b * (δ • e)) B := fun b _ b' _ h => by
    simp only [mul_smul_comm] at h
    exact hP.ι_mul_proj_injective (smul_right_injective P hδ0 h)
  constructor
  · obtain ⟨φ, -, -, hκ, hf⟩ := id hQ
    have := congrArg φ (hP.sum_basis htr hN' hQ hB hM hδ)
    simp only [map_sum, map_mul, map_one, map_star, hf] at this
    rw [IsPimsnerPopaBasis, Finset.sum_image hinj, ← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hκ, map_mul, jonesProjection, map_star]
  · rw [Finset.sum_image hinj]
    have h1 : ∀ b : M, tr ((ι b * (δ • e)) * star (ι b * (δ • e))) =
        δ * star δ * tr (ι b * e * ι (star b)) := by
      intro b
      rw [star_mul, star_smul, hP.proj_star, ← map_star]
      simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
      rw [← mul_assoc (ι b * e), mul_assoc (ι b), hP.proj_mul_self]
      ring
    rw [Finset.sum_congr rfl fun b _ => h1 b, ← Finset.mul_sum, ← map_sum,
      hP.sum_ι_mul_proj_mul_ι hB, tr_one, mul_one]

end IsBasicConstruction

namespace JonesTower

variable (T : N.JonesTower)

/-- The expectation of the first floor of a tower onto the bottom is that of `M` onto `N`. -/
theorem condExp_sub_zero (x : M) :
    ((T.sub 0).condExp (T.iso₁ x) : T.obj 1) = T.iso₁ (N.condExp x : M) := by
  have hmem : T.iso₁ (N.condExp x : M) ∈ T.sub 0 := by
    rw [← T.incl_iso₀, ← SetLike.mem_coe, T.coe_sub]
    exact ⟨_, rfl⟩
  suffices (T.sub 0).condExp (T.iso₁ x) = ⟨_, hmem⟩ by rw [this]
  refine (T.sub 0).condExp_eq_of_trace_mul fun y => ?_
  obtain ⟨z, hz⟩ : (y : T.obj 1) ∈ Set.range (T.incl 0) := T.coe_sub 0 ▸ y.2
  obtain ⟨a, rfl⟩ := EquivLike.surjective T.iso₀ z
  rw [T.incl_iso₀] at hz
  rw [← hz, ← map_mul, ← map_mul, T.tr_iso₁, T.tr_iso₁, N.trace_mul_condExp]

open Classical in
theorem isPimsnerPopaBasis_sub_zero (hB : N.IsPimsnerPopaBasis B) :
    (T.sub 0).IsPimsnerPopaBasis (B.image T.iso₁) := by
  rw [isPimsnerPopaBasis_iff] at hB ⊢
  intro y
  obtain ⟨x, rfl⟩ := EquivLike.surjective T.iso₁ y
  rw [Finset.sum_image (EquivLike.injective T.iso₁).injOn]
  simp only [← map_star, ← map_mul, T.condExp_sub_zero, ← map_sum, hB x]

/-- A level of a tower lies in the copy of it inside the next level. -/
theorem incl_mem_sub (n : ℕ) (x : T.obj n) : T.incl n x ∈ T.sub n := by
  rw [← SetLike.mem_coe, T.coe_sub]; exact ⟨x, rfl⟩

end JonesTower

end Canon.Subfactor
