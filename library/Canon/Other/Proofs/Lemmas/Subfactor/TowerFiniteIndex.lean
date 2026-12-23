import Canon.Other.Proofs.Lemmas.Subfactor.RightFrame
import Canon.Other.Proofs.Lemmas.Subfactor.BasicConstruction
import Canon.Other.Proofs.Lemmas.Subfactor.FrameTrace
import Canon.Other.Proofs.Subfactor.Tower
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# A tracial basic construction forces finite index

If the basic construction of `N ⊂ M` is a II₁ factor in which the trace extends that of `M`, then
`tr (x e) = c tr x` with `c ≠ 0`, and for a right family `R i` the elements `X i = R i V⋆` satisfy
`tr (X i (X i)⋆) = c ‖R i 1̂‖²` and `‖∑ X i (X i)⋆‖ ≤ 1`, so the index is at most `1 / c`.

## Main results

* `Canon.Subfactor.IsBasicConstruction.hasFiniteIndex`
* `Canon.Subfactor.IsBasicConstruction.comp_equiv`
* `Canon.Subfactor.JonesTower.hasFiniteIndex`
-/

open ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexOrder

universe u

namespace Canon

namespace FiniteVonNeumannAlgebra

theorem norm_tr_le {P : Type u} [CStarAlgebra P] [FiniteVonNeumannAlgebra P] (z : P) :
    ‖tr z‖ ≤ ‖z‖ := by
  have h1 : ‖toL2 (1 : P)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_toL2_sq]
    simp [tr_one]
  calc ‖tr z‖ = ‖⟪toL2 (1 : P), leftMul z (toL2 1)⟫_ℂ‖ := by simp [inner_toL2]
    _ ≤ ‖toL2 (1 : P)‖ * (‖z‖ * ‖toL2 (1 : P)‖) := by
        refine (norm_inner_le_norm _ _).trans ?_
        gcongr
        exact ((leftMul z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (NonUnitalStarAlgHom.norm_apply_le leftMul z) (norm_nonneg _))
    _ = ‖z‖ := by rw [h1]; ring

theorem ext_toL2 {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]
    {S T : L2 M →L[ℂ] L2 M} (h : ∀ a, S (toL2 a) = T (toL2 a)) : S = T :=
  ContinuousLinearMap.ext fun ξ => congrFun (denseRange_toL2.equalizer S.continuous T.continuous
    (funext h)) ξ

section equiv

variable {M M' : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [CStarAlgebra M']
  [FiniteVonNeumannAlgebra M'] (θ : M ≃⋆ₐ[ℂ] M') (hθ : ∀ x, tr (θ x) = tr x)

/-- The map of `L²` spaces given by a trace-preserving isomorphism, as a linear map of `M`. -/
noncomputable def mapL2 : L2 M →L[ℂ] L2 M' :=
  (toL2.comp (θ : M →⋆ₐ[ℂ] M').toAlgHom.toLinearMap).extendOfNorm (toL2 (M := M))

include hθ

theorem mapL2_toL2 (x : M) : mapL2 θ (toL2 x) = toL2 (θ x) :=
  LinearMap.extendOfNorm_eq denseRange_toL2 ⟨1, fun y => by
    show ‖toL2 (θ y)‖ ≤ 1 * ‖toL2 y‖
    rw [one_mul, norm_toL2, norm_toL2, twoNorm, twoNorm, ← map_star, ← map_mul, hθ]⟩ x

theorem mapL2_symm_mapL2 (ξ : L2 M) : mapL2 θ.symm (mapL2 θ ξ) = ξ :=
  congrFun (denseRange_toL2.equalizer ((mapL2 θ.symm).comp (mapL2 θ)).continuous continuous_id
    (funext fun x => by
      show mapL2 θ.symm (mapL2 θ (toL2 x)) = toL2 x
      rw [mapL2_toL2 θ hθ, mapL2_toL2 θ.symm fun y => by rw [← hθ, θ.apply_symm_apply],
        θ.symm_apply_apply])) ξ

theorem norm_mapL2 (ξ : L2 M) : ‖mapL2 θ ξ‖ = ‖ξ‖ :=
  congrFun (denseRange_toL2.equalizer (mapL2 θ).continuous.norm continuous_norm
    (funext fun x => by
      simp only [Function.comp_apply, mapL2_toL2 θ hθ, norm_toL2, twoNorm]
      rw [← map_star, ← map_mul, hθ])) ξ

/-- A trace-preserving isomorphism gives a unitary of the `L²` spaces. -/
noncomputable def congrL2 : L2 M ≃ₗᵢ[ℂ] L2 M' :=
  LinearIsometryEquiv.ofSurjective ⟨(mapL2 θ).toLinearMap, norm_mapL2 θ hθ⟩ fun η =>
    ⟨mapL2 θ.symm η, by
      have h : ∀ y, tr (θ.symm y) = tr y := fun y => by rw [← hθ, θ.apply_symm_apply]
      simpa using mapL2_symm_mapL2 θ.symm h η⟩

theorem congrL2_toL2 (x : M) : congrL2 θ hθ (toL2 x) = toL2 (θ x) :=
  mapL2_toL2 θ hθ x

theorem congrL2_symm_toL2 (y : M') : (congrL2 θ hθ).symm (toL2 y) = toL2 (θ.symm y) := by
  rw [LinearIsometryEquiv.symm_apply_eq, congrL2_toL2, θ.apply_symm_apply]

end equiv

end FiniteVonNeumannAlgebra

namespace Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

namespace IsBasicConstruction

variable {N : Subfactor M} {P : Type u} [CStarAlgebra P] [FiniteVonNeumannAlgebra P]
  [IIOneFactor P] {ι : M →⋆ₐ[ℂ] P} {e : P} (hP : N.IsBasicConstruction ι e)

include hP

/-- A II₁ basic construction extending the trace exists only for finite index. -/
theorem hasFiniteIndex (htr : ∀ x, tr (ι x) = tr x) {N' : Subfactor P}
    (hN' : (N' : Set P) = Set.range ι) : N.HasFiniteIndex := by
  obtain ⟨c, hc⟩ := hP.exists_tr_mul_proj htr hN'
  have hproj : star e * e = e := by rw [hP.proj_star, hP.proj_mul_self]
  have hpos : 0 < c := by
    have he0 : e ≠ 0 := fun h => by
      have h2 := hP.ι_mul_proj_injective (b := 1) (b' := 0) (by simp [h])
      have := congrArg tr h2
      simp [tr_one] at this
    have h3 := tr_star_mul_self_pos e he0
    rw [hproj, show e = ι 1 * e by simp, hc, tr_one, mul_one] at h3
    exact h3
  obtain ⟨κ, R, hcomm, hsum, hindex⟩ := N.exists_rightFamily
  obtain ⟨φ, hinj, hrange, hι, he⟩ := hP
  have hX : ∀ i, ∃ x : P, φ x = R i ∘L adjoint N.inclL2 := fun i => by
    refine (hrange.symm ▸ ?_ : R i ∘L adjoint N.inclL2 ∈ Set.range φ)
    refine N.mem_basicConstruction_iff_commute_rightMul.2 fun a =>
      ContinuousLinearMap.ext fun ζ => ?_
    have h1 := congrArg (fun S : L2 M →L[ℂ] L2 N => S ζ) (N.rightMul_comp_adjoint_inclL2 a)
    have h2 := congrArg (fun S : L2 N →L[ℂ] L2 M => S (adjoint N.inclL2 ζ)) (hcomm i a)
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] at h1 h2 ⊢
    rw [h1, h2]
  choose x hx using hX
  -- the trace of each summand
  have htrx : ∀ i, (tr (x i * star (x i))).re = c.re * ‖R i (toL2 1)‖ ^ 2 := fun i => by
    obtain ⟨t, ht⟩ := exists_leftMul_eq (M := N) (T := adjoint (R i) ∘L R i) fun a => by
      refine ContinuousLinearMap.ext fun ζ => ?_
      have h1 := congrArg (fun S : L2 N →L[ℂ] L2 M => S ζ) (hcomm i a)
      have h := congrArg adjoint (hcomm i (star a))
      simp only [adjoint_comp, adjoint_rightMul, star_star, StarMemClass.coe_star] at h
      have h2 := congrArg (fun S : L2 M →L[ℂ] L2 N => S (R i ζ)) h
      simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] at h1 h2 ⊢
      rw [h1, ← h2]
    have h1 : star (x i) * x i = ι (t : M) * e := hinj <| by
      rw [map_mul, map_mul, map_star, hx, hι, he, star_eq_adjoint, adjoint_comp, adjoint_adjoint]
      refine ContinuousLinearMap.ext fun ζ => ?_
      have h2 := congrArg (fun S : L2 N →L[ℂ] L2 N => N.inclL2 (S (adjoint N.inclL2 ζ))) ht
      simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] at h2 ⊢
      rw [← h2, jonesProjection_eq_inclL2, ContinuousLinearMap.comp_apply]
      exact congrFun (denseRange_toL2.equalizer (N.inclL2.comp (leftMul t)).continuous
        ((leftMul (t : M)).comp N.inclL2).continuous (funext fun a => by simp)) _
    have h2 : (tr (t : M)).re = ‖R i (toL2 1)‖ ^ 2 := by
      have h := congrArg (fun S : L2 N →L[ℂ] L2 N => ⟪toL2 (1 : N), S (toL2 1)⟫_ℂ) ht
      simp only [ContinuousLinearMap.comp_apply, leftMul_toL2, mul_one, adjoint_inner_right,
        inner_toL2, star_one, one_mul] at h
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← h]
      rfl
    rw [tr_mul_comm, h1, hc, Complex.mul_re, h2, ← (Complex.lt_def.1 hpos).2]
    simp
  have hle : ∀ s : Finset κ, c.re * ∑ i ∈ s, ‖R i (toL2 1)‖ ^ 2 ≤ 1 := fun s => by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl fun i _ => htrx i, ← Complex.re_sum, ← map_sum]
    refine (Complex.re_le_norm _).trans ((norm_tr_le _).trans ?_)
    rw [← NonUnitalStarAlgHom.norm_map φ hinj]
    refine opNorm_le_bound _ zero_le_one fun η => ?_
    rw [one_mul, map_sum, _root_.sum_apply]
    refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
      (norm_sum_adjoint_le R hsum s η)
    rw [map_mul, map_star, hx, star_eq_adjoint, adjoint_comp, adjoint_adjoint]
    have := congrArg (fun S : L2 N →L[ℂ] L2 N => R i (S (adjoint (R i) η))) N.adjoint_inclL2_comp
    simpa using this
  show N.index ≠ ⊤
  rw [← hindex]
  have hc0 := (Complex.lt_def.1 hpos).1
  have hsummable : Summable fun i => ‖R i (toL2 1)‖ ^ 2 :=
    summable_of_sum_le (fun i => sq_nonneg _) fun s => (le_div_iff₀' hc0).2 (hle s)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hsummable]
  exact ENNReal.ofReal_ne_top

end IsBasicConstruction

/-- A basic construction is carried along a trace-preserving isomorphism. -/
theorem IsBasicConstruction.comp_equiv {M' : Type u} [CStarAlgebra M']
    [FiniteVonNeumannAlgebra M'] [IIOneFactor M'] {N : Subfactor M} {N' : Subfactor M'}
    (θ : M ≃⋆ₐ[ℂ] M') (hθ : ∀ x, tr (θ x) = tr x) (hN : ∀ x, θ x ∈ N' ↔ x ∈ N)
    {P : Type u} [CStarAlgebra P] {ι : M' →⋆ₐ[ℂ] P} {e : P}
    (hP : N'.IsBasicConstruction ι e) :
    N.IsBasicConstruction (ι.comp (θ : M →⋆ₐ[ℂ] M')) e := by
  obtain ⟨φ, hinj, hrange, hι, he⟩ := hP
  set U := congrL2 θ hθ
  set C := U.symm.conjStarAlgEquiv
  have hC : ∀ T : L2 M' →L[ℂ] L2 M', ∀ ξ, C T ξ = U.symm (T (U ξ)) := fun T ξ => rfl
  have hleft : ∀ x, C (leftMul (θ x)) = leftMul x := fun x => ext_toL2 fun y => by
    rw [hC, congrL2_toL2, leftMul_toL2, congrL2_symm_toL2, ← map_mul, θ.symm_apply_apply,
      leftMul_toL2]
  have hright : ∀ x, C (rightMul (θ x)) = rightMul x := fun x => ext_toL2 fun y => by
    rw [hC, congrL2_toL2, rightMul_toL2, congrL2_symm_toL2, ← map_mul, θ.symm_apply_apply,
      rightMul_toL2]
  have hproj : C N'.jonesProjection = N.jonesProjection := ext_toL2 fun y => by
    rw [hC, congrL2_toL2, jonesProjection_toL2, congrL2_symm_toL2, jonesProjection_toL2]
    have hmem : θ.symm (N'.condExp (θ y) : M') ∈ N := by
      rw [← hN, θ.apply_symm_apply]; exact (N'.condExp (θ y)).2
    rw [show N.condExp y = ⟨_, hmem⟩ from N.condExp_eq_of_trace_mul fun a => by
      show tr ((a : M) * θ.symm (N'.condExp (θ y) : M')) = _
      rw [← hθ, map_mul, θ.apply_symm_apply]
      exact (N'.trace_mul_condExp ⟨θ a, (hN a).2 a.2⟩ (θ y)).trans (by rw [← map_mul, hθ])]
  let Ch : (L2 M' →L[ℂ] L2 M') →⋆ₐ[ℂ] (L2 M →L[ℂ] L2 M) := StarAlgHomClass.toStarAlgHom C
  have hCh : Function.Injective Ch := EquivLike.injective C
  refine ⟨Ch.comp φ, hCh.comp hinj, ?_, fun x => ?_, ?_⟩
  · ext T
    have key : C.symm T ∈ N'.basicConstruction ↔ T ∈ N.basicConstruction := by
      rw [mem_basicConstruction_iff_commute_rightMul, mem_basicConstruction_iff_commute_rightMul]
      constructor
      · intro h n
        have h2 := congrArg C (h ⟨θ n, (hN n).2 n.2⟩)
        rw [map_mul, map_mul, hright, StarAlgEquiv.apply_symm_apply] at h2
        exact h2
      · intro h n
        refine EquivLike.injective C ?_
        have hn : θ.symm n ∈ N := by rw [← hN, θ.apply_symm_apply]; exact n.2
        rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply, ← θ.apply_symm_apply (n : M'), hright]
        exact h ⟨_, hn⟩
    constructor
    · rintro ⟨p, rfl⟩
      refine key.1 ?_
      show C.symm (C (φ p)) ∈ _
      rw [StarAlgEquiv.symm_apply_apply, ← SetLike.mem_coe, ← hrange]
      exact ⟨p, rfl⟩
    · intro h
      obtain ⟨p, hp⟩ : C.symm T ∈ Set.range φ := hrange ▸ key.2 h
      exact ⟨p, show C (φ p) = T by rw [hp, StarAlgEquiv.apply_symm_apply]⟩
  · show C (φ (ι (θ x))) = _
    rw [hι, hleft]
  · show C (φ e) = _
    rw [he, hproj]

namespace JonesTower

variable {N : Subfactor M} (T : N.JonesTower)

/-- In a tower, `N` is the preimage of the first subfactor. -/
theorem iso₁_mem_sub_iff (x : M) : T.iso₁ x ∈ T.sub 0 ↔ x ∈ N := by
  rw [← SetLike.mem_coe, T.coe_sub]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := EquivLike.surjective T.iso₀ y
    rw [T.incl_iso₀] at hy
    exact EquivLike.injective T.iso₁ hy ▸ a.2
  · exact fun h => ⟨T.iso₀ ⟨x, h⟩, T.incl_iso₀ ⟨x, h⟩⟩

/-- The first step of a tower is a basic construction of `N`. -/
theorem isBasicConstruction_iso₁ :
    N.IsBasicConstruction ((T.incl 1).comp (T.iso₁ : M →⋆ₐ[ℂ] T.obj 1)) (T.proj 0) :=
  (T.isBasicConstruction 0).comp_equiv T.iso₁ T.tr_iso₁ T.iso₁_mem_sub_iff

/-- A subfactor with a Jones tower has finite index. -/
theorem hasFiniteIndex (T : N.JonesTower) : N.HasFiniteIndex :=
  T.isBasicConstruction_iso₁.hasFiniteIndex (fun x => (T.tr_incl 1 _).trans (T.tr_iso₁ x))
    (N' := T.sub 1) (by
      rw [T.coe_sub, StarAlgHom.coe_comp, Set.range_comp,
        show Set.range (T.iso₁ : M →⋆ₐ[ℂ] T.obj 1) = Set.univ from
          (EquivLike.surjective T.iso₁).range_eq,
        Set.image_univ])

end JonesTower

end Subfactor

end Canon
