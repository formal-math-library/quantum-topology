import Canon.Other.Proofs.Lemmas.Subfactor.FrameTrace
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# The index of a II₁ factor in the basic construction

For a subfactor with a right frame, the factor `M` is a subfactor of the basic construction `P`,
of index `d`: if `X i = R i V⋆` for the inclusion `V` of `L²(N)`, the elements `√d (X i)⋆` form a
frame of `P` over `M`. The push-down `E(z e) e = d⁻¹ z e` comes from the density of the span of
`M` and `M e M` in `L²(P)`.

## Main results

* `Canon.Subfactor.ofRange`: the image of a trace-preserving homomorphism, as a subfactor.
* `Canon.Subfactor.RightFrame.index_range`
-/

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

universe u v

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

section ofRange

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {P : Type v} [CStarAlgebra P] [FiniteVonNeumannAlgebra P] [IIOneFactor P]
  (ι : M →⋆ₐ[ℂ] P) (htr : ∀ x, tr (ι x) = tr x)

include htr

omit [IIOneFactor M] [IIOneFactor P] in
theorem injective_of_tr_eq : Function.Injective ι := by
  refine (injective_iff_map_eq_zero ι).2 fun a ha => ?_
  refine eq_zero_of_trace_star_mul_self_re_le_zero ?_
  rw [← htr, map_mul, ha, mul_zero, map_zero]
  simp

/-- The image of a trace-preserving ⋆-homomorphism of II₁ factors, as a subfactor. -/
noncomputable def ofRange : Subfactor P where
  toStarSubalgebra := ι.range
  isVonNeumannSubalgebra x hx hc := by
    choose m hm using fun n => (hx n).1
    have hm' : ∀ n, ι (m n) = x n := hm
    obtain ⟨a, ha, hlim⟩ := FiniteVonNeumannAlgebra.complete_unitBall m (fun n => by
      rw [← NonUnitalStarAlgHom.norm_map ι (injective_of_tr_eq ι htr), hm']; exact (hx n).2)
      fun ε hε => by
        obtain ⟨K, hK⟩ := hc ε hε
        refine ⟨K, fun p hp q hq => ?_⟩
        have h := hK p hp q hq
        rwa [← hm', ← hm', ← map_sub, ← map_star, ← map_mul, htr] at h
    refine ⟨ι a, ⟨a, rfl⟩, ?_, ?_⟩
    · rwa [NonUnitalStarAlgHom.norm_map ι (injective_of_tr_eq ι htr)]
    · refine hlim.congr fun n => ?_
      rw [← hm', ← map_sub, ← map_star, ← map_mul, htr]
  center_eq' := by
    refine Set.Subset.antisymm (fun z hz => ?_) ?_
    · obtain ⟨m, hm⟩ := z.2
      have hm' : ι m = (z : P) := hm
      have hc : m ∈ Set.center M := Semigroup.mem_center_iff.2 fun g => by
        refine injective_of_tr_eq ι htr ?_
        rw [map_mul, map_mul, hm']
        exact congrArg Subtype.val (Semigroup.mem_center_iff.1 hz ⟨ι g, g, rfl⟩)
      rw [IIOneFactor.center_eq] at hc
      obtain ⟨c, rfl⟩ := hc
      exact ⟨c, Subtype.ext (by rw [← hm', AlgHomClass.commutes]; rfl)⟩
    · rintro _ ⟨c, rfl⟩
      exact Semigroup.mem_center_iff.2 fun y => (Algebra.commutes c y).symm
  not_finiteDimensional' h := by
    refine IIOneFactor.not_finiteDimensional (M := M) ?_
    let f : M →ₗ[ℂ] ι.range :=
      { toFun := fun a => ⟨ι a, a, rfl⟩
        map_add' := fun a b => Subtype.ext (map_add ι a b)
        map_smul' := fun c a => Subtype.ext (map_smul ι c a) }
    have := h
    exact Module.Finite.of_injective f fun a b hab =>
      injective_of_tr_eq ι htr (congrArg Subtype.val hab)

theorem coe_ofRange : (ofRange ι htr : Set P) = Set.range ι := rfl

theorem mem_ofRange (x : M) : ι x ∈ ofRange ι htr := ⟨x, rfl⟩

end ofRange

section condExp

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {P : Type u} [CStarAlgebra P] [FiniteVonNeumannAlgebra P] [IIOneFactor P]
  (ι : M →⋆ₐ[ℂ] P) (htr : ∀ x, tr (ι x) = tr x)

include htr

theorem condExp_ofRange_proj_mul {N : Subfactor M} {e : P} (hP : N.IsBasicConstruction ι e)
    {c : ℂ} (hM : ∀ x, tr (ι x * e) = c * tr x) (x : M) :
    ((ofRange ι htr).condExp (ι x * e) : P) = c • ι x := by
  have := hP
  rw [(ofRange ι htr).condExp_mul_left ⟨ι x, mem_ofRange ι htr x⟩, MulMemClass.coe_mul,
    IsBasicConstruction.condExp_proj htr (coe_ofRange ι htr) hM, mul_smul_comm, mul_one]

end condExp

namespace RightFrame

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M} (F : N.RightFrame)

/-- The carrier of the basic construction. -/
abbrev Carrier (_F : N.RightFrame) : Type u := N.basicConstruction.toStarSubalgebra

noncomputable instance : FiniteVonNeumannAlgebra F.Carrier := F.finiteVonNeumannAlgebra

instance : IIOneFactor F.Carrier := F.iiOneFactor

/-- The inclusion of `M` in the basic construction. -/
noncomputable def incl : M →⋆ₐ[ℂ] F.Carrier :=
  leftMul.codRestrict N.basicConstruction.toStarSubalgebra N.leftMul_mem_basicConstruction

/-- The Jones projection, in the basic construction. -/
noncomputable def proj : F.Carrier :=
  ⟨N.jonesProjection, N.jonesProjection_mem_basicConstruction⟩

theorem tr_eq (z : F.Carrier) : tr z = F.state (z : L2 M →L[ℂ] L2 M) := rfl

theorem tr_incl (x : M) : tr (F.incl x) = tr x :=
  F.state_leftMul x

theorem isBasicConstruction : N.IsBasicConstruction F.incl F.proj :=
  ⟨N.basicConstruction.toStarSubalgebra.subtype, Subtype.val_injective, Subtype.range_coe,
    fun _ => rfl, rfl⟩

/-- `M` as a subfactor of the basic construction. -/
noncomputable def range : Subfactor F.Carrier := ofRange F.incl F.tr_incl

theorem tr_mul_proj (x : M) : tr (F.incl x * F.proj) = ((F.dim⁻¹ : ℝ) : ℂ) * tr x := by
  obtain ⟨c, hc⟩ := F.isBasicConstruction.exists_tr_mul_proj F.tr_incl
    (coe_ofRange F.incl F.tr_incl)
  have h := hc 1
  rw [map_one, one_mul, tr_one, mul_one, F.tr_eq] at h
  rw [hc x, ← h]
  exact congrArg (· * tr x) F.state_jonesProjection

theorem norm_apply_vec_le (z : F.Carrier) (i : F.ι) :
    ‖(z : L2 M →L[ℂ] L2 M) (F.vec i)‖ ≤ Real.sqrt F.dim * ‖toL2 z‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt F.dim_pos.le, norm_toL2_sq]
  show _ ≤ F.dim * (F.state (star (z : L2 M →L[ℂ] L2 M) * z)).re
  rw [F.state_star_mul_self, Complex.ofReal_re, ← mul_assoc, mul_inv_cancel₀ F.dim_pos.ne', one_mul]
  exact (F.summable_sq_norm_apply _).le_tsum i fun _ _ => sq_nonneg _

/-- The map `ẑ ↦ z (R i 1̂)` on the vectors of the basic construction. -/
noncomputable def applyVec (i : F.ι) : L2 F.Carrier →L[ℂ] L2 M :=
  ((ContinuousLinearMap.apply ℂ (L2 M) (F.vec i)).toLinearMap ∘ₗ
    N.basicConstruction.toStarSubalgebra.toSubalgebra.val.toLinearMap).extendOfNorm
      (toL2 (M := F.Carrier))

@[simp]
theorem applyVec_toL2 (i : F.ι) (z : F.Carrier) :
    F.applyVec i (toL2 z) = (z : L2 M →L[ℂ] L2 M) (F.vec i) :=
  LinearMap.extendOfNorm_eq denseRange_toL2 ⟨Real.sqrt F.dim, fun y => F.norm_apply_vec_le y i⟩ z

theorem applyVec_leftMul (i : F.ι) (a : F.Carrier) (u : L2 F.Carrier) :
    F.applyVec i (leftMul a u) = (a : L2 M →L[ℂ] L2 M) (F.applyVec i u) :=
  congrFun (denseRange_toL2.equalizer
    ((F.applyVec i).continuous.comp (leftMul a).continuous)
    ((a : L2 M →L[ℂ] L2 M).continuous.comp (F.applyVec i).continuous)
    (funext fun z => by simp)) u

theorem adjoint_applyVec_apply (i : F.ι) (a : F.Carrier) (η : L2 M) :
    adjoint (F.applyVec i) ((a : L2 M →L[ℂ] L2 M) η) = leftMul a (adjoint (F.applyVec i) η) := by
  refine ext_inner_left ℂ fun u => ?_
  rw [adjoint_inner_right, ← adjoint_inner_left (a : L2 M →L[ℂ] L2 M),
    ← adjoint_inner_left (leftMul a), ← star_eq_adjoint (leftMul a), ← map_star,
    adjoint_inner_right, applyVec_leftMul, ← star_eq_adjoint (a : L2 M →L[ℂ] L2 M)]
  rfl

theorem sum_sq_norm_applyVec_le (t : Finset F.ι) (u : L2 F.Carrier) :
    ∑ i ∈ t, ‖F.applyVec i u‖ ^ 2 ≤ F.dim * ‖u‖ ^ 2 :=
  DenseRange.induction_on
    (p := fun u => ∑ i ∈ t, ‖F.applyVec i u‖ ^ 2 ≤ F.dim * ‖u‖ ^ 2) denseRange_toL2 u
    (isClosed_le (by fun_prop) (by fun_prop)) fun z => by
      simp only [applyVec_toL2, norm_toL2_sq]
      show _ ≤ F.dim * (F.state (star (z : L2 M →L[ℂ] L2 M) * z)).re
      rw [F.state_star_mul_self, Complex.ofReal_re, ← mul_assoc, mul_inv_cancel₀ F.dim_pos.ne',
        one_mul]
      exact (F.summable_sq_norm_apply _).sum_le_tsum t fun _ _ => sq_nonneg _

theorem hasSum_adjoint_applyVec (u : L2 F.Carrier) :
    HasSum (fun i => adjoint (F.applyVec i) (F.applyVec i u)) ((F.dim : ℂ) • u) := by
  set s : ℝ := (Real.sqrt F.dim)⁻¹
  have hs : s * s * F.dim = 1 := by
    simp only [s]
    rw [← mul_inv, Real.mul_self_sqrt F.dim_pos.le, inv_mul_cancel₀ F.dim_pos.ne']
  let L : F.ι → L2 M →L[ℂ] L2 F.Carrier := fun i => (s : ℂ) • adjoint (F.applyVec i)
  have hL : ∀ i w, adjoint (L i) w = (s : ℂ) • F.applyVec i w := fun i w => by
    simp only [L, map_smulₛₗ, adjoint_adjoint, smul_apply, Complex.conj_ofReal]
  obtain ⟨T, -, hT⟩ := Intertwiner.exists_hasSum_mul_adjoint L fun t w => by
    simp only [hL, norm_smul, mul_pow, ← Finset.mul_sum]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc s ^ 2 * ∑ i ∈ t, ‖F.applyVec i w‖ ^ 2 ≤ s ^ 2 * (F.dim * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (F.sum_sq_norm_applyVec_le t w) (sq_nonneg _)
      _ = _ := by rw [← mul_assoc, sq, hs, one_mul]
  have hsum : ∀ w, HasSum (fun i => adjoint (F.applyVec i) (F.applyVec i w))
      ((F.dim : ℂ) • T w) := fun w => by
    refine ((hT w).const_smul (F.dim : ℂ)).congr_fun fun i => ?_
    simp only [hL, L, smul_apply, map_smul, smul_smul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_comm F.dim, hs, Complex.ofReal_one,
      one_smul]
  have hT1 : ∀ w, T w = w := fun w => by
    refine congrFun (denseRange_toL2.equalizer T.continuous continuous_id (funext fun z => ?_)) w
    refine denseRange_toL2.eq_of_inner_right ℂ fun z' => ?_
    have h := (innerSL ℂ (toL2 z')).hasSum (hsum (toL2 z))
    simp only [innerSL_apply_apply, adjoint_inner_right, applyVec_toL2, inner_smul_right] at h
    simp only [Function.comp_apply, id_eq, inner_toL2]
    show _ = F.state (star (z' : L2 M →L[ℂ] L2 M) * z)
    have h2 : ∀ i, ⟪(z' : L2 M →L[ℂ] L2 M) (F.vec i), (z : L2 M →L[ℂ] L2 M) (F.vec i)⟫_ℂ =
        ⟪F.vec i, (star (z' : L2 M →L[ℂ] L2 M) * z) (F.vec i)⟫_ℂ := fun i => by
      rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
    simp only [h2] at h
    show _ = (F.dim : ℂ)⁻¹ * ∑' i, ⟪F.vec i, _⟫_ℂ
    rw [h.tsum_eq, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast F.dim_pos.ne'), one_mul]
  simpa [hT1] using hsum u

/-- The span of `M` and `M e M` in `L²(P)`. -/
noncomputable def algSpan : Submodule ℂ (L2 F.Carrier) :=
  (Submodule.span ℂ (Set.range (fun x => toL2 (F.incl x)) ∪
    Set.range fun p : M × M => toL2 (F.incl p.1 * F.proj * F.incl p.2))).topologicalClosure

theorem algSpan_eq_top : F.algSpan = ⊤ := by
  have : CompleteSpace F.algSpan :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set q := F.algSpan.starProjection
  have hinv : ∀ a : F.Carrier, ((∃ x, F.incl x = a) ∨ a = F.proj) →
      ∀ u ∈ F.algSpan, leftMul a u ∈ F.algSpan := by
    intro a ha u hu
    refine (Submodule.topologicalClosure_minimal _ (t := F.algSpan.comap (leftMul a).toLinearMap)
      (Submodule.span_le.2 ?_) ((Submodule.isClosed_topologicalClosure _).preimage
        (leftMul a).continuous)) hu
    rintro v (⟨x, rfl⟩ | ⟨⟨x, y⟩, rfl⟩)
    · refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
      rcases ha with ⟨z, rfl⟩ | rfl
      · exact Or.inl ⟨z * x, by simp⟩
      · exact Or.inr ⟨(1, x), by simp⟩
    · refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
      rcases ha with ⟨z, rfl⟩ | rfl
      · exact Or.inr ⟨(z * x, y), by simp [mul_assoc]⟩
      · refine Or.inr ⟨((N.condExp x : M), y), ?_⟩
        simp only [ContinuousLinearMap.coe_coe, leftMul_toL2, ← mul_assoc]
        rw [F.isBasicConstruction.proj_mul_ι_mul_proj]
  have hstar : ∀ a : F.Carrier, ((∃ x, F.incl x = a) ∨ a = F.proj) →
      (∃ x, F.incl x = star a) ∨ star a = F.proj := by
    rintro a (⟨x, rfl⟩ | rfl)
    · exact Or.inl ⟨star x, map_star _ _⟩
    · exact Or.inr F.isBasicConstruction.proj_star
  have hq : ∀ a : F.Carrier, ((∃ x, F.incl x = a) ∨ a = F.proj) →
      ∀ u, q (leftMul a u) = leftMul a (q u) := fun a ha u => by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hinv a ha _ (Submodule.starProjection_apply_mem _ _)) fun w hw => ?_
    rw [← map_sub, ← adjoint_inner_right, ← star_eq_adjoint, ← map_star]
    exact Submodule.starProjection_inner_eq_zero u _ (hinv _ (hstar a ha) w hw)
  have hcomm : ∀ (T : F.Carrier) (u), q (leftMul T u) = leftMul T (q u) := fun T u => by
    have hC : ∀ i j η, F.applyVec i (q (adjoint (F.applyVec j) ((T : L2 M →L[ℂ] L2 M) η))) =
        (T : L2 M →L[ℂ] L2 M) (F.applyVec i (q (adjoint (F.applyVec j) η))) := fun i j η => by
      have hgen : ∀ a : F.Carrier, ((∃ x, F.incl x = a) ∨ a = F.proj) →
          (a : L2 M →L[ℂ] L2 M) * (F.applyVec i ∘L q ∘L adjoint (F.applyVec j)) =
            (F.applyVec i ∘L q ∘L adjoint (F.applyVec j)) * (a : L2 M →L[ℂ] L2 M) := fun a ha =>
        ContinuousLinearMap.ext fun ζ => by
          simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, adjoint_applyVec_apply,
            hq a ha, applyVec_leftMul]
      have h := N.mem_basicConstruction_iff.1 T.2
        (F.applyVec i ∘L q ∘L adjoint (F.applyVec j))
        (fun x => hgen (F.incl x) (Or.inl ⟨x, rfl⟩)) (hgen F.proj (Or.inr rfl))
      exact (congrArg (fun S : L2 M →L[ℂ] L2 M => S η) h).symm
    have hW : ∀ i, F.applyVec i (q (leftMul T u)) = F.applyVec i (leftMul T (q u)) := fun i => by
      have h1 := (hasSum_adjoint_applyVec F (leftMul T u)).map (F.applyVec i ∘L q)
        (F.applyVec i ∘L q).continuous
      have h2 := (hasSum_adjoint_applyVec F u).map ((T : L2 M →L[ℂ] L2 M) ∘L F.applyVec i ∘L q)
        ((T : L2 M →L[ℂ] L2 M) ∘L F.applyVec i ∘L q).continuous
      simp only [Function.comp_def, ContinuousLinearMap.comp_apply, applyVec_leftMul, hC,
        map_smul] at h1 h2
      have h3 := h1.unique h2
      rw [applyVec_leftMul]
      exact smul_right_injective _ (Complex.ofReal_ne_zero.2 F.dim_pos.ne') h3
    have h1 := hasSum_adjoint_applyVec F (q (leftMul T u))
    simp only [hW] at h1
    exact smul_right_injective _ (Complex.ofReal_ne_zero.2 F.dim_pos.ne')
      (h1.unique (hasSum_adjoint_applyVec F _))
  refine Submodule.eq_top_iff'.2 fun v => ?_
  refine DenseRange.induction_on (p := fun v => v ∈ F.algSpan) denseRange_toL2 v
    (Submodule.isClosed_topologicalClosure _) fun z => ?_
  have hone : toL2 (1 : F.Carrier) ∈ F.algSpan :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl ⟨1, by simp⟩))
  have h := hcomm z (toL2 1)
  rw [Submodule.starProjection_eq_self_iff.2 hone, leftMul_toL2, mul_one] at h
  exact Submodule.starProjection_eq_self_iff.1 h

/-- The push-down `E(z e) e = d⁻¹ z e`. -/
theorem condExp_mul_proj_mul_proj (z : F.Carrier) :
    (F.range.condExp (z * F.proj) : F.Carrier) * F.proj = ((F.dim⁻¹ : ℝ) : ℂ) • (z * F.proj) := by
  set c : ℂ := ((F.dim⁻¹ : ℝ) : ℂ)
  let G := rightMul F.proj ∘L F.range.jonesProjection ∘L rightMul F.proj -
    c • rightMul F.proj
  suffices hG : G (toL2 z) = 0 by
    refine toL2_injective (sub_eq_zero.1 ?_)
    simpa [G, jonesProjection_toL2, map_smul] using hG
  have hker : F.algSpan ≤ LinearMap.ker G.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) G.isClosed_ker
    have hE : ∀ x, (F.range.condExp (F.incl x * F.proj) : F.Carrier) = c • F.incl x :=
      condExp_ofRange_proj_mul F.incl F.tr_incl F.isBasicConstruction F.tr_mul_proj
    rintro v (⟨x, rfl⟩ | ⟨⟨x, y⟩, rfl⟩)
    · simp [G, jonesProjection_toL2, hE]
    · have h : F.incl x * F.proj * F.incl y * F.proj =
          F.incl (x * (N.condExp y : M)) * F.proj := by
        rw [mul_assoc, mul_assoc, ← mul_assoc F.proj, F.isBasicConstruction.proj_mul_ι_mul_proj,
          map_mul, mul_assoc]
      simp [G, jonesProjection_toL2, h, hE, -map_mul]
  exact hker (F.algSpan_eq_top ▸ Submodule.mem_top)

theorem map_comp_adjoint_inclL2_mem (i : F.ι) :
    F.map i ∘L adjoint N.inclL2 ∈ N.basicConstruction := by
  refine N.mem_basicConstruction_iff_commute_rightMul.2 fun a => ContinuousLinearMap.ext fun ζ => ?_
  have h1 := congrArg (fun S : L2 M →L[ℂ] L2 N => S ζ) (N.rightMul_comp_adjoint_inclL2 a)
  have h2 := congrArg (fun S : L2 N →L[ℂ] L2 M => S (adjoint N.inclL2 ζ)) (F.comm i a)
  simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] at h1 h2 ⊢
  rw [h1, h2]

/-- The element `X i = R i V⋆` of the basic construction. -/
noncomputable def col (i : F.ι) : F.Carrier :=
  ⟨F.map i ∘L adjoint N.inclL2, F.map_comp_adjoint_inclL2_mem i⟩

theorem col_mul_proj (i : F.ι) : F.col i * F.proj = F.col i := by
  refine Subtype.ext (ContinuousLinearMap.ext fun ζ => ?_)
  show F.map i (adjoint N.inclL2 (N.jonesProjection ζ)) = F.map i (adjoint N.inclL2 ζ)
  rw [jonesProjection_eq_inclL2]
  have := congrArg (fun S : L2 N →L[ℂ] L2 N => S (adjoint N.inclL2 ζ)) N.adjoint_inclL2_comp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this ⊢
  rw [this]

theorem col_mul_star (i : F.ι) (η : L2 M) :
    ((F.col i * star (F.col i) : F.Carrier) : L2 M →L[ℂ] L2 M) η =
      F.map i (adjoint (F.map i) η) := by
  show F.map i (adjoint N.inclL2 (star (F.map i ∘L adjoint N.inclL2) η)) = _
  rw [star_eq_adjoint, adjoint_comp, adjoint_adjoint, ContinuousLinearMap.comp_apply]
  have := congrArg (fun S : L2 N →L[ℂ] L2 N => S (adjoint (F.map i) η)) N.adjoint_inclL2_comp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
  rw [this]

theorem norm_sum_map_adjoint_le (t : Finset F.ι) (η : L2 M) :
    ‖∑ i ∈ t, F.map i (adjoint (F.map i) η)‖ ≤ ‖η‖ :=
  norm_sum_adjoint_le F.map F.hasSum t η

theorem hasSum_col_mul_star :
    HasSum (fun i => toL2 (F.col i * star (F.col i))) (toL2 (1 : F.Carrier)) := by
  set c : ℝ := F.dim⁻¹
  have hkey : ∀ t : Finset F.ι,
      ‖(∑ i ∈ t, toL2 (F.col i * star (F.col i))) - toL2 (1 : F.Carrier)‖ ^ 2 =
        c * ∑' j, ‖(∑ i ∈ t, F.map i (adjoint (F.map i) (F.vec j))) - F.vec j‖ ^ 2 := by
    intro t
    rw [← map_sum, ← map_sub, norm_toL2_sq]
    show (F.state (star (((∑ i ∈ t, F.col i * star (F.col i)) - 1 : F.Carrier) :
      L2 M →L[ℂ] L2 M) * _)).re = _
    rw [F.state_star_mul_self, Complex.ofReal_re]
    congr 1
    refine tsum_congr fun j => ?_
    rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
    simp [sub_apply, ← col_mul_star]
  have hT : Tendsto (fun t : Finset F.ι => ∑' j,
      ‖(∑ i ∈ t, F.map i (adjoint (F.map i) (F.vec j))) - F.vec j‖ ^ 2) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter (Finset F.ι)))
      (f := fun t j => ‖(∑ i ∈ t, F.map i (adjoint (F.map i) (F.vec j))) - F.vec j‖ ^ 2)
      (g := fun _ => (0 : ℝ)) (F.summable.mul_left 4)
      (fun j => by simpa using ((F.hasSum (F.vec j)).sub_const (F.vec j)).norm.pow 2)
      (Eventually.of_forall fun t j => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add_left (F.norm_sum_map_adjoint_le t _) _)) 2).trans_eq ?_
        simp only [vec]; ring)
    simpa using h
  show Tendsto (fun t => ∑ i ∈ t, toL2 (F.col i * star (F.col i))) atTop _
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h := ((hT.const_mul c).congr fun t => (hkey t).symm).sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h

/-- The index of `M` in the basic construction is `d`. -/
theorem index_range : F.range.index = ENNReal.ofReal F.dim := by
  set s : ℝ := Real.sqrt F.dim
  have hs : (s : ℂ) * s = (F.dim : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt F.dim_pos.le]
  rw [F.range.index_eq_tsum_of_frame (fun i => (s : ℂ) • star (F.col i)) fun y => ?_]
  · have h := Complex.reCLM.hasSum ((innerSL ℂ (toL2 (1 : F.Carrier))).hasSum F.hasSum_col_mul_star)
    simp only [innerSL_apply_apply, inner_toL2, star_one, one_mul, tr_one,
      Complex.reCLM_apply, Complex.one_re] at h
    have h2 : ∀ i, (tr (star ((s : ℂ) • star (F.col i)) * ((s : ℂ) • star (F.col i)))).re =
        F.dim * (tr (F.col i * star (F.col i))).re := fun i => by
      simp only [star_smul, star_star, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal, hs, Complex.re_ofReal_mul]
    simp only [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg F.dim_pos.le ?_)
      (h.summable.mul_left _),
      tsum_mul_left, h.tsum_eq, mul_one]
    have h3 := tr_star_mul_self_re_nonneg (star (F.col i))
    rwa [star_star] at h3
  · have h := F.hasSum_col_mul_star.map (leftMul y) (leftMul y).continuous
    simp only [Function.comp_def, leftMul_toL2, mul_one] at h
    refine h.congr_fun fun i => ?_
    congr 1
    have hy : y * F.col i * F.proj = y * F.col i := by rw [mul_assoc, F.col_mul_proj]
    have hcol : star (F.col i) = F.proj * star (F.col i) := by
      conv_lhs => rw [← F.col_mul_proj i, star_mul, F.isBasicConstruction.proj_star]
    have hpush := F.condExp_mul_proj_mul_proj (y * F.col i)
    rw [hy] at hpush
    simp only [star_smul, star_star, Complex.star_def, Complex.conj_ofReal, mul_smul_comm,
      map_smul, SetLike.val_smul, smul_mul_assoc, smul_smul, hs]
    rw [hcol, ← mul_assoc, hpush, smul_mul_assoc, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ F.dim_pos.ne', Complex.ofReal_one, one_smul, mul_assoc, ← hcol]

end RightFrame

end Canon.Subfactor
