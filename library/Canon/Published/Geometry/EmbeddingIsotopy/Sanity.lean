import Canon.Lemmas.Links.Geometry.EmbeddingIsotopy
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Manifold.CompactIsotopy
import Canon.Published.Geometry.EmbeddingIsotopy
import Canon.Published2.AmbientIsotopy.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Tests for isotopies of embeddings

An isotopy of embeddings is a smooth family of embeddings for real times from `0` to `1`, and for
open subsets of one surface in another it is a smooth family of injective maps with injective
differentials. Ambient isotopies and compactly supported isotopies of the manifold give isotopies of
embeddings, and an isotopy can be run backwards. An isotopy that preserves the orientation at its
beginning preserves it at all times.

The plane is turned by a half turn along an isotopy, which preserves the orientation. The line is
squeezed into an interval along an isotopy. The contraction of the plane to a point is no isotopy,
and on the line no isotopy goes from the identity to the reflection. A family that ends at the cube
of the line and a family of translations with a corner in the time show that the embeddings have to
be immersions and that the family has to be smooth in the time. The complex conjugation does not
preserve the orientation.
-/

namespace Published.Geometry.EmbeddingIsotopySanity

open Function Manifold Set
open scoped ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- An isotopy of embeddings is a family of embeddings `σ t`, for real numbers `t` from `0` to `1`,
that is smooth on `[0, 1] × M`. -/
theorem isEmbeddingIsotopy_iff_family (σ : ℝ → M → N) :
    IsEmbeddingIsotopy I J (fun p : M × unitInterval => σ p.2 p.1) ↔
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) J ∞ (fun p : ℝ × M => σ p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, IsSmoothEmbedding I J ∞ (σ t) := by
  refine ⟨fun h => ⟨?_, fun t ht => h.isSmoothEmbedding ⟨t, ht⟩⟩,
    fun h => ⟨?_, fun t => h.2 t t.2⟩⟩
  · refine (h.contMDiff.comp_contMDiffOn (f := fun p : ℝ × M => (p.2, projIcc 0 1 zero_le_one p.1))
      (contMDiffOn_snd.prodMk (contMDiffOn_projIcc.comp contMDiffOn_fst fun p hp => hp.1))).congr
      fun p hp => ?_
    simp [projIcc_of_mem zero_le_one hp.1]
  · exact h.1.comp_contMDiff (f := fun p : M × unitInterval => ((p.2 : ℝ), p.1))
      ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk contMDiff_fst) fun p => ⟨p.2.2, trivial⟩

/-- An ambient isotopy moves every embedding along an isotopy of embeddings. -/
theorem isEmbeddingIsotopy_ambient [IsManifold J ∞ N] (Φ : Published2.AmbientIsotopy J N)
    {f : M → N} (hf : IsSmoothEmbedding I J ∞ f) :
    IsEmbeddingIsotopy I J fun p : M × unitInterval => Φ.stage p.2 (f p.1) :=
  (isEmbeddingIsotopy_iff_family fun t x => Φ.stage t (f x)).2
    ⟨((contMDiff_snd.comp Φ.track.contMDiff).comp
      (contMDiff_fst.prodMk (hf.contMDiff.comp contMDiff_snd))).contMDiffOn,
      fun t _ => hf.diffeomorph_comp (Φ.stage t)⟩

/-- A compactly supported isotopy `ψ` of the manifold `N` moves every embedding `f` in `N` along an
isotopy of embeddings that starts at `f`. -/
theorem isEmbeddingIsotopy_compactlySupported [IsManifold J ∞ N] {f : M → N}
    (hf : IsSmoothEmbedding I J ∞ f) {ψ : ℝ → N ≃ₘ⟮J, J⟯ N} (hψ : IsCompactlySupportedIsotopy J ψ) :
    IsEmbeddingIsotopy I J (fun p : M × unitInterval => ψ p.2 (f p.1)) ∧ ∀ x, ψ 0 (f x) = f x := by
  refine ⟨⟨hψ.1.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk
    (hf.contMDiff.comp contMDiff_fst)), fun t => hf.diffeomorph_comp (ψ t)⟩, fun x => ?_⟩
  rw [hψ.2.1]
  rfl

/-- An isotopy run backwards is an isotopy. -/
theorem isEmbeddingIsotopy_symm {σ : M × unitInterval → N} (h : IsEmbeddingIsotopy I J σ) :
    IsEmbeddingIsotopy I J fun p => σ (p.1, unitInterval.symm p.2) := by
  have h1 : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ unitInterval.symm := contMDiff_iff_comp_subtypeVal_Icc.2
    ⟨by fun_prop, contMDiff_const.sub contMDiff_subtypeVal_Icc⟩
  exact ⟨h.contMDiff.comp (contMDiff_fst.prodMk (h1.comp contMDiff_snd)),
    fun t => h.isSmoothEmbedding (unitInterval.symm t)⟩

/-- The inclusion of an open subset, at all times, is an isotopy of embeddings. -/
theorem isEmbeddingIsotopy_inclusion [IsManifold I ∞ M] (U : TopologicalSpace.Opens M) :
    IsEmbeddingIsotopy I I fun p : U × unitInterval => (p.1 : M) :=
  ⟨contMDiff_subtype_val.comp contMDiff_fst, fun _ => .of_opens U⟩

end General

section EqualDimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

/-- Between manifolds of the same dimension, such as open subsets of a surface, an isotopy of
embeddings is a smooth family of injective maps with injective differentials. -/
theorem isEmbeddingIsotopy_iff_injective (σ : M × unitInterval → N) :
    IsEmbeddingIsotopy 𝓘(ℝ, E) 𝓘(ℝ, E) σ ↔
      ContMDiff (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ σ ∧ ∀ t, Injective (fun x => σ (x, t)) ∧
        ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x => σ (x, t)) x) :=
  Links.EmbeddingIsotopy.iff_injective σ

/-- An isotopy of embeddings of an open subset `U` of a surface in an open subset `V` is a family
of maps from `U` to `V` that is smooth on `[0, 1] × U`, injective at every time and has injective
differentials. The same holds in other dimensions. -/
theorem isEmbeddingIsotopy_opens_iff (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (σ : ℝ → M → N) (hσ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, σ t x ∈ V) :
    IsEmbeddingIsotopy 𝓘(ℝ, E) 𝓘(ℝ, E)
        (fun p : U × unitInterval => (⟨σ p.2 p.1, hσ p.2 p.2.2 p.1 p.1.2⟩ : V)) ↔
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => σ p.1 p.2)
          (Icc 0 1 ×ˢ U) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) U ∧
          ∀ x ∈ U, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (σ t) x) :=
  Links.EmbeddingIsotopy.opens_iff U V σ hσ

/-- An isotopy of embeddings that preserves the orientation at the beginning preserves it at all
times. -/
theorem isOrientedEmbeddingIsotopy_iff_zero (o : Manifold.Orientation 𝓘(ℝ, E) M)
    (o' : Manifold.Orientation 𝓘(ℝ, E) N) {σ : M × unitInterval → N}
    (hσ : IsEmbeddingIsotopy 𝓘(ℝ, E) 𝓘(ℝ, E) σ) :
    IsOrientedEmbeddingIsotopy o o' σ ↔ o.Preserves o' fun x => σ (x, 0) :=
  Links.EmbeddingIsotopy.oriented_iff_zero o o' hσ

end EqualDimension

section Plane

/-- A smooth family of maps of the plane is a smooth map on the product with the interval. -/
theorem contMDiff_family {σ : ℝ → ℂ → ℂ} (h : ContDiff ℝ ∞ fun p : ℝ × ℂ => σ p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ fun p : ℂ × unitInterval => σ p.2 p.1 := by
  have h' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × ℂ => σ p.1 p.2 := by
    have := h.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
  exact h'.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk contMDiff_fst)

/-- The multiplication by a complex number other than zero has injective differentials. -/
theorem injective_mfderiv_mul {c : ℂ} (hc : c ≠ 0) (x : ℂ) :
    Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => c * z) x) := by
  have h : HasFDerivAt (𝕜 := ℝ) (fun z : ℂ => c * z) (c • ContinuousLinearMap.id ℝ ℂ) x :=
    (hasFDerivAt_id x).const_mul c
  rw [mfderiv_eq_fderiv, h.fderiv]
  exact smul_right_injective ℂ hc

/-- The plane is turned by a half turn along an isotopy of embeddings, from the identity to the
point reflection. -/
theorem isEmbeddingIsotopy_turn :
    IsEmbeddingIsotopy 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fun p : ℂ × unitInterval =>
      Complex.exp (Real.pi * p.2 * Complex.I) * p.1 := by
  refine (isEmbeddingIsotopy_iff_injective _).2 ⟨contMDiff_family
    (σ := fun t z => Complex.exp (Real.pi * t * Complex.I) * z) ?_, fun t =>
      ⟨mul_right_injective₀ (Complex.exp_ne_zero (Real.pi * t * Complex.I)),
        injective_mfderiv_mul (Complex.exp_ne_zero (Real.pi * t * Complex.I))⟩⟩
  exact (Complex.contDiff_exp.comp ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    contDiff_fst)).mul contDiff_const)).mul contDiff_snd

/-- The contraction of the plane to a point is not an isotopy of embeddings. -/
theorem not_isEmbeddingIsotopy_contraction :
    ¬ IsEmbeddingIsotopy 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fun p : ℂ × unitInterval => (1 - (p.2 : ℂ)) * p.1 :=
  fun h => zero_ne_one ((h.isSmoothEmbedding 1).isEmbedding.injective
    (a₁ := (0 : ℂ)) (a₂ := 1) (by simp))

/-- No isotopy of embeddings of the line in itself goes from the identity to the reflection. -/
theorem not_isEmbeddingIsotopy_line (σ : ℝ × unitInterval → ℝ) (h0 : ∀ x, σ (x, 0) = x)
    (h1 : ∀ x, σ (x, 1) = -x) : ¬ IsEmbeddingIsotopy 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) σ := by
  intro h
  have hc : Continuous fun t => σ (1, t) - σ (0, t) := by
    have := h.contMDiff.continuous
    fun_prop
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 0)
    ⟨1, by rw [h1, h1]; norm_num⟩ ⟨0, by rw [h0, h0]; norm_num⟩
  exact one_ne_zero ((h.isSmoothEmbedding t).isEmbedding.injective (sub_eq_zero.1 ht))

/-- The line is squeezed into an interval along an isotopy of embeddings, from the identity to the
arctangent, which is not surjective. -/
theorem isEmbeddingIsotopy_squeeze :
    IsEmbeddingIsotopy 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fun p : ℝ × unitInterval =>
      (1 - (p.2 : ℝ)) * p.1 + p.2 * Real.arctan p.1 := by
  have hd (t x : ℝ) : HasDerivAt (fun x : ℝ => (1 - t) * x + t * Real.arctan x)
      ((1 - t) * 1 + t * (1 / (1 + x ^ 2))) x :=
    ((hasDerivAt_id x).const_mul (1 - t)).add ((Real.hasDerivAt_arctan x).const_mul t)
  have hpos (t : unitInterval) (x : ℝ) :
      0 < (1 - (t : ℝ)) * 1 + (t : ℝ) * (1 / (1 + x ^ 2)) := by
    have hx : 0 < 1 / (1 + x ^ 2) := by positivity
    rcases t.2.1.eq_or_lt with h | h
    · simp [← h]
    · linarith [t.2.2, mul_pos h hx]
  refine (isEmbeddingIsotopy_iff_injective _).2 ⟨?_, fun t =>
    ⟨(strictMono_of_deriv_pos fun x => ?_).injective, fun x v w h => ?_⟩⟩
  · have ht : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × unitInterval => (p.2 : ℝ) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_snd
    exact ((contMDiff_const.sub ht).smul contMDiff_fst).add
      (ht.smul (Real.contDiff_arctan.contMDiff.comp contMDiff_fst))
  · rw [(hd t x).deriv]
    exact hpos t x
  · rw [mfderiv_eq_fderiv, (hd t x).hasFDerivAt.fderiv] at h
    exact mul_right_cancel₀ (M₀ := ℝ) (hpos t x).ne' h

/-- The family `x ^ 3 + (1 - t) x` ends at the cube: every stage is smooth and a homeomorphism onto
the line, but the last one is no immersion, so this is no isotopy of embeddings. -/
theorem not_isEmbeddingIsotopy_cube :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × unitInterval => p.1 ^ 3 + (1 - (p.2 : ℝ)) • p.1) ∧
      (∀ t : unitInterval, StrictMono fun x : ℝ => x ^ 3 + (1 - (t : ℝ)) • x) ∧
      ¬ IsEmbeddingIsotopy 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        fun p : ℝ × unitInterval => p.1 ^ 3 + (1 - (p.2 : ℝ)) • p.1 := by
  refine ⟨?_, fun t x y hxy => ?_, fun h => ?_⟩
  · exact ((contDiff_id.pow 3).contMDiff.comp contMDiff_fst).add
      ((contMDiff_const.sub (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).smul contMDiff_fst)
  · exact add_lt_add_of_lt_of_le ((Odd.strictMono_pow (by decide)) hxy)
      (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 t.2.2))
  · have h1 := (h.isSmoothEmbedding 1).isImmersion.injective_mfderiv (by simp) (0 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 3 + (1 - ((1 : unitInterval) : ℝ)) • x) 0 0 := by
      simpa using hasDerivAt_pow 3 (0 : ℝ)
    rw [mfderiv_eq_fderiv, h2.hasFDerivAt.fderiv] at h1
    have h3 : ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) 0 =
        ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) 1 := by simp
    exact zero_ne_one (α := ℝ) (h1 h3)

/-- The family `x + |t - 1 / 2|` consists of translations, but it has a corner at the time `1 / 2`
and is no isotopy of embeddings. -/
theorem not_isEmbeddingIsotopy_corner :
    (∀ t : unitInterval, IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        fun x : ℝ => x + |(t : ℝ) - 1 / 2|) ∧
      ¬ IsEmbeddingIsotopy 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        fun p : ℝ × unitInterval => p.1 + |(p.2 : ℝ) - 1 / 2| := by
  refine ⟨fun t => ?_, fun h => ?_⟩
  · let φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
      { Equiv.addRight |(t : ℝ) - 1 / 2| with
        contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
        contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
    exact IsSmoothEmbedding.id.diffeomorph_comp φ
  · have h1 : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun t : unitInterval => (0 : ℝ) + |(t : ℝ) - 1 / 2| :=
      h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have h2 := (contMDiffOn_comp_projIcc_iff.2 h1).contDiffOn.differentiableOn (by simp)
    have h3 := (h2 (0 + 1 / 2) (by norm_num)).differentiableAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
    refine not_differentiableAt_abs_zero ((h3.comp (0 : ℝ)
      (differentiableAt_id.add_const (1 / 2))).congr_of_eventuallyEq ?_)
    filter_upwards [Icc_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
    have hs' : s + 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [Function.comp_apply, id, projIcc_of_mem _ hs']
    simp

/-- The turn of the plane preserves the orientation. -/
theorem isOrientedEmbeddingIsotopy_turn (o : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))) :
    IsOrientedEmbeddingIsotopy (Orientation.ofModel 𝓘(ℝ, ℂ) o) (Orientation.ofModel 𝓘(ℝ, ℂ) o)
      fun p : ℂ × unitInterval => Complex.exp (Real.pi * p.2 * Complex.I) * p.1 := by
  refine (isOrientedEmbeddingIsotopy_iff_zero _ _ isEmbeddingIsotopy_turn).2 ?_
  have h : (fun z : ℂ => Complex.exp (Real.pi * (0 : unitInterval) * Complex.I) * z) = id := by
    funext z; simp
  exact h ▸ Orientation.Preserves.id (Orientation.ofModel 𝓘(ℝ, ℂ) o)

/-- The complex conjugation, at all times, is an isotopy of embeddings that does not preserve the
orientation. -/
theorem not_isOrientedEmbeddingIsotopy_conj
    (o : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))) :
    IsEmbeddingIsotopy 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun p : ℂ × unitInterval => starRingEnd ℂ p.1) ∧
      ¬ IsOrientedEmbeddingIsotopy (Orientation.ofModel 𝓘(ℝ, ℂ) o) (Orientation.ofModel 𝓘(ℝ, ℂ) o)
        fun p : ℂ × unitInterval => starRingEnd ℂ p.1 := by
  have hd : ∀ x, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (starRingEnd ℂ) x = (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    fun x => mfderiv_eq_fderiv.trans Complex.conjCLE.hasFDerivAt.fderiv
  refine ⟨(isEmbeddingIsotopy_iff_injective _).2 ⟨contMDiff_family (σ := fun _ => starRingEnd ℂ)
    (Complex.conjCLE.contDiff.comp contDiff_snd), fun _ =>
      ⟨(starRingEnd ℂ).injective, fun x => ?_⟩⟩, fun h => ?_⟩
  · exact (hd x).symm ▸ Complex.conjCLE.injective
  · obtain ⟨A, hA, hAo⟩ := h.preserves 0 0
    let B : ℂ ≃ₗ[ℝ] ℂ := A
    have hB : (B : ℂ →ₗ[ℝ] ℂ) = Complex.conjAe.toLinearEquiv.toLinearMap :=
      LinearMap.ext fun v => (hA v).trans (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (hd 0))
    have hmap : _root_.Orientation.map (Fin (Module.finrank ℝ ℂ)) B o = o :=
      (Orientation.reindex_finCongr_self _ _).symm.trans hAo
    have hdet := (_root_.Orientation.map_eq_iff_det_pos o B (by simp)).1 hmap
    rw [hB, Complex.det_conjAe] at hdet
    linarith

end Plane

end Published.Geometry.EmbeddingIsotopySanity
