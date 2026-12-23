import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Fields along the levels of a function on a surface

Along a closed set of regular interior points an oriented surface with a function has a vector
field which is tangent to the levels and is followed positively by any vector along which the
function increases.

## Main definitions

* `planeMap w u`: the linear map of the plane with values `w` and `u` on the two unit vectors.

## Main results

* `exists_areaForm`: positivity of pairs of vectors in an oriented plane is the sign of a
  bilinear form;
* `exists_levelField`: the field.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

/-- The linear map of the plane which sends the two unit vectors to `w` and `u`. -/
def planeMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w u : E) : ℝ × ℝ →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight w + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight u

@[simp]
theorem planeMap_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w u : E)
    (p : ℝ × ℝ) : planeMap w u p = p.1 • w + p.2 • u := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On an oriented plane the pairs of vectors in the positive order are where an alternating
non-degenerate bilinear form is positive. -/
theorem exists_areaForm (hE : finrank ℝ E = 2) (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ α : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, Injective α ∧ (∀ w, α w w = 0) ∧ ∀ w u,
      PreservesOrientation (planeMap w u).toLinearMap
        (prodOrientation realOrientation realOrientation) o ↔ 0 < α w u := by
  obtain ⟨e, he⟩ : ∃ e : E ≃ₗ[ℝ] ℝ × ℝ, PreservesOrientation e.toLinearMap o
      (prodOrientation realOrientation realOrientation) := by
    let e₀ : E ≃ₗ[ℝ] ℝ × ℝ := LinearEquiv.ofFinrankEq E (ℝ × ℝ) (by simp [hE])
    rcases preservesOrientation_or_neg (A := e₀.toLinearMap) e₀.bijective o
      (prodOrientation realOrientation realOrientation) with h | h
    · exact ⟨e₀, h⟩
    · refine ⟨e₀.trans ((LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.neg ℝ)), ?_⟩
      refine PreservesOrientation.comp h ?_
      rw [← prodOrientation_neg_right]
      refine (preservesOrientation_id _).prodMap (B := (LinearEquiv.neg ℝ).toLinearMap) ?_
      refine ((preservesOrientation_or_neg (LinearEquiv.neg ℝ).bijective (-realOrientation)
        realOrientation).resolve_right fun hn => ?_)
      have hn' := preservesOrientation_neg_iff.1 hn
      rw [preservesOrientation_self_iff_det_pos, LinearMap.det_ring] at hn'
      norm_num at hn'
  let a : E →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ ∘ₗ e.toLinearMap
  let b : E →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ ∘ₗ e.toLinearMap
  refine ⟨LinearMap.mk₂ ℝ (fun w u => a w * b u - b w * a u) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring), ?_,
    fun w => by simp [mul_comm], fun w u => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun w hw => e.injective ?_
    have h1 := DFunLike.congr_fun hw (e.symm (1, 0))
    have h2 := DFunLike.congr_fun hw (e.symm (0, 1))
    simp [a, b] at h1 h2
    rw [map_zero]
    exact Prod.ext h2 h1
  · have hdet : LinearMap.det (e.toLinearMap ∘ₗ (planeMap w u).toLinearMap) =
        a w * b u - b w * a u := by
      rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, a, b]
      ring
    rw [LinearMap.mk₂_apply, ← hdet]
    refine ⟨fun h => (preservesOrientation_self_iff_det_pos _
      (prodOrientation realOrientation realOrientation)).1 (h.comp he), fun h => he.of_comp_left ?_⟩
    exact (preservesOrientation_self_iff_det_pos _ _).2 h

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (f : M → ℝ)

/-- Along a closed set of regular interior points there is a smooth field tangent to the levels
of `f` which is followed positively by every vector along which `f` increases. -/
theorem exists_levelField [T2Space M] [SigmaCompactSpace M] (hE : finrank ℝ E = 2)
    (o : ManifoldOrientation I M) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {K : Set M}
    (hK : IsClosed K) (hint : ∀ x ∈ K, I.IsInteriorPoint x) :
    ∃ v : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞
        (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) ∧
      (∀ x, differential I 𝓘(ℝ, ℝ) f x (v x) = 0) ∧
      ∀ x ∈ K, ∀ u, 0 < differential I 𝓘(ℝ, ℝ) f x u →
        PreservesOrientation
          (planeMap (E := E) (v x) u).toLinearMap
          (prodOrientation realOrientation realOrientation) (o.orient x) := by
  choose α hαinj hαalt hα using fun x => exists_areaForm hE (o.orient x)
  let P : ∀ x : M, Set (TangentSpace I x) := fun x =>
    {w | differential I 𝓘(ℝ, ℝ) f x w = 0 ∧
      (x ∈ K → ∀ u : E, 0 < differential I 𝓘(ℝ, ℝ) f x u → 0 < α x w u)}
  have hPc : ∀ x, Convex ℝ (P x) := fun x w₁ h₁ w₂ h₂ s t hs ht hst => by
    refine ⟨?_, fun hx u hu => ?_⟩
    · show differential I 𝓘(ℝ, ℝ) f x
        (s • (show E from w₁) + t • (show E from w₂)) = 0
      rw [map_add, map_smul, map_smul, h₁.1, h₂.1, smul_zero, smul_zero, add_zero]
    · show 0 < α x (s • (show E from w₁) + t • (show E from w₂)) u
      rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      rcases hs.lt_or_eq with hs | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos hs (h₁.2 hx u hu))
          (mul_nonneg ht (h₂.2 hx u hu).le)
      · rw [zero_add] at hst
        rw [hst]
        simpa using h₂.2 hx u hu
  suffices Hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ w : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞
        (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)) U ∧
        ∀ y ∈ U, w y ∈ P y by
    obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := (⊤ : ℕ∞))
      I (F_fiber := E) (TangentSpace I : M → Type _) P hPc Hloc
    exact ⟨s, s.contMDiff, fun x => (hs x).1, fun x hx u hu => (hα x _ u).2 ((hs x).2 hx u hu)⟩
  intro x₀
  by_cases hx₀ : x₀ ∈ K
  swap
  · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx₀, fun _ => 0,
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)
        ).contMDiffOn, fun y hy => ⟨map_zero _, fun h => absurd h hy⟩⟩
  set e := extChartAt I x₀
  set h := f ∘ e.symm
  set S := e.source ∩ e ⁻¹' interior e.target
  have hSo : IsOpen S := (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) isOpen_interior
  have hx₀S : x₀ ∈ S := ⟨mem_extChartAt_source x₀,
    I.isInteriorPoint_iff.1 (hint x₀ hx₀)⟩
  have hh : ContDiffOn ℝ ∞ h (interior e.target) :=
    (hf.comp_contMDiffOn ((contMDiffOn_extChartAt_symm x₀).mono interior_subset)).contDiffOn
  have hdf : ∀ y ∈ S, ∀ b : E, differential I 𝓘(ℝ, ℝ) f y
      (tangentCoordChange I x₀ y y b) = fderiv ℝ h (e y) b := by
    intro y hy b
    have hd : HasMFDerivAt 𝓘(ℝ, E) I e.symm (e y)
        (show E →L[ℝ] E from tangentCoordChange I x₀ y y) := by
      refine ⟨continuousAt_extChartAt_symm'' (interior_subset hy.2), ?_⟩
      have h1 := hasFDerivWithinAt_tangentCoordChange (I := I) (x := x₀) (y := y)
        (z := y) ⟨hy.1, mem_extChartAt_source y⟩
      have h2 : range I ∈ 𝓝 (e y) :=
        mem_of_superset (mem_interior_iff_mem_nhds.1 hy.2) (extChartAt_target_subset_range x₀)
      show HasFDerivWithinAt (extChartAt I (e.symm (e y)) ∘ e.symm ∘
          (extChartAt 𝓘(ℝ, E) (e y)).symm) _ (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) (e y) (e y))
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        modelWithCornersSelf_coe, range_id, id_eq]
      rw [e.left_inv hy.1]
      exact (h1.hasFDerivAt h2).hasFDerivWithinAt
    have hc := mfderiv_comp (e y) ((hf.mdifferentiable (by simp)) (e.symm (e y)))
      hd.mdifferentiableAt
    rw [hd.mfderiv, mfderiv_eq_fderiv, e.left_inv hy.1] at hc
    exact (DFunLike.congr_fun hc b).symm
  let αe : E ≃ₗ[ℝ] Module.Dual ℝ E := LinearEquiv.ofBijective (α x₀)
    ⟨hαinj x₀, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 (hαinj x₀)⟩
  let L : (E →L[ℝ] ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap
    (αe.symm.toLinearMap ∘ₗ (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E)
      (F' := ℝ)).symm.toLinearMap)
  have hLα : ∀ (A : E →L[ℝ] ℝ) (u : E), α x₀ (L A) u = A u := fun A u =>
    DFunLike.congr_fun (αe.apply_symm_apply A.toLinearMap) u
  let T : ∀ y : M, E →L[ℝ] E := fun y => tangentCoordChange I x₀ y y
  have hS' : ∀ y ∈ S, y ∈ (chartAt H x₀).source := fun y hy =>
      by rw [← extChartAt_source I]; exact hy.1
  refine ⟨S ∩ {y | PreservesOrientation (T y).toLinearMap (o.orient x₀)
      (o.orient y)},
    inter_mem (hSo.mem_nhds hx₀S) (o.eventually_preserves' x₀),
    fun y => T y (L (fderiv ℝ h (e y))), ?_, fun y hy => ⟨?_, fun hyK u hu => ?_⟩⟩
  · refine ContMDiffOn.mono ?_ inter_subset_left
    refine ((trivializationAt E (TangentSpace I) x₀).contMDiffOn_section_iff hSo
      fun y hy => by simpa using hS' y hy).2 ?_
    refine ContMDiffOn.congr (f := fun y => L (fderiv ℝ h (e y))) ?_ fun y hy =>
      tangentCoordChange_symm (mem_chart_source _ y) (hS' y hy) _
    exact ((L.contDiff.comp_contDiffOn
      (hh.fderiv_of_isOpen isOpen_interior (by simp))).contMDiffOn).comp
      (contMDiffOn_extChartAt.mono hS') fun y hy => hy.2
  · show differential I 𝓘(ℝ, ℝ) f y (T y (L (fderiv ℝ h (e y)))) = 0
    rw [hdf y hy.1, ← hLα, hαalt]
  · set u' := tangentCoordChange I y x₀ y u
    have hu' : T y u' = u :=
      tangentCoordChange_symm (hS' y hy.1) (mem_chart_source _ y) u
    have hpos : 0 < α x₀ (L (fderiv ℝ h (e y))) u' := by
      rw [hLα, ← hdf y hy.1]
      rwa [← hu'] at hu
    refine (hα y _ u).1 ?_
    have h2 := ((hα x₀ _ _).2 hpos).comp hy.2
    have heq : (planeMap (T y (L (fderiv ℝ h (e y)))) u).toLinearMap =
        (T y).toLinearMap ∘ₗ (planeMap (L (fderiv ℝ h (e y))) u').toLinearMap := by
      refine LinearMap.ext fun p => ?_
      show planeMap (T y (L (fderiv ℝ h (e y)))) u p =
        T y (planeMap (L (fderiv ℝ h (e y))) u' p)
      rw [planeMap_apply, planeMap_apply, map_add, map_smul, map_smul, hu']
    exact heq.symm ▸ h2

end Canon.TQFT
