/-
Equivalence of surface-knots, and its ambient isotopies.
-/
import Canon.SurfaceKnot.Basic
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Other.Proofs.Lemmas.Analysis.AlexanderFamily
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Connect
import Canon.Other.Proofs.Lemmas.Topology.MatrixPath
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Equivalence of surface-knots

Equivalence of surface-knots is an equivalence relation, and equivalent surface-knots are ambient
isotopic: an orientation-preserving diffeomorphism of `ℝ⁴` is shrunk to its derivative at the
origin, which is joined to the identity by a path of invertible linear maps.

## Main results

* `SurfaceKnot.exists_diffeomorph_family`: an orientation-preserving diffeomorphism of `ℝ⁴` is
  the end of a smooth family of diffeomorphisms from the identity.
* `SurfaceKnot.equivalent_iff_ambientIsotopic`: equivalent surface-knots are those which are
  ambient isotopic.
* `SurfaceKnot.Equivalent.refl`, `SurfaceKnot.Equivalent.symm`, `SurfaceKnot.Equivalent.trans`,
  `SurfaceKnot.Equivalent.reverse`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace SurfaceKnot

private abbrev E := EuclideanSpace ℝ (Fin 4)

/-- The chain rule for the determinant of a derivative. -/
theorem det_fderiv_comp {f g : E → E} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : E) :
    (fderiv ℝ (f ∘ g) x).det = (fderiv ℝ f (g x)).det * (fderiv ℝ g x).det := by
  rw [fderiv_comp x (hf _) (hg _), ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]

/-- A linear map of positive determinant is joined to the identity by a smooth path of invertible
linear maps. -/
theorem exists_linearPath {A : E →L[ℝ] E} (hA : 0 < A.det) :
    ∃ γ : ℝ → E →L[ℝ] E, ContDiff ℝ ∞ γ ∧ (∀ t, IsUnit (γ t)) ∧ γ 0 = 1 ∧ γ 1 = A := by
  let φ := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℝ)
  obtain ⟨M, rfl⟩ := φ.surjective A
  have hdet : ∀ N : Matrix (Fin 4) (Fin 4) ℝ, (φ N).det = N.det := fun N => by
    rw [ContinuousLinearMap.det, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  obtain ⟨p, hp⟩ := (Canon.joinedIn_det_ne_zero_one ((hdet M).symm ▸ hA : 0 < M.det)).symm
  have hc : Continuous fun t => φ (p t) :=
    (LinearMap.continuous_of_finiteDimensional
      φ.toAlgEquiv.toLinearEquiv.toLinearMap).comp p.continuous
  have hr : range (fun t => φ (p t)) ⊆ connectedComponentIn {L : E →L[ℝ] E | IsUnit L} 1 :=
    (isPreconnected_range hc).subset_connectedComponentIn ⟨0, by simp⟩ (range_subset_iff.2 fun t =>
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hp t))).map φ)
  obtain ⟨γ, hγ, h0, h1, hO⟩ := Canon.GraphSplitting.exists_contDiff_path (x := 1) (y := φ M)
    (Units.isOpen.connectedComponentIn (x := (1 : E →L[ℝ] E))) isPreconnected_connectedComponentIn
    (hr ⟨0, by simp⟩) (hr ⟨1, by simp⟩)
  exact ⟨γ, hγ, fun t => connectedComponentIn_subset {L | IsUnit L} 1 (hO t),
    h0 0 le_rfl, h1 1 le_rfl⟩

/-- An orientation-preserving diffeomorphism of `ℝ⁴` is the end of a smooth family of
diffeomorphisms from the identity. -/
theorem exists_diffeomorph_family (h : E ≃ₘ⟮𝓡 4, 𝓡 4⟯ E) (hh : IsOrientationPreserving h) :
    ∃ ψ : ℝ → E ≃ₘ⟮𝓡 4, 𝓡 4⟯ E,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
        ψ 0 = Diffeomorph.refl (𝓡 4) E ∞ ∧ ∀ x, ψ 1 x = h x := by
  have hs : ContDiff ℝ ∞ h := contMDiff_iff_contDiff.1 h.contMDiff
  have hs' : ContDiff ℝ ∞ h.symm := contMDiff_iff_contDiff.1 h.symm.contMDiff
  obtain ⟨γ, hγ, hu, hγ0, hγ1⟩ := exists_linearPath (hh 0)
  have hi : ContDiff ℝ ∞ fun t => Ring.inverse (γ t) := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    obtain ⟨u, hu'⟩ := hu t
    have := contDiffAt_ringInverse ℝ u (n := ∞)
    rw [hu'] at this
    exact this.comp t hγ.contDiffAt
  have hl : ∀ t x, Ring.inverse (γ t) (γ t x) = x := fun t x => by
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (hu t)]; rfl
  have hr : ∀ t x, γ t (Ring.inverse (γ t) x) = x := fun t x => by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (hu t)]; rfl
  set b := h 0
  set Φ : E → E := fun x => Ring.inverse (γ 1) (h x - b) with hΦdef
  set Ψ : E → E := fun y => h.symm (γ 1 y + b) with hΨdef
  have hΦ : ContDiff ℝ ∞ Φ := (Ring.inverse (γ 1)).contDiff.comp (hs.sub contDiff_const)
  have hΨ : ContDiff ℝ ∞ Ψ := hs'.comp ((γ 1).contDiff.add contDiff_const)
  have hΦ0 : Φ 0 = 0 := by simp [hΦdef, b]
  have hΨ0 : Ψ 0 = 0 := by simp [hΨdef, b]
  have hΨΦ : Function.LeftInverse Ψ Φ := fun x => by simp [hΦdef, hΨdef, hr]
  have hΦΨ : Function.RightInverse Ψ Φ := fun y => by simp [hΦdef, hΨdef, hl]
  have hΦ1 : fderiv ℝ Φ 0 = 1 := by
    have hd : HasFDerivAt Φ (Ring.inverse (γ 1) * γ 1) 0 := by
      rw [ContinuousLinearMap.mul_def]
      refine (Ring.inverse (γ 1)).hasFDerivAt.comp 0 (HasFDerivAt.sub_const b ?_)
      rw [hγ1]
      exact (hs.differentiable (by simp) 0).hasFDerivAt
    rw [hd.fderiv, Ring.inverse_mul_cancel _ (hu 1)]
  have hΨ1 : fderiv ℝ Ψ 0 = 1 := by
    have hc := ((hΨ.differentiable (by simp) (Φ 0)).hasFDerivAt.comp 0
      (hΦ.differentiable (by simp) 0).hasFDerivAt).fderiv
    rw [show Ψ ∘ Φ = id from funext hΨΦ, fderiv_id, hΦ0, hΦ1] at hc
    exact hc.symm
  have hF : ContDiff ℝ ∞ fun p : ℝ × E => γ p.1 (Canon.alexanderFamily Φ p.1 p.2) + p.1 • b :=
    ((hγ.comp contDiff_fst).clm_apply (Canon.contDiff_alexanderFamily hΦ)).add
      (contDiff_fst.smul contDiff_const)
  have hG : ContDiff ℝ ∞ fun p : ℝ × E =>
      Canon.alexanderFamily Ψ p.1 (Ring.inverse (γ p.1) (p.2 - p.1 • b)) :=
    (Canon.contDiff_alexanderFamily hΨ).comp (contDiff_fst.prodMk
      ((hi.comp contDiff_fst).clm_apply (contDiff_snd.sub (contDiff_fst.smul contDiff_const))))
  refine ⟨fun t =>
    { toFun := fun x => γ t (Canon.alexanderFamily Φ t x) + t • b
      invFun := fun y => Canon.alexanderFamily Ψ t (Ring.inverse (γ t) (y - t • b))
      left_inv := fun x => by
        simp [hl, Canon.alexanderFamily_leftInverse hΦ hΨ hΦ0 hΨ0 hΦ1 hΨ1 hΨΦ t x]
      right_inv := fun y => by
        simp [hr, Canon.alexanderFamily_leftInverse hΨ hΦ hΨ0 hΦ0 hΨ1 hΦ1 hΦΨ t]
      contMDiff_toFun := (hF.comp (contDiff_prodMk_right t)).contMDiff
      contMDiff_invFun := (hG.comp (contDiff_prodMk_right t)).contMDiff }, ?_, ?_, fun x => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact hF
  · ext x : 1
    change γ 0 (Canon.alexanderFamily Φ 0 x) + (0 : ℝ) • b = x
    simp [hγ0, Canon.alexanderFamily_zero hΦ1]
  · have e := Canon.smul_alexanderFamily hΦ hΦ0 1 x
    simp only [one_smul] at e
    change γ 1 (Canon.alexanderFamily Φ 1 x) + (1 : ℝ) • b = h x
    rw [e, hΦdef, hr, one_smul, sub_add_cancel]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) P]
  [IsManifold (𝓡 2) ∞ P] [CompactSpace P] [T2Space P]
  {K : SurfaceKnot M} {L : SurfaceKnot N} {L' : SurfaceKnot P}

/-- Equivalent surface-knots are ambient isotopic. -/
theorem Equivalent.ambientIsotopic (hKL : K.Equivalent L) : K.AmbientIsotopic L := by
  obtain ⟨h, g, hh, hg, hhg⟩ := hKL
  obtain ⟨ψ, hψ, h0, h1⟩ := exists_diffeomorph_family h hh
  refine ⟨g, hg, inferInstance, inferInstance, ψ, hψ, h0, ?_⟩
  rw [show ⇑(ψ 1) = ⇑h from funext h1]
  exact hhg

/-- **Equivalent surface-knots are those which are ambient isotopic.** -/
theorem equivalent_iff_ambientIsotopic : K.Equivalent L ↔ K.AmbientIsotopic L := by
  refine ⟨Equivalent.ambientIsotopic, fun ⟨g, hg, _, _, ψ, hψ, h0, h1⟩ =>
    ⟨ψ 1, g, fun x => not_le.1 fun h => ?_, hg, h1⟩⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × E => ψ p.1 p.2 := by
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at hψ
  have hd : Continuous fun t => (fderiv ℝ (ψ t) x).det :=
    ContinuousLinearMap.continuous_det.comp
      (hs.fderiv (n := 0) contDiff_const (by simp)).continuous
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hd ⟨1, h⟩
    ⟨0, by rw [h0, Diffeomorph.coe_refl, fderiv_id]; simp [ContinuousLinearMap.det]⟩
  have h2 := det_fderiv_comp ((contMDiff_iff_contDiff.1 (ψ t).symm.contMDiff).differentiable
    (by simp)) ((contMDiff_iff_contDiff.1 (ψ t).contMDiff).differentiable (by simp)) x
  rw [show (fderiv ℝ (ψ t) x).det = 0 from ht, mul_zero,
    show ⇑(ψ t).symm ∘ ⇑(ψ t) = id from funext (ψ t).symm_apply_apply, fderiv_id] at h2
  simp [ContinuousLinearMap.det] at h2

/-- A surface-knot is equivalent to itself. -/
theorem Equivalent.refl (K : SurfaceKnot M) : K.Equivalent K :=
  ⟨Diffeomorph.refl _ _ _, Diffeomorph.refl _ _ _, fun x => by
    rw [Diffeomorph.coe_refl, fderiv_id]; simp [ContinuousLinearMap.det],
    Manifold.Orientation.Preserves.id _, rfl⟩

/-- Equivalence of surface-knots is symmetric. -/
theorem Equivalent.symm (hKL : K.Equivalent L) : L.Equivalent K := by
  obtain ⟨h, g, hh, hg, hhg⟩ := hKL
  refine ⟨h.symm, g.symm, fun y => ?_, hg.diffeomorph_symm, funext fun a => ?_⟩
  · have e := det_fderiv_comp ((contMDiff_iff_contDiff.1 h.contMDiff).differentiable (by simp))
      ((contMDiff_iff_contDiff.1 h.symm.contMDiff).differentiable (by simp)) y
    rw [show ⇑h ∘ ⇑h.symm = id from funext h.apply_symm_apply, fderiv_id] at e
    refine pos_of_mul_pos_right (a := (fderiv ℝ h (h.symm y)).det) ?_ (hh _).le
    rw [← e]
    simp [ContinuousLinearMap.det]
  · have := congrFun hhg (g.symm a)
    simp only [Function.comp_apply, Diffeomorph.apply_symm_apply] at this ⊢
    rw [← this, Diffeomorph.symm_apply_apply]

/-- Equivalence of surface-knots is transitive. -/
theorem Equivalent.trans (hKL : K.Equivalent L) (hLL' : L.Equivalent L') :
    K.Equivalent L' := by
  obtain ⟨h, g, hh, hg, hhg⟩ := hKL
  obtain ⟨h', g', hh', hg', hhg'⟩ := hLL'
  refine ⟨h.trans h', g.trans g', fun x => ?_, ?_, funext fun a => ?_⟩
  · rw [Diffeomorph.coe_trans,
      det_fderiv_comp ((contMDiff_iff_contDiff.1 h'.contMDiff).differentiable (by simp))
        ((contMDiff_iff_contDiff.1 h.contMDiff).differentiable (by simp))]
    exact mul_pos (hh' _) (hh _)
  · rw [Diffeomorph.coe_trans]
    exact hg'.comp hg (g'.contMDiff.mdifferentiable (by simp))
      (g.contMDiff.mdifferentiable (by simp))
  · have e1 : h (K.toFun a) = L.toFun (g a) := congrFun hhg a
    have e2 : h' (L.toFun (g a)) = L'.toFun (g' (g a)) := congrFun hhg' (g a)
    simp [e1, e2]

/-- Equivalent surface-knots have equivalent reverses. -/
theorem Equivalent.reverse (hKL : K.Equivalent L) : K.reverse.Equivalent L.reverse := by
  obtain ⟨h, g, hh, hg, hhg⟩ := hKL
  exact ⟨h, g, hh, Manifold.Orientation.preserves_neg_neg_iff.2 hg, hhg⟩

end SurfaceKnot

end
