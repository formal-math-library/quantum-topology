/-
A structure, a gauge and a fundamental domain moved by a Möbius transformation.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.Hyperbolic.CoordinateModels
import Canon.Lemmas.Hyperbolic.MoebiusDerivative
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Virtual.SurfaceMap

/-!
# Moving a structure, a gauge and a domain by a Möbius transformation

Let `B` be a matrix of `SL(2, ℂ)`.  If `g` is a gauge of a structure `S`, then
`p ↦ B g(B⁻¹ p)` is a gauge of the structure moved by `B`, which is positive for the orientations
for which `S` is; the image of a fundamental domain of `S` is one of the moved structure.

## Main results

* `VolumeConjecture.Expansion.isFundamentalDomain_moved`
* `VolumeConjecture.Expansion.isGauge_moved`
* `VolumeConjecture.Expansion.isPositive_moved`
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped MatrixGroups Manifold ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {X : Type*} [TopologicalSpace X]

/-- The volume of a moved structure. -/
theorem moved_volume (S : CompleteStructure X) (k : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    (S.moved k).volume = S.volume := by
  rw [CompleteStructure.moved, CompleteStructure.transport_volume,
    CompleteStructure.conjugate_volume]

/-- The projection of a moved structure. -/
theorem moved_proj (S : CompleteStructure X) (k : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (p : UpperHalfSpace) : (S.moved k).proj p = S.proj (k⁻¹ p) := by
  conv_lhs => rw [← IsometryEquiv.apply_inv_self k p]
  exact proj_moved_apply S k _

/-- The image of a fundamental domain is a fundamental domain of the moved structure. -/
theorem isFundamentalDomain_moved (S : CompleteStructure X)
    (k : UpperHalfSpace ≃ᵢ UpperHalfSpace) {F : Set UpperHalfSpace}
    (h : IsFundamentalDomain S.Γ F) : IsFundamentalDomain (S.moved k).Γ (k '' F) := by
  refine h.image_of_equiv k.toEquiv
    (measurePreserving_isometryEquiv k.symm).quasiMeasurePreserving
    (Subgroup.equivMapOfInjective S.Γ _ (MulAut.conj k).injective).symm.toEquiv ?_
  rintro γ q
  obtain ⟨⟨g, hg⟩, rfl⟩ := (Subgroup.equivMapOfInjective S.Γ (MulAut.conj k).toMonoidHom
    (MulAut.conj k).injective).surjective γ
  show k ((Subgroup.equivMapOfInjective S.Γ (MulAut.conj k).toMonoidHom
    (MulAut.conj k).injective).symm _ • q) = _
  rw [MulEquiv.symm_apply_apply]
  show k (g q) = k (g (k⁻¹ (k q)))
  rw [IsometryEquiv.inv_apply_self]

/-- The entries of a moved gauge at a point of positive height. -/
theorem gaugeEntries_moved (B : SL(2, ℂ)) (g : UpperHalfSpace → SL(2, ℂ)) {x : ℂ × ℝ}
    (hx : 0 < x.2) :
    gaugeEntries (fun p => B * g (moebius B⁻¹ p)) x =
      fun i j => ∑ l, B i l * gaugeEntries g (coordinateMap (moebius B⁻¹) x) l j := by
  obtain ⟨p, rfl⟩ : ∃ p, coords p = x := ⟨UpperHalfSpace.mk x.1 x.2 hx, rfl⟩
  have key : ∀ (f : UpperHalfSpace → SL(2, ℂ)) (q : UpperHalfSpace) (i j : Fin 2),
      gaugeEntries f (coords q) i j = f q i j := fun f q i j => by
    rw [gaugeEntries, dif_pos (show 0 < (coords q).2 from q.t_pos)]
    rfl
  funext i j
  simp [coordinateMap_coords, key, Matrix.mul_apply]

/-- The coordinates of a moving isometry are smooth on the half-space. -/
theorem contDiffOn_coordinateMap (k : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ContDiffOn ℝ ∞ (coordinateMap k) {x | 0 < x.2} := by
  obtain ⟨G, hG, hkG⟩ := exists_contDiffAt_isometry k
  refine ContDiffOn.congr (fun x hx => (hG x hx).contDiffWithinAt) fun x hx => ?_
  rw [coordinateMap, dif_pos (show 0 < x.2 from hx)]
  exact hkG _

/-- The moved gauge is a gauge of the moved structure. -/
theorem isGauge_moved {S : CompleteStructure X} {g : UpperHalfSpace → SL(2, ℂ)}
    (h : S.IsGauge g) (B : SL(2, ℂ)) :
    (S.moved (moebius B)).IsGauge fun p => B * g (moebius B⁻¹ p) := by
  obtain ⟨hd, he, K, hK, hB⟩ := h
  refine ⟨?_, ?_, moebius B '' K, hK.image (moebius B).continuous, ?_⟩
  · refine ContDiffOn.congr ?_ fun x hx => gaugeEntries_moved B g hx
    have hc : ContDiffOn ℝ ∞ (fun x => gaugeEntries g (coordinateMap (moebius B⁻¹) x))
        {x | 0 < x.2} :=
      hd.comp (contDiffOn_coordinateMap _) fun x hx => by
        rw [Set.mem_ofPred_eq, coordinateMap, dif_pos (show 0 < x.2 from hx)]
        exact UpperHalfSpace.t_pos _
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ContDiffOn.sum fun l _ => ?_
    exact contDiffOn_const.mul ((contDiff_apply_apply ℝ ℂ l j).comp_contDiffOn hc)
  · rintro _ ⟨γ, hγ, rfl⟩ p
    have := he γ hγ (moebius B⁻¹ p)
    rw [map_inv] at this
    show moebius (B * g (moebius B⁻¹ (moebius B (γ ((moebius B)⁻¹ p))))) =
      moebius B * γ * (moebius B)⁻¹ * moebius (B * g (moebius B⁻¹ p))
    rw [map_inv, IsometryEquiv.inv_apply_self, map_mul, this, map_mul]
    group
  · intro p hp
    obtain ⟨m, hm, hm'⟩ := hB (moebius B⁻¹ p) fun γ hγ hmem =>
      hp _ (Subgroup.mem_map_of_mem _ hγ) ⟨_, hmem, by rw [map_inv]; rfl⟩
    refine ⟨B * m, ?_, fun q hq => ?_⟩
    · rw [← moebius_image_horoball]
      exact ⟨_, hm, by rw [map_inv, IsometryEquiv.apply_inv_self]⟩
    · rw [← moebius_image_horoball] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      show (((B * m)⁻¹ * (B * g (moebius B⁻¹ (moebius B q))) : SL(2, ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
      rw [map_inv, IsometryEquiv.inv_apply_self, mul_inv_rev, mul_assoc m⁻¹, inv_mul_cancel_left]
      exact hm' q hq

/-- The map `(x, y, s) ↦ (x, y, f s)` has the derivative of `f` as Jacobian. -/
theorem exists_hasFDerivAt_det_third {f : ℝ → ℝ} {c : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : HasDerivAt f c (x 2)) :
    ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => WithLp.toLp 2 ![y 0, y 1, f (y 2)]) D x ∧
        D.det = c := by
  let P : Fin 3 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![P 0, P 1, c • P 2])
  refine ⟨D, ?_, ?_⟩
  · rw [hasFDerivWithinAt_univ.symm, hasFDerivWithinAt_piLp]
    intro i
    fin_cases i
    · exact (P 0).hasFDerivAt.hasFDerivWithinAt
    · exact (P 1).hasFDerivAt.hasFDerivWithinAt
    · exact (hf.comp_hasFDerivAt x (P 2).hasFDerivAt).hasFDerivWithinAt
  · rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, D, P]

/-- An isometry read in the coordinates `(x, y, log t)` is differentiable, and its Jacobian is
positive exactly when it is a Möbius transformation. -/
theorem hasFDerivAt_logChart_isometry (k : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun x => CoordinateModels.logChartHomeomorph.symm
        (k (CoordinateModels.logChart x))) D x ∧ D.det ≠ 0 ∧
          (0 < D.det ↔ ∃ A : SL(2, ℂ), moebius A = k) := by
  set p := CoordinateModels.logChart x with hp
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v => WithLp.toLp 2 ![v.1.re, v.1.im, v.2]
        invFun := fun y => ((y 0 : ℂ) + y 1 * Complex.I, y 2)
        map_add' := fun v w => by ext i; fin_cases i <;> simp
        map_smul' := fun c v => by ext i; fin_cases i <;> simp
        left_inv := fun v => by simp [Complex.re_add_im]
        right_inv := fun y => by ext i; fin_cases i <;> simp }
  obtain ⟨DE, hE, hEdet⟩ := exists_hasFDerivAt_det_third (x := x) (Real.hasDerivAt_exp (x 2))
  obtain ⟨DΛ, hΛ, hΛdet⟩ := exists_hasFDerivAt_det_third (x := L (coords (k p)))
    (f := Real.log) (c := (k p).t⁻¹)
    (by simpa [L] using Real.hasDerivAt_log (k p).t_pos.ne')
  have hy : ∀ y, L.symm (WithLp.toLp 2 ![y 0, y 1, Real.exp (y 2)]) =
      coords (CoordinateModels.logChart y) := fun y => by
    simp [L, CoordinateModels.logChart, coords]
  set Dφ := fderiv ℝ (coordinateMap k) (coords p)
  have hφ : HasFDerivAt (coordinateMap k) Dφ
      (L.symm (WithLp.toLp 2 ![x 0, x 1, Real.exp (x 2)])) := by
    rw [hy]
    exact (differentiableAt_coordinateMap k p).hasFDerivAt
  have h2 := (L.hasFDerivAt.comp _ (hφ.comp _ L.symm.hasFDerivAt)).comp x hE
  refine ⟨DΛ.comp ((L.toContinuousLinearMap.comp (Dφ.comp L.symm.toContinuousLinearMap)).comp DE),
    (HasFDerivAt.comp x (g := fun y : EuclideanSpace ℝ (Fin 3) =>
      WithLp.toLp 2 ![y 0, y 1, Real.log (y 2)]) ?_ h2).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_), ?_⟩
  · simp only [Function.comp_apply, hy, coordinateMap_coords]
    exact hΛ
  · simp only [Function.comp_apply, hy, coordinateMap_coords]
    have hs : ∀ q, CoordinateModels.logChartHomeomorph.symm q =
        WithLp.toLp 2 ![q.z.re, q.z.im, Real.log q.t] := fun q => rfl
    rw [hs]
    ext i
    fin_cases i <;> simp [L]
  · have hc : LinearMap.det
        ((L.toContinuousLinearMap.comp (Dφ.comp L.symm.toContinuousLinearMap) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] _) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = Dφ.det :=
      LinearMap.det_conj (Dφ : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) L.toLinearEquiv
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      at hEdet hΛdet hc ⊢
    rw [hEdet, hΛdet, hc, mem_range_moebius_iff_det_fderiv_pos k p]
    refine ⟨mul_ne_zero (inv_ne_zero (UpperHalfSpace.t_pos _).ne')
      (mul_ne_zero (det_fderiv_coordinateMap_ne_zero k p) (Real.exp_ne_zero _)), ?_⟩
    rw [mul_pos_iff_of_pos_left (inv_pos.2 (UpperHalfSpace.t_pos _)),
      mul_pos_iff_of_pos_right (Real.exp_pos _)]

/-- A structure moved by a Möbius transformation is positive for the orientations for which the
structure is. -/
theorem isPositive_moved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {S : CompleteStructure M}
    {o : Manifold.Orientation I M} (h : S.IsPositive o) (B : SL(2, ℂ)) :
    (S.moved (moebius B)).IsPositive o := by
  have hf : (fun x => (S.moved (moebius B)).proj (CoordinateModels.logChart x)) =
      (fun x => S.proj (CoordinateModels.logChart x)) ∘ fun x =>
        CoordinateModels.logChartHomeomorph.symm
          (moebius B⁻¹ (CoordinateModels.logChart x)) := by
    funext x
    rw [moved_proj, map_inv, Function.comp_apply]
    exact congrArg S.proj (CoordinateModels.logChartHomeomorph.apply_symm_apply _).symm
  show (Manifold.Orientation.euclidean 3).Preserves o
    fun x => (S.moved (moebius B)).proj (CoordinateModels.logChart x)
  rw [hf]
  intro x
  obtain ⟨D, hD, -, hiff⟩ := hasFDerivAt_logChart_isometry (moebius B⁻¹) x
  have hDdet := hiff.2 ⟨B⁻¹, rfl⟩
  refine (h _).comp ?_ (Virtual.mdifferentiableAt_of_preservesAt (h _))
    hD.differentiableAt.mdifferentiableAt
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, hD.fderiv]
  exact lt_of_lt_of_eq hDdet
    (Manifold.Orientation.basisFun_det_apply_single
      (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)).symm

end VolumeConjecture.Expansion

end
