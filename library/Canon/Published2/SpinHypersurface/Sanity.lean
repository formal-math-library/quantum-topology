/-
Tests for the spin structures that hypersurfaces inherit.
-/
import Canon.Lemmas.Links2.SpinHypersurface
import Canon.Lemmas.Manifold.ImmersionSpin
import Canon.Manifold.SpinBoundary.Sanity
import Canon.Manifold.SpinStructure.Sanity
import Canon.Published2.SpinHypersurface
import Canon.Published3.Manifold.OrientedLevelSet.Sanity

/-!
# Tests for spin structures on hypersurfaces

* A continuous vector field along a hypersurface that completes the positive frames gives exactly
  one completion of the frames, for each place of the vector.
* Any two completions of the frames are homotopic, whatever the vectors and their places, so a spin
  structure of the ambient manifold has exactly one restriction; the base frames do not matter.
* On an oriented level hypersurface a vector in front of the frames is one along which the function
  increases; for a 3-dimensional level in a 4-manifold a vector behind the frames is one along which
  it decreases.
* A spin boundary carries the restriction of the spin structure.
* The frames of the unit sphere have a completion in Euclidean space, by the position vector.
* Of the two spin structures of the unit circle, the restriction of a spin structure of the plane is
  the one with the value `-1` on the loop of unit tangent vectors; the trivial one is no
  restriction.
-/

namespace Published2.SpinHypersurface.Sanity

open scoped Manifold ContDiff
open Module Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]
  {oM : Orientation I M} {oW : Orientation J W} {j : M → W}

/-- Property. A continuous vector field along a hypersurface that completes the positive frames, put
in the `k`-th place, gives exactly one completion of the frames. -/
theorem existsUnique_isFrameCompletion (hj : ContMDiff I J 1 j)
    (h : finrank ℝ E + 1 = finrank ℝ E') (k : Fin (finrank ℝ E + 1)) {ν : M → TangentBundle J W}
    (hν : Continuous ν)
    (hpos : ∀ p : OrientedFrameBundle oM, IsOrientedFrame oW (j p.1.1, fun i =>
      k.insertNth (α := fun _ => TangentBundle J W) (ν p.1.1) (fun l => tangentMap I J j (p.1.2 l))
        (Fin.cast h.symm i))) :
    ∃! F : C(OrientedFrameBundle oM, OrientedFrameBundle oW),
      IsFrameCompletion j k F ∧ ∀ p, (F p).1.2 (Fin.cast h k) = ν p.1.1 :=
  SpinHypersurface.existsUnique_isFrameCompletion hj h k hν hpos

/-- Choice of the normal vector and of its place. Any two completions of the frames are
homotopic. -/
theorem homotopic_of_isFrameCompletion {k k' : Fin (finrank ℝ E + 1)}
    {F F' : C(OrientedFrameBundle oM, OrientedFrameBundle oW)} (hF : IsFrameCompletion j k F)
    (hF' : IsFrameCompletion j k' F') : F.Homotopic F' :=
  hF.homotopic hF'

variable [ConnectedSpace M] [ConnectedSpace W] {p₀ : OrientedFrameBundle oM}
  {q₀ : OrientedFrameBundle oW}

/-- Property. When the frames of a hypersurface have a completion, every spin structure of the
ambient manifold has exactly one restriction. -/
theorem existsUnique_isRestriction {k : Fin (finrank ℝ E + 1)}
    {F : C(OrientedFrameBundle oM, OrientedFrameBundle oW)} (hF : IsFrameCompletion j k F)
    (τ : SpinStructureB oW q₀) : ∃! σ : SpinStructureB oM p₀, IsRestriction σ j τ := by
  obtain ⟨σ, hσ⟩ := exists_isRestriction hF p₀ τ
  exact ⟨σ, hσ, fun σ' h => h.unique hσ⟩

/-- Link with spin boundaries. The spin structure of a spin boundary is the restriction of the spin
structure of the bounded manifold. -/
theorem isRestriction_of_isBoundaryOf {σ : SpinStructureB oM p₀}
    {F : C(OrientedFrameBundle oM, OrientedFrameBundle oW)} {τ : SpinStructureB oW (F p₀)}
    (h : σ.IsBoundaryOf j F τ) : IsRestriction σ j τ := by
  obtain ⟨-, -, -, ⟨hd, hF, -⟩, hσ⟩ := h
  refine ⟨0, F, ⟨hd, fun p => ⟨(hF p).1, fun i => ((hF p).2.2 i).trans ?_⟩⟩,
    fun γ g g' hg hg' => ?_⟩
  · rw [← OrientedFrameBundle.totalSpaceMk_vec p i]
    rfl
  · exact (hσ g).trans (FundamentalGroup.RepresentsLoop.map_eq τ.1 (hg.map F) hg')

/-- Moving the base frames along paths carries restrictions to restrictions. -/
private theorem isRestriction_transport {p₁ : OrientedFrameBundle oM} {q₁ : OrientedFrameBundle oW}
    {σ : SpinStructureB oM p₀} {τ : SpinStructureB oW q₀} (δ : Path p₀ p₁) (ε : Path q₀ q₁)
    (h : IsRestriction σ j τ) : IsRestriction (σ.transport δ) j (τ.transport ε) := by
  obtain ⟨k, F, hF, h⟩ := h
  exact ⟨k, F, hF, fun γ g g' hg hg' => h γ _ _
    ((FundamentalGroup.representsLoop_mulEquivOfPath_iff δ.symm).2 hg)
    ((FundamentalGroup.representsLoop_mulEquivOfPath_iff ε.symm).2 hg')⟩

/-- Choice of the base frames. When the base frames are moved along paths, and the spin structures
with them, restrictions correspond to restrictions. -/
theorem isRestriction_transport_iff {p₁ : OrientedFrameBundle oM} {q₁ : OrientedFrameBundle oW}
    {σ : SpinStructureB oM p₀} {τ : SpinStructureB oW q₀} (δ : Path p₀ p₁) (ε : Path q₀ q₁) :
    IsRestriction (σ.transport δ) j (τ.transport ε) ↔ IsRestriction σ j τ := by
  refine ⟨fun h => ?_, isRestriction_transport δ ε⟩
  have h1 := isRestriction_transport δ.symm ε.symm h
  rwa [SpinStructureB.transport_symm_transport, SpinStructureB.transport_symm_transport] at h1

end General

section Level

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {X : Type*} [TopologicalSpace X] [ChartedSpace E' X] [IsManifold 𝓘(ℝ, E') ∞ X]
  {oY : Orientation 𝓘(ℝ, E) Y} {j : Y → X} {oX : Orientation 𝓘(ℝ, E') X} {f : X → ℝ} {c : ℝ}

/-- A positive basis of a tangent space of an oriented level hypersurface is completed to a positive
basis of the ambient manifold by a vector in front only if the function increases along that
vector. -/
private theorem mvfderiv_pos (h : Published3.IsOrientedLevelSet oY j oX f c)
    (hd : finrank ℝ E + 1 = finrank ℝ E') {y : Y}
    {b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) y)} (hb : b.orientation = oY.toFun y)
    {a : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace 𝓘(ℝ, E') (j y))}
    (ha : a.orientation = oX.toFun (j y))
    (hab : ∀ i : Fin (finrank ℝ E),
      a (Fin.cast hd i.succ) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') j y (b i)) :
    0 < mvfderiv 𝓘(ℝ, E') f (j y) (a (Fin.cast hd 0)) := by
  have h0 : ∀ i : Fin (finrank ℝ E), Fin.cast hd i.succ ≠ Fin.cast hd 0 := fun i h0 =>
    Fin.succ_ne_zero i (Fin.cast_injective hd h0)
  rcases lt_trichotomy (mvfderiv 𝓘(ℝ, E') f (j y) (a (Fin.cast hd 0))) 0 with hlt | heq | hgt
  · have h1 := h.orientation_iff y b (a.unitsSMul (Function.update 1 (Fin.cast hd 0) (-1))) (by
      rw [Basis.unitsSMul_apply, Function.update_self, Units.smul_def, map_smul]
      simpa using hlt) fun i => by
        rw [Basis.unitsSMul_apply, Function.update_of_ne (h0 i), Pi.one_apply, one_smul, hab]
    rw [Basis.orientation_neg_single, ha] at h1
    exact absurd (h1.1 hb).symm (Module.Ray.ne_neg_self _)
  · have h1 : (mvfderiv 𝓘(ℝ, E') f (j y)).toLinearMap = 0 := a.ext fun i => by
      refine Fin.cases (motive := fun l => mvfderiv 𝓘(ℝ, E') f (j y) (a (Fin.cast hd l)) = 0) heq
        (fun l => ?_) (Fin.cast hd.symm i)
      rw [hab, h.mvfderiv_mfderiv_eq_zero]
    exact absurd (ContinuousLinearMap.coe_injective h1) (h.isOutward y).2.1
  · exact hgt

/-- Property. The frames of an oriented level hypersurface are completed by a vector in the `k`-th
place along which the function increases if `k` is even and decreases if `k` is odd. -/
theorem neg_one_pow_mul_mvfderiv_pos (h : Published3.IsOrientedLevelSet oY j oX f c)
    {k : Fin (finrank ℝ E + 1)} {F : C(OrientedFrameBundle oY, OrientedFrameBundle oX)}
    (hF : IsFrameCompletion j k F) (hd : finrank ℝ E + 1 = finrank ℝ E')
    (p : OrientedFrameBundle oY) :
    0 < (-1 : ℝ) ^ (k : ℕ) *
      mvfderiv 𝓘(ℝ, E') f (F p).1.1 (OrientedFrameBundle.vec (F p) (Fin.cast hd k)) := by
  obtain ⟨F', ⟨_, hF'⟩, -, hv⟩ := hF.exists_zero hd
  obtain ⟨b, hb, hp⟩ := p.2
  have key : ∀ t : OrientedFrameBundle oX, t.1.1 = j p.1.1 →
      (∀ i, t.1.2 (Fin.cast hd i.succ) = tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E') j (p.1.2 i)) →
        0 < mvfderiv 𝓘(ℝ, E') f (t.1.2 (Fin.cast hd 0)).1 (t.1.2 (Fin.cast hd 0)).2 := by
    rintro ⟨⟨w, v⟩, a, ha, hv⟩ rfl ht
    rw [hv]
    refine mvfderiv_pos h hd hb ha fun i => ?_
    have h1 := ht i
    rw [hp] at h1
    exact eq_of_heq (Bundle.TotalSpace.mk.inj ((hv _).symm.trans h1)).2
  have h1 := key (F' p) (hF' p).1 (hF' p).2
  rw [hv] at h1
  simpa using h1

/-- Example. Behind the frames of an oriented 3-dimensional level hypersurface of a 4-manifold
stands a vector along which the function decreases. -/
theorem mvfderiv_neg_of_finrank_eq_three (h : Published3.IsOrientedLevelSet oY j oX f c)
    (h3 : finrank ℝ E = 3) {F : C(OrientedFrameBundle oY, OrientedFrameBundle oX)}
    (hF : IsFrameCompletion j (Fin.last _) F) (hd : finrank ℝ E + 1 = finrank ℝ E')
    (p : OrientedFrameBundle oY) :
    mvfderiv 𝓘(ℝ, E') f (F p).1.1 (OrientedFrameBundle.vec (F p) (Fin.cast hd (Fin.last _))) < 0 := by
  have h1 := neg_one_pow_mul_mvfderiv_pos h hF hd p
  have h2 : (-1 : ℝ) ^ ((Fin.last (finrank ℝ E) : Fin _) : ℕ) = -1 := by
    rw [Fin.val_last, h3]
    norm_num
  rw [h2] at h1
  linarith

end Level

section Sphere

/-- A family of vectors of Euclidean space with positive determinant is a positive frame at every
point. -/
private theorem isOrientedFrame_euclidean {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    {v : Fin m → EuclideanSpace ℝ (Fin m)}
    (hv : 0 < (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.det v) :
    IsOrientedFrame (Orientation.euclidean m)
      (x, fun i => ⟨x, v (finCongr finrank_euclideanSpace_fin i)⟩) := by
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin m) ℝ).toBasis).2
    (isUnit_iff_ne_zero.2 hv.ne')
  have h1 : ((Basis.mk hli hsp.ge).reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation =
      _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin m)) (finCongr finrank_euclideanSpace_fin.symm)
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.orientation := by
    rw [Basis.orientation_reindex]
    refine congrArg (_root_.Orientation.reindex ℝ _ _)
      ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
    rwa [Basis.coe_mk]
  have h2 : ∀ i, (Basis.mk hli hsp.ge).reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) i =
      v (finCongr finrank_euclideanSpace_fin i) := fun i => by
    rw [Basis.reindex_apply, Basis.mk_apply, finCongr_symm]
  exact ⟨_, h1, fun i => congrArg (Bundle.TotalSpace.mk x) (h2 i).symm⟩

/-- Example. In Euclidean space the frames of the unit sphere, with its standard orientation, are
completed by the position vector in front. -/
theorem exists_isFrameCompletion_sphere (n : ℕ) :
    ∃ F : C(OrientedFrameBundle (sphereOrientation n),
        OrientedFrameBundle (Orientation.euclidean (n + 1))),
      IsFrameCompletion (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) 0 F ∧
        ∀ p, (F p).1.2 (finCongr finrank_euclideanSpace_fin.symm 0) = ⟨p.1.1, p.1.1.1⟩ := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    simp
  have hν : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      (⟨x.1, x.1⟩ : TangentBundle (𝓡 (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 (n + 1))).symm.continuous.comp
      (continuous_subtype_val.prodMk continuous_subtype_val)
  obtain ⟨F, hF, -⟩ := existsUnique_isFrameCompletion (I := 𝓡 n) (J := 𝓡 (n + 1))
    (oM := sphereOrientation n) (oW := Orientation.euclidean (n + 1))
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) |>.of_le le_top) hd 0 hν
    fun p => by
      obtain ⟨b, hb, hp⟩ := p.2
      convert isOrientedFrame_euclidean p.1.1.1
        ((basis_orientation_eq_sphereOrientation_iff n _ b).1 hb) using 2
      funext i
      obtain ⟨i, rfl⟩ : ∃ i', i = Fin.cast hd i' := ⟨Fin.cast hd.symm i, rfl⟩
      refine Fin.cases ?_ (fun l => ?_) i
      · rfl
      · exact congrArg (tangentMap _ _ _) (hp l)
  exact ⟨F, hF⟩

attribute [local instance] connectedSpace_sphere

/-- The differential of the identity of the plane. -/
private theorem mvfderiv_id_plane (x : EuclideanSpace ℝ (Fin 2)) (v : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x v = v := by
  unfold mvfderiv
  rw [mfderiv_id]
  rfl

/-- Value. A spin structure of the unit circle that is the restriction of a spin structure of the
plane has the value `-1` on the loop of unit tangent vectors. -/
theorem apply_circleClass_circleTangentLoop
    {σ : SpinStructureB (sphereOrientation 1) (circleTangentLoop 1)}
    {q₀ : OrientedFrameBundle (Orientation.euclidean 2)}
    {τ : SpinStructureB (Orientation.euclidean 2) q₀}
    (h : IsRestriction σ (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      EuclideanSpace ℝ (Fin 2)) τ) :
    σ.1 (FundamentalGroup.circleClass circleTangentLoop) = -1 := by
  obtain ⟨F, hF, hv⟩ := exists_isFrameCompletion_sphere 1
  have hss := (Nat.card_eq_one_iff_unique.1
    (SpinStructureB.natCard_plane (Orientation.euclidean 2) q₀)).1
  have hinj : ∀ x : EuclideanSpace ℝ (Fin 2), Function.Injective (mvfderiv (𝓡 2)
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x) := fun x v w hvw => by
    rwa [mvfderiv_id_plane, mvfderiv_id_plane] at hvw
  rw [Subsingleton.elim τ (OrientedFrameBundle.immersionSpin (Orientation.euclidean 2) id contMDiff_id
    hinj q₀)] at h
  have : PathConnectedSpace (OrientedFrameBundle (Orientation.euclidean 2)) :=
    ⟨⟨q₀⟩, OrientedFrameBundle.joined⟩
  obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop q₀ (F.comp circleTangentLoop)
  refine (h.apply_eq hF (FundamentalGroup.representsLoop_circleClass circleTangentLoop) hg').trans ?_
  refine OrientedFrameBundle.immersionSpinHom_apply_eq_neg_one _ _ contMDiff_id hinj hg'
    fun z w hzw => ?_
  obtain ⟨c, hc, hcv⟩ := (OrientedFrameBundle.immersionDirection_eq_iff _ _ contMDiff_id hinj _ _).1 hzw
  have hfirst : ∀ z : Circle, OrientedFrameBundle.firstImage (Orientation.euclidean 2) id
      (F (circleTangentLoop z)) = (circlePoint z).1 := fun z => by
    unfold OrientedFrameBundle.firstImage
    rw [mvfderiv_id_plane]
    exact congrArg (fun t : TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2)) => t.2)
      (hv (circleTangentLoop z))
  have h1 : (circlePoint z).1 = c • (circlePoint w).1 := by
    rw [← hfirst, ← hfirst]
    exact hcv
  have h2 : c = 1 := by
    have h3 := congrArg norm h1
    rwa [norm_smul, Real.norm_of_nonneg hc.le, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
      eq_comm] at h3
  rw [h2, one_smul] at h1
  rw [← circleOfPoint_circlePoint z, Subtype.ext h1, circleOfPoint_circlePoint]

/-- Value. Of the two spin structures of the unit circle, the restriction of a spin structure of the
plane is the one with the value `-1` on the loop of unit tangent vectors. -/
theorem isRestriction_circle_plane_iff
    (σ : SpinStructureB (sphereOrientation 1) (circleTangentLoop 1))
    (q₀ : OrientedFrameBundle (Orientation.euclidean 2))
    (τ : SpinStructureB (Orientation.euclidean 2) q₀) :
    IsRestriction σ (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      EuclideanSpace ℝ (Fin 2)) τ ↔ σ.1 (FundamentalGroup.circleClass circleTangentLoop) = -1 := by
  refine ⟨apply_circleClass_circleTangentLoop, fun h => ?_⟩
  obtain ⟨F, hF, -⟩ := exists_isFrameCompletion_sphere 1
  obtain ⟨σ', hσ'⟩ := exists_isRestriction hF (circleTangentLoop 1) τ
  rwa [SpinStructureB.eq_of_apply_circleClass_eq
    (h.trans (apply_circleClass_circleTangentLoop hσ').symm)]

/-- Non-example. The circle has a spin structure that is not the restriction of a spin structure of
the plane: the trivial homomorphism. -/
theorem exists_not_isRestriction :
    ∃ σ : SpinStructureB (sphereOrientation 1) (circleTangentLoop 1), σ.1 = 1 ∧
      ∀ (q₀ : OrientedFrameBundle (Orientation.euclidean 2))
        (τ : SpinStructureB (Orientation.euclidean 2) q₀),
        ¬ IsRestriction σ (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          EuclideanSpace ℝ (Fin 2)) τ := by
  obtain ⟨σ, hσ⟩ := SpinStructureB.exists_eq_of_finrank_le_one (p₀ := circleTangentLoop 1)
    (le_of_eq finrank_euclideanSpace_fin) 1
  refine ⟨σ, hσ, fun q₀ τ h => ?_⟩
  have h1 := apply_circleClass_circleTangentLoop h
  rw [hσ] at h1
  exact absurd h1 (by decide)

end Sphere

end Published2.SpinHypersurface.Sanity
