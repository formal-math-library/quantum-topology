/-
The interior of an opened piece as the interior of its model.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Model.Barrier
import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.GluedFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient
import Canon.Trisection.Proofs.Node.OpenedPieces

/-!
# The interior of an opened piece

The opened map carries the interior of the model diffeomorphically onto the interior of an opened
piece, so minus the height becomes a positive function there, which tends to zero at the frontier,
and a barrier of the model becomes one of the piece.  Near the surface the function rises along
the radial vector of the tube.

## Main results

* `HandleCalculus.IsPieceData.exists_inverse`: the inverse of the opened map.
* `HandleCalculus.IsPieceData.exists_pieceBarrier`: the barrier of the model on the piece.
* `HandleCalculus.IsPieceData.exists_radial_rise`: the rise along the radial vector.
-/

open Set Filter Metric Topology Function
open Canon (differential IsLinearZero IsNondegenerateCriticalPoint linField)
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- The field `y ↦ A⁻¹ L (A (y - z))` of a linear field `L` of index `i` has a linear zero of that
index at `z`. -/
theorem isLinearZero_conjugate {n i : ℕ} (hi : i ≤ n) (z : EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsLinearZero (fun y => A.symm (linField i (A (y - z)))) z i := by
  let φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    ((Homeomorph.addRight (-z)).trans A.toHomeomorph).toOpenPartialHomeomorph
  have hφ : ∀ x, φ x = A (x - z) := fun x => by simp [φ, sub_eq_add_neg]
  have hφs : ∀ x, φ.symm x = A.symm x + z := fun x => by
    show A.symm x + - -z = A.symm x + z
    rw [neg_neg]
  refine ⟨hi, φ, φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_, mem_univ _, by simp [hφ], fun x _ l => ?_⟩
  · refine ContMDiff.contMDiffOn ?_
    rw [show (φ : EuclideanSpace ℝ (Fin n) → _) = fun x => A (x - z) from funext hφ]
    exact (A.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
  · refine ContMDiff.contMDiffOn ?_
    rw [show (φ.symm : EuclideanSpace ℝ (Fin n) → _) = fun x => A.symm x + z from funext hφs]
    exact (A.symm.contDiff.add contDiff_const).contMDiff
  · have hd : HasFDerivAt φ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x := by
      rw [show (φ : EuclideanSpace ℝ (Fin n) → _) = fun x => A (x - z) from funext hφ]
      exact A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
    simp only [Canon.differential, mfderiv_eq_fderiv, hd.fderiv, hφ]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => v l)
      (A.apply_symm_apply (linField i (A (x - z))))

/-- The derivative of a function on a product along a ray of the plane. -/
theorem hasDerivAt_ray {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    {G : S × EuclideanSpace ℝ (Fin 2) → ℝ} {x : S} {w : EuclideanSpace ℝ (Fin 2)}
    (hG : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G (x, w)) :
    HasDerivAt (fun t : ℝ => G (x, t • w))
      (differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G (x, w) (0, w)) 1 := by
  have hray : HasFDerivAt (fun t : ℝ => t • w)
      (ContinuousLinearMap.toSpanSingleton ℝ w) (1 : ℝ) :=
    (ContinuousLinearMap.toSpanSingleton ℝ w).hasFDerivAt
  have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 2)) (fun t : ℝ => (x, t • w)) (1 : ℝ)
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.toSpanSingleton ℝ w)) :=
    (hasMFDerivAt_const x (1 : ℝ)).prodMk hray.hasMFDerivAt
  have h1 : ((x, w) : S × EuclideanSpace ℝ (Fin 2)) = (x, (1 : ℝ) • w) := by rw [one_smul]
  rw [h1] at hG ⊢
  have h := hasMFDerivAt_iff_hasFDerivAt.1 (hG.hasMFDerivAt.comp (1 : ℝ) hγ)
  have hF : HasFDerivAt (fun t : ℝ => G (x, t • w))
      ((differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G (x, (1 : ℝ) • w)).comp
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.toSpanSingleton ℝ w)))
      1 := h
  refine hF.hasDerivAt.congr_deriv ?_
  simp

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}
  {c : Fin 3} {f : EuclideanSpace ℝ (Fin 4) → X.carrier}
  {e : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}

namespace IsPieceData

variable (hd : IsPieceData T Φ piece c f e) (h : IsDiagramTube T X Φ piece)
include hd h

/-- Inside the model the opened map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_openedMap {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ interior (Trisection.model (T.k c))) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (openedMap Φ f) q := by
  refine hd.isLocalDiffeomorphOn_openedMap h ⟨q, interior_subset hq, ?_⟩
  rintro ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, rfl⟩
  exact (((hd.mem_iff x 0 ⟨by simp, by simp⟩).2).2 rfl).2 hq

/-- **The inverse of the opened map on the interior of the piece.** -/
theorem exists_inverse : ∃ G : X.carrier → EuclideanSpace ℝ (Fin 4),
    (∀ q ∈ interior (Trisection.model (T.k c)), G (openedMap Φ f q) = q) ∧
      (∀ y ∈ interior (openedPart Φ piece c),
        G y ∈ interior (Trisection.model (T.k c)) ∧ openedMap Φ f (G y) = y) ∧
      ∀ y ∈ interior (openedPart Φ piece c), IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ G y := by
  set D := interior (Trisection.model (T.k c))
  set g := openedMap Φ f
  have hinj : InjOn g D := (hd.injOn_openedMap h).mono interior_subset
  have himg : g '' D = interior (openedPart Φ piece c) := by
    ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨q, hq, rfl⟩
      exact (hd.mem_interior_iff h (interior_subset hq)).2 hq
    · obtain ⟨q, hq, rfl⟩ := (hd.image_openedMap h).symm.subset (interior_subset hy)
      exact ⟨q, (hd.mem_interior_iff h hq).1 hy, rfl⟩
  refine ⟨invFunOn g D, fun q hq => hinj.leftInvOn_invFunOn hq, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := himg.symm.subset hy
    exact ⟨invFunOn_mem ⟨q, hq, rfl⟩, invFunOn_eq ⟨q, hq, rfl⟩⟩
  obtain ⟨q, hq, rfl⟩ := himg.symm.subset hy
  obtain ⟨Ψ, hqΨ, heq⟩ := hd.isLocalDiffeomorphAt_openedMap h hq
  have hgq : g q = Ψ.toPartialEquiv q := heq hqΨ
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (f := Ψ.symm.toPartialEquiv) ⟨Ψ.symm, hgq ▸ Ψ.map_source hqΨ, fun _ _ => rfl⟩ ?_
  rw [hgq]
  filter_upwards [(Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Ψ.open_source.inter isOpen_interior) inter_subset_left).mem_nhds
        ⟨q, ⟨hqΨ, hq⟩, rfl⟩] with z hz
  obtain ⟨p, ⟨hp, hpD⟩, rfl⟩ := hz
  show Ψ.toPartialEquiv.symm (Ψ.toPartialEquiv p) = invFunOn g D (Ψ.toPartialEquiv p)
  rw [Ψ.left_inv hp, ← heq hp, hinj.leftInvOn_invFunOn hpD]

/-- **The barrier of the model carried to the piece**, with minus the height. -/
theorem exists_pieceBarrier :
    ∃ (u B : X.carrier → ℝ) (ε : ℝ) (S : Finset X.carrier), 0 < ε ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ u (interior (openedPart Φ piece c)) ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ B (interior (openedPart Φ piece c)) ∧
      (∀ q ∈ interior (Trisection.model (T.k c)),
        u (openedMap Φ f q) = -Model.height (T.k c) q) ∧
      (∀ y ∈ interior (openedPart Φ piece c), 0 < u y) ∧
      (∀ a, 0 < a → IsClosed {y | y ∈ interior (openedPart Φ piece c) ∧ a ≤ u y}) ∧
      (∀ y ∈ interior (openedPart Φ piece c),
        differential (𝓡 4) 𝓘(ℝ, ℝ) B y = 0 → y ∈ S) ∧
      (∀ z ∈ S, z ∈ interior (openedPart Φ piece c) ∧ ε < u z ∧
        IsNondegenerateCriticalPoint (𝓡 4) B z ∧
        ∃ i, i ≤ 1 ∧ ∃ (W : Set X.carrier) (L : X.carrier → EuclideanSpace ℝ (Fin 4)),
          IsOpen W ∧ z ∈ W ∧ W ⊆ interior (openedPart Φ piece c) ∧
          ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
            (fun y => (⟨y, L y⟩ : TangentBundle (𝓡 4) X.carrier)) W ∧
          IsLinearZero L z i ∧ ∀ y ∈ W, y ≠ z → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) B y (L y)) ∧
      ∀ y ∈ interior (openedPart Φ piece c), u y ≤ ε →
        ∃ v, differential (𝓡 4) 𝓘(ℝ, ℝ) u y v < 0 ∧
          0 < differential (𝓡 4) 𝓘(ℝ, ℝ) B y v := by
  classical
  obtain ⟨b, ε, Z, hε, hb, hzero, hZ, hband⟩ := Model.exists_modelBarrier (T.k c)
  obtain ⟨G, hGl, hGr, hGd⟩ := hd.exists_inverse h
  set P := interior (openedPart Φ piece c)
  set g := openedMap Φ f
  set H := Model.height (T.k c)
  have hD : ∀ {q}, q ∈ interior (Trisection.model (T.k c)) ↔ H q < 0 := by
    intro q
    rw [Model.interior_model]
    rfl
  have hgP : ∀ {q}, H q < 0 → g q ∈ P := fun hq =>
    (hd.mem_interior_iff h (interior_subset (hD.2 hq))).2 (hD.2 hq)
  have hbd : ∀ {x}, x ∈ interior (Trisection.model (T.k c)) →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ b x := fun hx =>
    (hb.contMDiffOn).contMDiffAt (isOpen_interior.mem_nhds hx)
  have hGm : ∀ y ∈ P, MDifferentiableAt (𝓡 4) (𝓡 4) G y := fun y hy =>
    (hGd y hy).contMDiffAt.mdifferentiableAt (by simp)
  have hdB : ∀ y ∈ P, ∀ v, differential (𝓡 4) 𝓘(ℝ, ℝ) (b ∘ G) y v =
      fderiv ℝ b (G y) (mfderiv (𝓡 4) (𝓡 4) G y v) := fun y hy v => by
    show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (b ∘ G) y v = _
    rw [mfderiv_comp y ((hbd (hGr y hy).1).mdifferentiableAt (by simp)) (hGm y hy),
      mfderiv_eq_fderiv]
    rfl
  have hdu : ∀ y ∈ P, ∀ v, differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => -H (G y)) y v =
      -fderiv ℝ H (G y) (mfderiv (𝓡 4) (𝓡 4) G y v) := fun y hy v => by
    have hc : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (fun y => -H (G y)) y
        (-((fderiv ℝ H (G y)).comp (mfderiv (𝓡 4) (𝓡 4) G y))) := by
      have h1 : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) H (G y) (fderiv ℝ H (G y)) :=
        ((Model.contDiff_height _).differentiable (by simp) _).hasFDerivAt.hasMFDerivAt
      exact (h1.comp y (hGm y hy).hasMFDerivAt).neg
    show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) _ y v = _
    rw [hc.mfderiv]
    rfl
  have hsurj : ∀ y ∈ P, ∀ w, ∃ v, mfderiv (𝓡 4) (𝓡 4) G y v = w := fun y hy =>
    ((hGd y hy).mfderivToContinuousLinearEquiv (by simp)).surjective
  refine ⟨fun y => -H (G y), b ∘ G, ε, Z.image g, hε, fun y hy =>
      (((Model.contDiff_height _).contMDiff.contMDiffAt.comp y
        (hGd y hy).contMDiffAt).neg).contMDiffWithinAt,
    fun y hy => ((hbd (hGr y hy).1).comp y (hGd y hy).contMDiffAt).contMDiffWithinAt,
    fun q hq => congrArg (fun p => -H p) (hGl q hq), fun y hy => neg_pos.2 (hD.1 (hGr y hy).1),
    fun a ha => ?_,
    fun y hy h0 => ?_, fun z hz => ?_, fun y hy hu => ?_⟩
  · have hset : {y | y ∈ P ∧ a ≤ -H (G y)} =
        g '' (Trisection.model (T.k c) ∩ {q | a ≤ -H q}) := by
      ext y
      constructor
      · rintro ⟨hy, hya⟩
        exact ⟨G y, ⟨interior_subset (hGr y hy).1, hya⟩, (hGr y hy).2⟩
      · rintro ⟨q, ⟨-, hqa⟩, rfl⟩
        have hq : H q < 0 := by linarith [show a ≤ -H q from hqa]
        exact ⟨hgP hq, by rw [hGl q (hD.2 hq)]; exact hqa⟩
    rw [hset]
    exact (((Model.isCompact_model _).inter_right (isClosed_le continuous_const
      (Model.continuous_height _).neg)).image_of_continuousOn
        ((hd.continuousOn_openedMap h).mono inter_subset_left)).isClosed
  · refine Finset.mem_image.2 ⟨G y, hzero _ (hD.1 (hGr y hy).1) ?_, (hGr y hy).2⟩
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨v, hv⟩ := hsurj y hy w
    rw [← hv, ← hdB y hy v, h0]
    rfl
  · obtain ⟨q, hqZ, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hqε, hnd, i, hi, A, hA⟩ := hZ q hqZ
    have hq : H q < 0 := by linarith
    obtain ⟨Ψ, hqΨ, hΨ⟩ := hd.isLocalDiffeomorphAt_openedMap h (hD.2 hq)
    obtain ⟨U, hU, hUo, hqU⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hA)
    set N := U ∩ Ψ.source ∩ interior (Trisection.model (T.k c))
    have hNo : IsOpen N := (hUo.inter Ψ.open_source).inter isOpen_interior
    let Y : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun x =>
      A.symm (linField i (A (x - q)))
    let L : X.carrier → EuclideanSpace ℝ (Fin 4) := fun y =>
      mfderiv (𝓡 4) (𝓡 4) g (G y) (Y (G y))
    have hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
      contMDiff_vectorSpace_iff_contDiff.2 (A.symm.contDiff.comp
        ((Canon.contDiff_linField i).comp (A.contDiff.comp (contDiff_id.sub contDiff_const))))
    have hgo : IsOpen (Ψ.toPartialEquiv '' N) :=
      Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hNo fun x hx => hx.1.2
    have hgN : g '' N = Ψ.toPartialEquiv '' N := image_congr fun x hx => hΨ hx.1.2
    have huq : ε < -H (G (g q)) := by rw [hGl q (hD.2 hq)]; linarith
    refine ⟨hgP hq, huq, ?_, i, hi, g '' N, L, hgN ▸ hgo, ⟨q, ⟨⟨hqU, hqΨ⟩, hD.2 hq⟩, rfl⟩,
      ?_, ?_, ?_, ?_⟩
    · exact IsNondegenerateCriticalPoint.comp_isLocalDiffeomorphAt (hGd _ (hgP hq))
        (by rw [hGl q (hD.2 hq)]; exact hnd)
    · rintro _ ⟨x, hx, rfl⟩
      exact hgP (hD.1 hx.2)
    · have hg : ContMDiffOn (𝓡 4) (𝓡 4) ∞ g N := fun x hx =>
        (hd.isLocalDiffeomorphAt_openedMap h hx.2).contMDiffAt.contMDiffWithinAt
      rintro _ ⟨x, hx, rfl⟩
      have hGN : ∀ z ∈ g '' N, G z ∈ N := by
        rintro _ ⟨w, hw, rfl⟩
        rwa [hGl w hw.2]
      have ht := (hg.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hNo.uniqueMDiffOn).comp
        ((hY.contMDiffOn (s := univ)).comp (fun z hz => (hGd z (by
          obtain ⟨w, hw, rfl⟩ := hz
          exact hgP (hD.1 hw.2))).contMDiffAt.contMDiffWithinAt) fun z _ => mem_univ _)
        (show MapsTo _ (g '' N) (Bundle.TotalSpace.proj ⁻¹' N) from fun z hz => hGN z hz)
      refine ((ht _ ⟨x, hx, rfl⟩).congr (fun z hz => ?_) ?_)
      · obtain ⟨w, hw, rfl⟩ := hz
        simp only [comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hNo (hGN _ ⟨w, hw, rfl⟩)]
        exact Bundle.TotalSpace.ext (by rw [hGl w hw.2]) (HEq.refl _)
      · simp only [comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hNo (hGN _ ⟨x, hx, rfl⟩)]
        exact Bundle.TotalSpace.ext (by rw [hGl x hx.2]) (HEq.refl _)
    · refine (isLinearZero_conjugate (by omega) q A).map hNo ⟨⟨hqU, hqΨ⟩, hD.2 hq⟩
        (hd.isLocalDiffeomorphAt_openedMap h (hD.2 hq)) fun x hx => ?_
      show mfderiv (𝓡 4) (𝓡 4) g (G (g x)) (Y (G (g x))) = _
      rw [hGl x hx.2]
      rfl
    · rintro _ ⟨x, hx, rfl⟩ hne
      have hxP := hgP (hD.1 hx.2)
      rw [hdB _ hxP]
      show 0 < fderiv ℝ b (G (g x))
        (mfderiv (𝓡 4) (𝓡 4) G (g x) (mfderiv (𝓡 4) (𝓡 4) g (G (g x)) (Y (G (g x)))))
      rw [hGl x hx.2]
      have hid : G ∘ g =ᶠ[𝓝 x] id :=
        eventually_of_mem (isOpen_interior.mem_nhds hx.2) fun y hy => hGl y hy
      have hcomp : ∀ v, mfderiv (𝓡 4) (𝓡 4) G (g x) (mfderiv (𝓡 4) (𝓡 4) g x v) = v := fun v => by
        rw [← mfderiv_comp_apply x (hGm _ hxP)
          ((hd.isLocalDiffeomorphAt_openedMap h hx.2).contMDiffAt.mdifferentiableAt (by simp)),
          hid.mfderiv_eq, mfderiv_id]
        rfl
      exact (hU x hx.1.1 fun hxq => hne (by rw [mem_singleton_iff.1 hxq])).trans_eq
        (congrArg (fderiv ℝ b x) (hcomp _).symm)
  · obtain ⟨v, hv1, hv2⟩ := hband (G y) (by linarith [show -H (G y) ≤ ε from hu])
      (hD.1 (hGr y hy).1)
    obtain ⟨w, rfl⟩ := hsurj y hy v
    exact ⟨w, (hdu y hy w).trans_lt (neg_lt_zero.2 hv1), hv2.trans_eq (hdB y hy w).symm⟩

/-- **Near the surface the function rises along the radial vector of the tube.** -/
theorem exists_radial_rise {u : X.carrier → ℝ}
    (hu : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ u (interior (openedPart Φ piece c)))
    (hval : ∀ q ∈ interior (Trisection.model (T.k c)),
      u (openedMap Φ f q) = -Model.height (T.k c) q) :
    ∃ ρ ∈ Ioc (0 : ℝ) 1, ∀ x w, ‖w‖ < ρ → Φ (x, w) ∈ interior (openedPart Φ piece c) →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) u (Φ (x, w))
        (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) Φ (x, w) (0, w)) := by
  obtain ⟨ρ, hρ, hrad⟩ := hd.exists_height_radial h
  refine ⟨ρ, hρ, fun x w hw hP => ?_⟩
  have hw1 : ‖w‖ < 1 := hw.trans_le hρ.2
  obtain ⟨v, hv, hvw, hray⟩ := hd.openedMap_ray h x hw1 (interior_subset hP)
  have hm := hd.mem_iff x v hv
  have hgv : openedMap Φ f (e (x, v)) = Φ (x, w) := by
    simpa using hray 1 zero_le_one (by simpa using hw1)
  have hqi : e (x, v) ∈ interior (Trisection.model (T.k c)) :=
    (hd.mem_interior_iff h hm.1).1 (hgv ▸ hP)
  have hv1 : 0 < v 1 := lt_of_le_of_ne hv.2 fun h0 => (hm.2.2 h0.symm).2 hqi
  have hev : (fun t : ℝ => u (Φ (x, t • w))) =ᶠ[𝓝 1]
      fun t => -Model.height (T.k c) (e (x, t • v)) := by
    have ht : ∀ᶠ t : ℝ in 𝓝 1, 0 < t ∧ t * ‖w‖ < 1 := (eventually_gt_nhds zero_lt_one).and
      (((continuous_id.mul continuous_const).tendsto' 1 ‖w‖ (by simp)).eventually
        (eventually_lt_nhds hw1))
    filter_upwards [ht] with t ⟨ht0, ht1⟩
    have hm' := hd.mem_iff x (t • v) ⟨by rwa [norm_smul, Real.norm_of_nonneg ht0.le, hvw],
      by simpa using (mul_pos ht0 hv1).le⟩
    have hti : e (x, t • v) ∈ interior (Trisection.model (T.k c)) :=
      by_contra fun hn => (mul_pos ht0 hv1).ne' (by
        simpa using hm'.2.1 ⟨subset_closure hm'.1, hn⟩)
    rw [← hray t ht0.le ht1, hval _ hti]
  have he : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) (𝓡 4) e (x, v) :=
    (hd.isLocalDiffeomorphOn_chart ⟨(x, v), mem_univ x, hv⟩).contMDiffAt.mdifferentiableAt
      (by simp)
  have huP : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) u (Φ (x, w)) :=
    (hu.contMDiffAt (isOpen_interior.mem_nhds hP)).mdifferentiableAt (by simp)
  have hΦ : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) (𝓡 4) Φ (x, w) :=
    (h.isLocalDiffeomorph (x, w)).contMDiffAt.mdifferentiableAt (by simp)
  have hl := hasDerivAt_ray (huP.comp (x, w) hΦ)
  have hr := (hasDerivAt_ray (((Model.contDiff_height (T.k c)).contMDiff.mdifferentiableAt
    (by simp)).comp (x, v) he)).neg
  have hlr := (hr.congr_of_eventuallyEq hev).unique hl
  have hneg := ((hrad x v (hvw ▸ hw)).2 hv1).2
  have hcomp : differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) (u ∘ Φ) (x, w) (0, w) =
      differential (𝓡 4) 𝓘(ℝ, ℝ) u (Φ (x, w))
        (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) Φ (x, w) (0, w)) :=
    mfderiv_comp_apply (x, w) huP hΦ _
  rw [← hcomp, ← hlr]
  linarith

end IsPieceData

end HandleCalculus

end
