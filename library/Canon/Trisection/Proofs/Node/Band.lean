/-
The band above the level of the cut of a diagram.
-/
import Canon.Trisection.Proofs.Node.FaceChart
import Canon.Trisection.Proofs.Node.FieldData
import Canon.Trisection.Proofs.Node.LevelCopy
import Canon.Trisection.Proofs.Node.LevelFunction
import Canon.Trisection.Proofs.Node.LocalFields
import Canon.Trisection.Proofs.Node.Piece
import Canon.Trisection.Proofs.Node.Radial

/-!
# The band above the level

Just above the level of the cut one vector rises the cut and, inside the second or third piece, its
depth, and along the face the field of the face rises the cut.

## Main results

* `HandleCalculus.IsPieceData.exists_depth_extension`: the depth past the frontier off the surface.
* `HandleCalculus.exists_radial_cut`: the cut rises radially below the axis.
* `HandleCalculus.IsFaceMap.rate_surface_pos`: the field of the face rises the cut at the surface.
* `HandleCalculus.exists_band`: barriers and a band.
-/

open Set Filter Metric Topology Function
open Canon (IsLinearZero IsNondegenerateCriticalPoint differential)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}

/-- Off the surface, and in the first piece everywhere, minus the depth continues past the
frontier of a piece as a regular equation of the piece. -/
theorem IsPieceData.exists_depth_extension {d : Fin 3}
    {f : EuclideanSpace ℝ (Fin 4) → X.carrier}
    {e : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)}
    (hd : IsPieceData T Φ piece d f e) (h : IsDiagramTube T X Φ piece) {u : X.carrier → ℝ}
    (hval : ∀ q ∈ interior (Trisection.model (T.k d)),
      u (openedMap Φ f q) = -Model.height (T.k d) q) {x : X.carrier}
    (hx : x ∈ openedPart Φ piece d) (hxd : d = 0 ∨ x ∉ Φ '' (univ ×ˢ {0})) :
    ∃ (O : Set X.carrier) (σ : X.carrier → ℝ), IsOpen O ∧ x ∈ O ∧
      ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ σ O ∧ (∀ z ∈ O, z ∈ openedPart Φ piece d ↔ σ z ≤ 0) ∧
      (∀ z ∈ O, z ∈ interior (openedPart Φ piece d) ↔ σ z < 0) ∧
      (∀ z ∈ O, σ z = 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) σ z ≠ 0) ∧
      ∀ z ∈ O, z ∈ interior (openedPart Φ piece d) → σ =ᶠ[𝓝 z] fun y => -u y := by
  obtain ⟨q, hq, rfl⟩ := (hd.image_openedMap h).symm.subset hx
  obtain ⟨G, hG, hFG⟩ : ∃ G, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ G q ∧
      openedMap Φ f =ᶠ[𝓝[Trisection.model (T.k d)] q] G := by
    rcases hxd with rfl | hxd
    · exact hd.exists_localDiffeomorph h hq
    · refine ⟨openedMap Φ f, hd.isLocalDiffeomorphOn_openedMap h ⟨q, hq, ?_⟩, EventuallyEq.rfl⟩
      rintro ⟨⟨y, w⟩, ⟨-, rfl : w = 0⟩, rfl⟩
      refine hxd ⟨(y, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      rw [openedMap, hd.apply_axis, tubeBend_core _ h.isOpenEmbedding.injective]
  obtain ⟨O, σ, hO, hxO, hσ, hmem, hint, heval, hne⟩ :=
    exists_local_height (hd.continuousOn_openedMap h) (hd.injOn_openedMap h) hq hG hFG
  rw [hd.image_openedMap h] at hmem hint
  refine ⟨O, σ, hO, hxO, hσ, hmem, hint, hne, fun z hz hzi => ?_⟩
  filter_upwards [hO.mem_nhds hz, isOpen_interior.mem_nhds hzi] with y hyO hyi
  obtain ⟨p, hp, rfl⟩ := (hd.image_openedMap h).symm.subset (interior_subset hyi)
  rw [heval p hp hyO, hval p ((hd.mem_interior_iff h hp).1 hyi), neg_neg]

variable {τ : X.carrier → ℝ}

/-- On the horizontal plane of the tube the cut vanishes. -/
theorem cut_apply_horizontal (h : IsDiagramTube T X Φ piece) (hτ : Continuous τ)
    (hle : ∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0) (x : T.surface.carrier)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ < 1) (hw1 : w 1 = 0) : τ (Φ (x, w)) = 0 := by
  refine le_antisymm ((hle _).2 ((h.mem_openedPart_zero_iff x hw.le).2 hw1.ge)) (not_lt.1 ?_)
  intro hneg
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      τ (Φ (x, w - t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) < 0 ∧
        ‖w - t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ < 1 := by
    refine nhdsWithin_le_nhds (Filter.Eventually.and ?_ ?_)
    · exact ((hτ.comp (h.isOpenEmbedding.continuous.comp (continuous_const.prodMk
        (continuous_const.sub (continuous_id.smul continuous_const))))).tendsto' 0 _
          (by simp)).eventually (eventually_lt_nhds hneg)
    · exact ((continuous_const.sub (continuous_id.smul continuous_const)).norm.tendsto' 0 _
        (by simp)).eventually (eventually_lt_nhds hw)
  obtain ⟨t, ⟨ht, htn⟩, ht0⟩ := (hev.and eventually_mem_nhdsWithin).exists
  have := (h.mem_openedPart_zero_iff x htn.le).1 ((hle _).1 ht.le)
  simp [hw1] at this
  linarith [show (0 : ℝ) < t from ht0]

/-- The cut rises radially below the axis of the tube. -/
theorem exists_radial_cut (h : IsDiagramTube T X Φ piece) (hτ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ)
    (hle : ∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0)
    (hreg : ∀ y, τ y = 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) τ y ≠ 0) :
    ∃ ρ ∈ Ioc (0 : ℝ) 1, ∀ x w, ‖w‖ < ρ → w 1 < 0 →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ (Φ (x, w))
        (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) Φ (x, w) (0, w)) := by
  have := h.compactSpace_surface
  set flip : T.surface.carrier × EuclideanSpace ℝ (Fin 2) →
      T.surface.carrier × EuclideanSpace ℝ (Fin 2) := fun q => (q.1, -q.2)
  have hflip : ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ flip :=
    contMDiff_fst.prodMk ((contDiff_neg.contMDiff).comp contMDiff_snd)
  set g : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → ℝ := τ ∘ Φ
  have hg : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ g := hτ.comp h.isLocalDiffeomorph.contMDiff
  set G : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → ℝ := fun q => -g (flip q)
  have hG : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ G := (hg.comp hflip).neg
  obtain ⟨ρ, hρ, hr⟩ := exists_radial_neg (G := G) (fun y => hG.contMDiffAt)
    (fun x w hw hw1 => by
      show -τ (Φ (x, -w)) = 0
      rw [cut_apply_horizontal h hτ.continuous hle x (by rwa [norm_neg]) (by simp [hw1]), neg_zero])
    (fun x w hw hw1 => neg_nonpos.2 (le_of_lt (not_le.1 fun hle' => by
      have := (h.mem_openedPart_zero_iff x (w := -w) (by rw [norm_neg]; exact hw.le)).1
        ((hle _).1 hle')
      simp at this
      linarith)))
    fun y hy => by
      refine hreg (Φ (y, 0)) (cut_apply_horizontal h hτ.continuous hle y (by simp) (by simp))
        (ContinuousLinearMap.ext fun v => ?_)
      have hgd : mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) g (y, 0) = 0 := by
        have h1 := mfderiv_comp (y, (0 : EuclideanSpace ℝ (Fin 2)))
          (hG.neg.mdifferentiableAt (by simp)) (hflip.mdifferentiableAt (by simp))
        rw [show (fun q => -G q) ∘ flip = g by ext q; simp [G, flip]] at h1
        have h2 : flip (y, (0 : EuclideanSpace ℝ (Fin 2))) = (y, 0) := by simp [flip]
        rw [h1, h2, show (fun q => -G q) = -G from rfl, mfderiv_neg, hy, neg_zero]
        exact ContinuousLinearMap.zero_comp _
      obtain ⟨a, ha⟩ := ((h.isLocalDiffeomorph (y, 0)).mfderivToContinuousLinearEquiv
        (by simp)).surjective v
      replace ha : mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) Φ (y, 0) a = v := ha
      have h3 := DFunLike.congr_fun (mfderiv_comp (y, (0 : EuclideanSpace ℝ (Fin 2)))
        (hτ.mdifferentiableAt (by simp)) ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))) a
      rw [show τ ∘ Φ = g from rfl, hgd, ContinuousLinearMap.comp_apply, ha] at h3
      exact h3.symm
  refine ⟨ρ, hρ, fun x w hw hw1 => ?_⟩
  have hn := ((hr x (-w) (by rwa [norm_neg])).2 (by simpa using hw1)).2
  have h1 : HasDerivAt (fun t : ℝ => G (x, t • -w))
      (differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) G (x, -w) (0, -w)) 1 :=
    hasDerivAt_ray (hG.mdifferentiableAt (by simp))
  have h2 : HasDerivAt (fun t : ℝ => G (x, t • -w))
      (-differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) g (x, w) (0, w)) 1 := by
    have := (hasDerivAt_ray (hg.mdifferentiableAt (by simp) (x := (x, w)))).neg
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [G, flip]
  rw [h1.unique h2, neg_lt_zero] at hn
  refine lt_of_lt_of_eq hn ?_
  exact DFunLike.congr_fun (mfderiv_comp (x, w) (hτ.mdifferentiableAt (by simp))
    ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))) _

variable {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) →
    (PieceSplitting.boundary (T.k 1)).carrier}
  {A U : Set (PieceSplitting.boundary (T.k 1)).carrier}
  {J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier}
  {ψ : (PieceSplitting.boundary (T.k 1)).carrier → ℝ}
  {V : (PieceSplitting.boundary (T.k 1)).carrier → EuclideanSpace ℝ (Fin 3)}
  {φ : ℝ → (PieceSplitting.boundary (T.k 1)).carrier → (PieceSplitting.boundary (T.k 1)).carrier}
  {p : Fin T.genus → (PieceSplitting.boundary (T.k 1)).carrier}

/-- The differential of a map of the tube along an axis of the plane. -/
theorem mfderiv_comp_axis {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {F : S × EuclideanSpace ℝ (Fin 2) → N} {x : S}
    (hF : ContMDiffAt ((𝓡 2).prod (𝓡 2)) I ∞ F (x, 0))
    (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (a : EuclideanSpace ℝ (Fin 2))
    (b : EuclideanSpace ℝ (Fin 1)) :
    mfderiv ((𝓡 2).prod (𝓡 1)) I
      (F ∘ Prod.map id fun w : EuclideanSpace ℝ (Fin 1) => L (shrink 1 w)) (x, 0) (a, b) =
      mfderiv ((𝓡 2).prod (𝓡 2)) I F (x, 0) (a, L b) := by
  have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) => L (shrink 1 w)) L 0 :=
    (L.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 1)) hasFDerivAt_shrink_zero).congr_fderiv
      (by simp)
  have h0 : Prod.map id (fun w : EuclideanSpace ℝ (Fin 1) => L (shrink 1 w))
      (x, (0 : EuclideanSpace ℝ (Fin 1))) = (x, (0 : EuclideanSpace ℝ (Fin 2))) := by
    simp [shrink]
  rw [mfderiv_comp_of_eq (hF.mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMap hd.hasMFDerivAt.mdifferentiableAt) h0,
    mfderiv_prodMap mdifferentiableAt_id hd.hasMFDerivAt.mdifferentiableAt,
    hd.hasMFDerivAt.mfderiv, mfderiv_id]
  rw [h0]
  rfl

/-- A function of the tube vanishing on an axis has no rate along it. -/
theorem differential_comp_axis {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g : S × EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {x : S}
    (hg : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) g (x, 0))
    (hz : ∀ z v, ‖v‖ < 1 → g (z, L v) = 0) (a : EuclideanSpace ℝ (Fin 2))
    (b : EuclideanSpace ℝ (Fin 1)) :
    differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) g (x, 0) (a, L b) = 0 := by
  have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) => L (shrink 1 w)) L 0 :=
    (L.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 1)) hasFDerivAt_shrink_zero).congr_fderiv
      (by simp)
  have h0 : Prod.map id (fun w : EuclideanSpace ℝ (Fin 1) => L (shrink 1 w))
      (x, (0 : EuclideanSpace ℝ (Fin 1))) = (x, (0 : EuclideanSpace ℝ (Fin 2))) := by
    simp [shrink]
  have hm : MDifferentiableAt ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2))
      (Prod.map (id : S → S) fun w : EuclideanSpace ℝ (Fin 1) => L (shrink 1 w)) (x, 0) :=
    mdifferentiableAt_id.prodMap hd.hasMFDerivAt.mdifferentiableAt
  have h1 := mfderiv_comp_of_eq hg hm h0
  rw [show g ∘ Prod.map id (fun w : EuclideanSpace ℝ (Fin 1) => L (shrink 1 w)) = fun _ => (0 : ℝ)
    from funext fun q => hz q.1 _ (norm_shrink_lt one_pos q.2), mfderiv_const,
    mfderiv_prodMap mdifferentiableAt_id hd.hasMFDerivAt.mdifferentiableAt,
    hd.hasMFDerivAt.mfderiv, mfderiv_id] at h1
  rw [h0] at h1
  exact (DFunLike.congr_fun h1 (a, b)).symm

/-- At the surface the differential of the cut in the tube is a negative multiple of the second
coordinate of the plane. -/
theorem exists_cut_slope (h : IsDiagramTube T X Φ piece) (hτ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ)
    (hle : ∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0)
    (hreg : ∀ y, τ y = 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) τ y ≠ 0) (x : T.surface.carrier) :
    ∃ s < 0, ∀ v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      differential (𝓡 4) 𝓘(ℝ, ℝ) τ (Φ (x, 0))
        (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) Φ (x, 0) v) = v.2 1 * s := by
  set g : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → ℝ := τ ∘ Φ
  have hg : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ g := hτ.comp h.isLocalDiffeomorph.contMDiff
  set D : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    differential ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) g (x, 0) with hD
  -- the tangents of the horizontal plane lie in the level
  have hplane : ∀ (a w : EuclideanSpace ℝ (Fin 2)), w 1 = 0 → D (a, w) = 0 := fun a w hw => by
    obtain ⟨b, rfl⟩ : ∃ b : EuclideanSpace ℝ (Fin 1), horizontal b = w :=
      ⟨!₂[w 0], by ext i; fin_cases i <;> simp [horizontal_apply, hw]⟩
    exact differential_comp_axis (g := g) (L := horizontal) (x := x)
      (hg.mdifferentiableAt (by simp)) (fun z v hv => cut_apply_horizontal h hτ.continuous hle z
        (by simpa [horizontal_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two] using hv)
        (by simp [horizontal_apply])) a b
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hsplit : ∀ (a w : EuclideanSpace ℝ (Fin 2)), D (a, w) = w 1 * D (0, e₁) := fun a w => by
    have : ((a, w) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =
        (a, w 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) + w 1 • (0, e₁) := by
      refine Prod.ext (by simp) ?_
      ext i
      fin_cases i <;> simp [e₁]
    rw [this, map_add, map_smul, hplane _ _ (by simp), zero_add, smul_eq_mul]
  have hchain : ∀ v, D v = differential (𝓡 4) 𝓘(ℝ, ℝ) τ (Φ (x, 0))
      (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) Φ (x, 0) v) := fun v =>
    DFunLike.congr_fun (mfderiv_comp (x, (0 : EuclideanSpace ℝ (Fin 2)))
      (hτ.mdifferentiableAt (by simp)) ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))) v
  have hτ0 : τ (Φ (x, 0)) = 0 := cut_apply_horizontal h hτ.continuous hle x (by simp) (by simp)
  have hne : D (0, e₁) ≠ 0 := fun h0 => hreg _ hτ0 (ContinuousLinearMap.ext fun v => by
    obtain ⟨a', ha'⟩ := ((h.isLocalDiffeomorph (x, 0)).mfderivToContinuousLinearEquiv
      (by simp)).surjective v
    replace ha' : mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) Φ (x, 0) a' = v := ha'
    subst ha'
    exact (hchain a').symm.trans ((hsplit a'.1 a'.2).trans (mul_eq_zero_of_right _ h0)))
  have hneg : D (0, e₁) < 0 := lt_of_le_of_ne (by
    have := differential_apply_nonneg (g := fun q => -g q) (x := x) (v := e₁)
      (hg.neg.mdifferentiableAt (by simp)) (by simp [g, hτ0]) (by
        filter_upwards [eventually_mem_nhdsWithin,
          nhdsWithin_le_nhds (eventually_lt_nhds one_pos)] with t (ht : 0 < t) ht1
        refine neg_nonneg.2 ((hle _).2 ((h.mem_openedPart_zero_iff x ?_).2 ?_))
        · simpa [e₁, norm_smul, abs_of_pos ht] using ht1.le
        · simp [e₁, ht.le])
    rw [differential, show (fun q => -g q) = -g from rfl, mfderiv_neg] at this
    exact neg_nonneg.1 this) hne
  exact ⟨D (0, e₁), hneg, fun v => by rw [← hchain, ← hsplit v.1 v.2]⟩

/-- The field of the face rises the cut at the surface. -/
theorem IsFaceMap.rate_surface_pos (hJ : IsFaceMap T Φ piece c A U J)
    (h : IsDiagramTube T X Φ piece) (hV : IsFaceField T c A ψ V φ p)
    (hτ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ) (hle : ∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0)
    (hreg : ∀ y, τ y = 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) τ y ≠ 0) (x : T.surface.carrier) :
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ (J (c (x, 0)))
      (mfderiv (𝓡 3) (𝓡 4) J (c (x, 0)) (V (c (x, 0)))) := by
  obtain ⟨⟨a, b⟩, hu⟩ := ((hJ.isLocalDiffeomorph (x, 0)).mfderivToContinuousLinearEquiv
    (by simp)).surjective (V (c (x, 0)))
  replace hu : mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) c (x, 0) (a, b) = V (c (x, 0)) := hu
  have hb : b 0 < 0 := hV.inward x (a, b) hu
  obtain ⟨s, hs, hslope⟩ := exists_cut_slope h hτ hle hreg x
  -- the field in the tube
  have hval : mfderiv (𝓡 3) (𝓡 4) J (c (x, 0)) (V (c (x, 0))) =
      mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡 4) Φ (x, 0) (a, vertical b) := by
    have hj : MDifferentiableAt (𝓡 3) (𝓡 4) J (c (x, 0)) :=
      (hJ.contMDiffOn.contMDiffAt (hJ.isOpen.mem_nhds (hJ.range_subset ⟨_, rfl⟩))).mdifferentiableAt
        (by simp)
    have h1 := mfderiv_comp (x, (0 : EuclideanSpace ℝ (Fin 1))) hj
      ((hJ.isLocalDiffeomorph _).mdifferentiableAt (by simp))
    rw [show J ∘ c = Φ ∘ Prod.map id fun w => vertical (shrink 1 w) from
      funext fun q => hJ.apply_surface q.1 q.2] at h1
    rw [← hu]
    exact (DFunLike.congr_fun h1 (a, b)).symm.trans
      (mfderiv_comp_axis (h.isLocalDiffeomorph _).contMDiffAt vertical a b)
  have hJ0 : J (c (x, 0)) = Φ (x, 0) := by
    rw [hJ.apply_surface]
    simp [shrink]
  rw [hval, hJ0, hslope]
  exact mul_pos_of_neg_of_neg (by simpa [vertical_apply] using hb) hs

/-- **Barriers and a band.** -/
theorem exists_band (hJ : IsFaceMap T Φ piece c A U J) (h : IsDiagramTube T X Φ piece)
    (hV : IsFaceField T c A ψ V φ p) (hτ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ)
    (hle : ∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0)
    (hreg : ∀ y, τ y = 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) τ y ≠ 0) :
    ∃ δ u B ε S, IsBarrierSystem T Φ piece τ δ u B ε S ∧
      (∀ d, ∃ f e, IsPieceData T Φ piece d f e ∧ ∀ q ∈ interior (Trisection.model (T.k d)),
        u d (openedMap Φ f q) = -Model.height (T.k d) q) ∧
      (∀ y, 0 ≤ τ y → τ y ≤ δ → ∀ d, d ≠ 0 → y ∈ interior (openedPart Φ piece d) →
        ∃ v, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ y v ∧
          0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) y v) ∧
      ∀ y' ∈ A, 0 ≤ τ (J y') → τ (J y') ≤ δ →
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ (J y') (mfderiv (𝓡 3) (𝓡 4) J y' (V y')) := by
  have := h.compactSpace
  have := h.compactSpace_surface
  choose f e hd using h.exists_pieceData
  choose u B ε S hε hu hB hval hpos hcl hcrit hS hbnd using fun d =>
    (hd d).exists_pieceBarrier h
  choose ρ hρ hrise using fun d => (hd d).exists_radial_rise h (hu d) (hval d)
  obtain ⟨ρ₀, hρ₀, hcut⟩ := exists_radial_cut h hτ hle hreg
  have hPτ : ∀ d, d ≠ 0 → ∀ y ∈ interior (openedPart Φ piece d), 0 < τ y := fun d hd0 y hy =>
    not_le.1 fun h0 =>
      disjoint_left.1 (h.disjoint_interior_openedPart hd0) hy ((hle y).1 h0)
  -- near the level the depths rise with the cut
  have hQ : ∀ x, τ x = 0 → ∀ᶠ y in 𝓝 x, ∀ d, d ≠ 0 → y ∈ interior (openedPart Φ piece d) →
      ∃ v, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ y v ∧
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) y v := by
    intro x hx
    have hx0 : x ∈ openedPart Φ piece 0 := (hle x).1 hx.le
    by_cases hxS : x ∈ Φ '' (univ ×ˢ {0})
    · obtain ⟨⟨x₀, w⟩, ⟨-, rfl : w = 0⟩, rfl⟩ := hxS
      have hO : IsOpen (Φ '' (univ ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2))
          (min ρ₀ (min (ρ 1) (ρ 2))))) :=
        h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
      filter_upwards [hO.mem_nhds ⟨(x₀, 0), ⟨mem_univ _, mem_ball_self
        (lt_min hρ₀.1 (lt_min (hρ 1).1 (hρ 2).1))⟩, rfl⟩] with y hy d hd0 hyd
      obtain ⟨⟨x', w⟩, ⟨-, hw⟩, rfl⟩ := hy
      rw [mem_ball_zero_iff, lt_min_iff, lt_min_iff] at hw
      have hw1 : w 1 < 0 := not_le.1 fun hge => ((hle _).2 ((h.mem_openedPart_zero_iff x'
        (hw.1.le.trans hρ₀.2)).2 hge)).not_gt (hPτ d hd0 _ hyd)
      refine ⟨_, hcut x' w hw.1 hw1, hrise d x' w ?_ hyd⟩
      fin_cases d
      exacts [absurd rfl hd0, hw.2.1, hw.2.2]
    · refine eventually_all.2 fun d => ?_
      by_cases hxd : x ∈ openedPart Φ piece d
      swap
      · exact ((h.isClosed_openedPart d).isOpen_compl.eventually_mem hxd).mono fun y hy _ hyd =>
          absurd (interior_subset hyd) hy
      rcases eq_or_ne d 0 with hd0 | hd0
      · exact Eventually.of_forall fun y hd' => absurd hd0 hd'
      obtain ⟨O, σ, hO, hxO, hσ, hmem, hint, hne, heq⟩ :=
        (hd d).exists_depth_extension h (hval d) hxd (Or.inr hxS)
      have hσ0 : σ x = 0 := le_antisymm ((hmem x hxO).1 hxd) (not_lt.1 fun hneg =>
        disjoint_left.1 (h.disjoint_interior_openedPart hd0) ((hint x hxO).2 hneg) hx0)
      have hother : ∀ᶠ z in 𝓝 x, 0 < τ z → 0 ≤ -σ z := by
        have hone : ∀ d', d' ≠ 0 → d' ≠ d → x ∉ openedPart Φ piece d' := fun d' h1 h2 h3 => hxS
          (h.iInter_openedPart.subset (by
            fin_cases d <;> fin_cases d' <;> first
              | exact absurd rfl hd0 | exact absurd rfl h1 | exact absurd rfl h2
              | exact ⟨⟨hx0, h3⟩, hxd⟩ | exact ⟨⟨hx0, hxd⟩, h3⟩))
        have hev : ∀ᶠ z in 𝓝 x, ∀ d', d' ≠ 0 → d' ≠ d → z ∉ openedPart Φ piece d' := by
          refine eventually_all.2 fun d' => ?_
          by_cases h12 : d' ≠ 0 ∧ d' ≠ d
          · exact ((h.isClosed_openedPart d').isOpen_compl.eventually_mem
              (hone d' h12.1 h12.2)).mono fun z hz _ _ => hz
          · exact Eventually.of_forall fun z h1 h2 => absurd ⟨h1, h2⟩ h12
        filter_upwards [hev, hO.mem_nhds hxO] with z hz hzO hzτ
        obtain ⟨d', hd'⟩ := mem_iUnion.1 (h.iUnion_openedPart.ge (mem_univ z))
        have : d' = d := by_contra fun hne' =>
          hz d' (fun e0 => ((hle z).2 (e0 ▸ hd')).not_gt hzτ) hne' hd'
        exact neg_nonneg.2 ((hmem z hzO).1 (this ▸ hd'))
      have hσd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) σ x :=
        (hσ.contMDiffAt (hO.mem_nhds hxO)).mdifferentiableAt (by simp)
      obtain ⟨v, hv⟩ : ∃ v, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ x v := by
        obtain ⟨v, hv⟩ : ∃ v, differential (𝓡 4) 𝓘(ℝ, ℝ) τ x v ≠ 0 := by
          by_contra! hall
          exact hreg x hx (ContinuousLinearMap.ext hall)
        rcases hv.lt_or_gt with h1 | h1
        · exact ⟨-v, by rw [map_neg]; linarith⟩
        · exact ⟨v, h1⟩
      have hv' : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => -σ z) x v :=
        differential_pos_of_sign (hτ.mdifferentiableAt (by simp)) hσd.neg hx (by simp [hσ0]) hother
          (fun h0 => hne x hxO hσ0 (by
            have : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => -σ z) x =
                -differential (𝓡 4) 𝓘(ℝ, ℝ) σ x := mfderiv_neg
            exact neg_eq_zero.1 (this.symm.trans h0))) hv
      obtain ⟨W, hW, Y, hY, hYx⟩ := exists_field_through x v
      filter_upwards [eventually_pos_rate isOpen_univ hτ.contMDiffOn hY (mem_univ x) hW
          (hYx ▸ hv), eventually_pos_rate hO hσ.neg hY hxO hW (hYx ▸ hv'),
        hO.mem_nhds hxO] with y h1 h2 hyO _ hyd
      refine ⟨Y y, h1, lt_of_lt_of_eq h2 (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ =>
        L (Y y)) ?_)⟩
      have hE : (fun z => -σ z) =ᶠ[𝓝 y] u d :=
        (heq y hyO hyd).mono fun z hz => by simp [hz]
      exact hE.mfderiv_eq
  -- near the level the field of the face rises the cut
  have hF : ∀ x, τ x = 0 → ∀ᶠ y in 𝓝 x, ∀ y' ∈ A, J y' = y →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ y (mfderiv (𝓡 3) (𝓡 4) J y' (V y')) := by
    intro x hx
    set R : (PieceSplitting.boundary (T.k 1)).carrier → ℝ := fun y' =>
      differential (𝓡 4) 𝓘(ℝ, ℝ) τ (J y') (mfderiv (𝓡 3) (𝓡 4) J y' (V y'))
    have hRc : ContinuousOn R U := by
      have h1 := ((hτ.comp_contMDiffOn hJ.contMDiffOn).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
        hJ.isOpen.uniqueMDiffOn).continuousOn.comp hV.contMDiff_field.continuous.continuousOn
          (fun y hy => hy : MapsTo _ U _)
      refine (((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp_continuousOn
        h1)).congr fun y hy => ?_
      refine Eq.trans ?_ (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (V y))
        (mfderivWithin_of_isOpen (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (f := τ ∘ J) hJ.isOpen hy)).symm
      exact (DFunLike.congr_fun (mfderiv_comp y (hτ.mdifferentiableAt (by simp))
        ((hJ.contMDiffOn.contMDiffAt (hJ.isOpen.mem_nhds hy)).mdifferentiableAt (by simp))) _).symm
    set K : Set (PieceSplitting.boundary (T.k 1)).carrier := {y' ∈ A | R y' ≤ 0}
    have hK : IsCompact K := by
      refine hJ.isSmoothHandlebody.isCompact.of_isClosed_subset ?_ (sep_subset _ _)
      exact ((hRc.mono hJ.subset).preimage_isClosed_of_isClosed
        hJ.isSmoothHandlebody.isCompact.isClosed isClosed_Iic)
    have hxK : x ∉ J '' K := by
      rintro ⟨y', ⟨hy', hR⟩, rfl⟩
      have hf : y' ∈ frontier A := ⟨subset_closure hy', fun hi => by
        obtain ⟨θ, -, hθJ, hside⟩ := hJ.exists_chart y' hi
        have := hside.self_of_nhds.2.2
        rw [show θ (y', 0) = J y' from hθJ.self_of_nhds] at this
        exact this ((hle _).1 hx.le)⟩
      rw [hJ.frontier_eq] at hf
      obtain ⟨x₀, rfl⟩ := hf
      exact hR.not_gt (hJ.rate_surface_pos h hV hτ hle hreg x₀)
    filter_upwards [((hK.image_of_continuousOn (hJ.contMDiffOn.continuousOn.mono
      ((sep_subset _ _).trans hJ.subset))).isClosed.isOpen_compl.eventually_mem hxK)]
      with y hy y' hy' e
    rw [← e]
    exact not_le.1 fun hR => hy ⟨y', ⟨hy', hR⟩, e⟩
  obtain ⟨δ₁, hδ₁, hQ'⟩ := exists_pos_forall_of_eventually hτ.continuous fun x hx =>
    (hQ x hx).and (hF x hx)
  -- deep inside the cut is bounded below
  have hdeep : ∀ d, ∃ a > 0, d ≠ 0 → ∀ y ∈ interior (openedPart Φ piece d), ε d / 2 ≤ u d y →
      a < τ y := fun d => by
    set K := {y | y ∈ interior (openedPart Φ piece d) ∧ ε d / 2 ≤ u d y}
    rcases K.eq_empty_or_nonempty with hK | hne
    · exact ⟨1, one_pos, fun _ y hy hu' => (hK.subset (⟨hy, hu'⟩ : y ∈ K)).elim⟩
    rcases eq_or_ne d 0 with hd0 | hd0
    · exact ⟨1, one_pos, fun h' => absurd hd0 h'⟩
    obtain ⟨y₀, hy₀, hmin⟩ :=
      (hcl d _ (half_pos (hε d))).isCompact.exists_isMinOn hne hτ.continuous.continuousOn
    have h0 := hPτ d hd0 y₀ hy₀.1
    exact ⟨τ y₀ / 2, half_pos h0, fun _ y hy hu' => lt_of_lt_of_le (half_lt_self h0)
      (isMinOn_iff.1 hmin y ⟨hy, hu'⟩)⟩
  choose a ha hau using hdeep
  set δ := min δ₁ (min (a 1) (a 2))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min (ha 1) (ha 2))
  refine ⟨δ, u, B, ε, S, ⟨hδ, hε, hu, hB, hpos, hcl, hcrit, hS, hbnd, fun d hd0 y hy hu' => ?_⟩,
    fun d => ⟨f d, e d, hd d, hval d⟩,
    fun y h0 h1 d => (hQ' y h0 (h1.trans (min_le_left _ _))).1 d,
    fun y' hy' h0 h1 => (hQ' _ h0 (h1.trans (min_le_left _ _))).2 y' hy' rfl⟩
  refine lt_of_le_of_lt ?_ (hau d hd0 y hy hu')
  fin_cases d
  exacts [absurd rfl hd0, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)]

end HandleCalculus

end
