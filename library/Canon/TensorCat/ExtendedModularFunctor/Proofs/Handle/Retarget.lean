/-
Handle spaces read through another model of the glued surface.
-/
import Canon.Bordism.Relabel
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Top
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.DiscDiffeomorph
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Absorb

/-!
# Other models of the glued surface

A handle space becomes one towards another model of the glued surface, and of a gluing followed
by an isotopy of the glued surface: its outgoing end is read through a diffeomorphism of the
models, and the path from that to the homeomorphism of the models is absorbed in the collar,
away from the lines over the marked points.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.exists_moved`.
* `BordismPresentation.ModularFunctor.IsHandleMap.exists_retarget`.
-/

open scoped Manifold ContDiff Topology unitInterval
open BordismB BordismB.ParametrizedSurface Metric Set Filter Function Manifold

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {q : X.surface.carrier × ℝ → B.carrier}

/-- **A handle space moved near its outgoing end**: read through a diffeomorphism `d` of models
and followed by the end at `0` of a path `K` from the identity, constant on an open set `U` around
the quarter discs, it is a handle space of the gluing `G'` towards the new model. -/
theorem IsHandleMap.exists_moved (hq : IsHandleMap G X Y B q (1 / 4)) {G' : Gluing S a b T}
    (hkeep : G'.keep = G.keep) {Y' : SmoothModel T}
    (d : Y.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y'.surface.carrier)
    (hd : Y.surface.orientation.Preserves Y'.surface.orientation d)
    (K : C(I × Y'.surface.carrier, Y'.surface.carrier)) (hK : ∀ s, Bijective fun y => K (s, y))
    (hK1 : ∀ y, K (1, y) = y) {U : Set Y'.surface.carrier} (hU : IsOpen U)
    (hfix : ∀ s, ∀ y ∈ U, K (s, y) = y)
    (hball : ∀ j, ∀ z ∈ closedBall (0 : ℂ) (1 / 4),
      d (Y.disc j z) = Y'.disc j z ∧ Y'.disc j z ∈ U)
    (hbody : ∀ x ∈ S.body, K (0, d (Y.homeo (G.toFun x))) = Y'.homeo (G'.toFun x))
    (hdisc : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, K (0, d (Y.disc j z)) = Y'.disc j z) :
    ∃ q', IsHandleMap G' X Y' (B.relabelOut d hd) q' (1 / 4) := by
  let col : EuclideanHalfSpace 1 × Y'.surface.carrier → B.carrier :=
    (B.relabelOut d hd).outCollar
  have hco : Topology.IsOpenEmbedding col := (B.relabelOut d hd).isOpenEmbedding_outCollar
  have hcol : ∀ (t : EuclideanHalfSpace 1) (y : Y.surface.carrier),
      col (t, d y) = B.outCollar (t, y) := fun t y =>
    congrArg (fun v => B.outCollar (t, v)) (d.symm_apply_apply y)
  -- the incoming end and the lines over the marked points
  let L : Set B.carrier := range B.inEnd ∪ ⋃ i,
    (q ∘ fun p : ℂ × ℝ => (X.disc i p.1, p.2)) '' (closedBall (0 : ℂ) (1 / 4) ×ˢ Icc (0 : ℝ) 1)
  have hsub : closedBall (0 : ℂ) (1 / 4) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hmem : ∀ i, ∀ z ∈ ball (0 : ℂ) (1 / 4), ∀ t ∈ Icc (0 : ℝ) 1, q (X.disc i z, t) ∈ L :=
    fun i z hz t ht => Or.inr (mem_iUnion.2
      ⟨i, (z, t), ⟨ball_subset_closedBall hz, ht⟩, rfl⟩)
  have hL : IsClosed L := by
    refine (isCompact_range B.inEnd.continuous).isClosed.union
      (isClosed_iUnion_of_finite fun i => ?_)
    have hd : ContinuousOn (fun p : ℂ × ℝ => (X.disc i p.1, p.2))
        (closedBall (0 : ℂ) (1 / 4) ×ˢ Icc (0 : ℝ) 1) :=
      ((X.homeo.continuous.comp_continuousOn (S.continuousOn_disc i)).comp continuousOn_fst
        fun p hp => ball_subset_closedBall (hsub hp.1)).prodMk continuousOn_snd
    exact (((isCompact_closedBall 0 (1 / 4)).prod isCompact_Icc).image_of_continuousOn
      (hq.continuousOn.comp hd fun p hp => ⟨trivial, hp.2⟩)).isClosed
  have hLU : ∀ y, col (halfLineMk 0, y) ∈ L → y ∈ U := by
    intro y
    obtain ⟨y, rfl⟩ : ∃ y', d y' = y := d.surjective y
    rw [hcol]
    rintro (⟨x, hx⟩ | hy)
    · exact absurd hx (B.inCollar_ne_outCollar _ _)
    obtain ⟨i, ⟨z, t⟩, ⟨hz, ht⟩, he⟩ := mem_iUnion.1 hy
    simp only [comp_apply] at hz ht he
    by_cases hit : t < 1 ∨ i ∉ range G.keep
    · exact absurd ⟨y, he.symm⟩ (hq.disc_notMem_range_outEnd (hsub hz) ht hit)
    simp only [not_or, not_lt, not_not] at hit
    obtain ⟨hit, j, rfl⟩ := hit
    obtain rfl : t = 1 := le_antisymm ht.2 hit
    rw [hq.top_disc j z (ball_subset_closedBall (hsub hz))] at he
    obtain rfl : Y.disc j z = y := (Prod.ext_iff.1 (B.injective_outCollar he)).2
    rw [(hball j z hz).1]
    exact (hball j z hz).2
  obtain ⟨F, ⟨ε, hε, hF⟩, hFL⟩ := exists_homeomorph_eq_collar hco hco
    (Homeomorph.refl B.carrier) K hK
    (fun y => by simp [hK1]) hL hU hLU (fun s y hy => by rw [hfix s y hy, hfix 1 y hy]) one_pos
    (fun p _ _ => by simp [hK1])
  have hFid : ∀ y ∈ L, F y = y := fun y hy => (hFL y hy).self_of_nhds
  have hFend : ∀ y, F (B.outEnd y) = col (halfLineMk 0, K (0, d y)) := fun y => by
    show F (B.outCollar (halfLineMk 0, y)) = col (halfLineMk 0, _)
    rw [← hcol, hF _ (by rwa [halfLineCoord_mk_of_nonneg le_rfl])]
  obtain ⟨δ, hδ, hin⟩ := hq.eq_inCollar
  obtain ⟨δ', hδ', hout⟩ := hq.eq_outCollar
  refine ⟨F ∘ q,
    { radius_pos := hq.radius_pos
      radius_le := hq.radius_le
      continuousOn := F.continuous.comp_continuousOn hq.continuousOn
      surjOn := fun y _ => ?_
      eq_iff := fun p hp p' hp' => F.injective.eq_iff.trans (hq.eq_iff p hp p' hp')
      bottom := fun x => ?_
      top_body := fun x hx => ?_
      top_disc := fun j z hz => ?_
      eq_inCollar := ⟨min δ 1, lt_min hδ one_pos, fun i z hz t ht => ?_⟩
      eq_outCollar := ⟨min δ' 1, lt_min hδ' one_pos, fun j z hz t ht => ?_⟩
      regular_keep := fun j p hp => ?_
      regular_arc := fun p hp => ?_ }⟩
  · obtain ⟨p, hp, he⟩ := hq.surjOn (mem_univ (F.symm y))
    exact ⟨p, hp, (congrArg F he).trans (F.apply_symm_apply y)⟩
  · show F (q (x, 0)) = B.inEnd x
    rw [hq.bottom x, hFid _ (Or.inl (mem_range_self x))]
  · show F (q (X.homeo x, 1)) = _
    rw [hq.top_body x hx, hFend, hbody x hx]
    rfl
  · show F (q (X.disc (G'.keep j) z, 1)) = _
    rw [hkeep, hq.top_disc j z hz, hFend, hdisc j z hz]
    rfl
  · show F (q (X.disc i z, t)) = B.inCollar (halfLineMk t, X.disc i z)
    rw [hFid _ (hmem i z hz t ⟨ht.1, (ht.2.trans_le (min_le_right _ _)).le⟩),
      hin i z hz t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩]
  · show F (q (X.disc (G'.keep j) z, 1 - t)) = col (halfLineMk t, Y'.disc j z)
    rw [hkeep, hFid _ (hmem _ z hz (1 - t)
      ⟨by linarith [ht.2, min_le_right δ' 1], by linarith [ht.1]⟩),
      hout j z hz t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
      ← (hball j z (ball_subset_closedBall hz)).1, hcol]
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hq.regular_keep j p hp) ?_
    filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds hp] with p' hp'
    show q (X.disc (G.keep j) p'.1, p'.2) = F (q (X.disc (G'.keep j) p'.1, p'.2))
    rw [hkeep, hFid _ (hmem _ _ hp'.1 _ (Ioo_subset_Icc_self hp'.2))]
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hq.regular_arc p hp) ?_
    filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds hp] with p' hp'
    simp only [arcMap]
    split_ifs with h
    · exact (hFid _ (hmem a _ hp'.1 _ ⟨hp'.2.1.le, h⟩)).symm
    · exact (hFid _ (hmem b _ (by simpa [seamReflection] using hp'.1) _
        ⟨by linarith [hp'.2.2], by linarith [not_le.1 h]⟩)).symm

/-- **A handle map towards any model of the glued surface.** -/
theorem IsHandleMap.exists_retarget (hq : IsHandleMap G X Y B q (1 / 4)) (Y' : SmoothModel T) :
    ∃ (B' : BordismB X.surface Y'.surface) (q' : X.surface.carrier × ℝ → B'.carrier),
      IsHandleMap G X Y' B' q' (1 / 4) := by
  have hsub : closedBall (0 : ℂ) (1 / 4) ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (by norm_num)
  let h : DiscHomeo (_root_.Equiv.refl T.index) := ⟨Homeomorph.refl _, isDiscHomeo_refl⟩
  let b' : Y.surface.carrier ≃ₜ Y'.surface.carrier := (Y.homeo.symm.trans h.1).trans Y'.homeo
  have hb : ∀ w, b' (Y.homeo w) = Y'.homeo w := fun w =>
    congrArg Y'.homeo (Y.homeo.symm_apply_apply w)
  obtain ⟨d, H, hbij, h0, h1, V, hV, hPV, hHV⟩ := exists_diffeomorph_path b'
    (P := ⋃ j, Y.disc j '' closedBall 0 (1 / 4))
    (isCompact_iUnion fun j => (isCompact_closedBall _ _).image_of_continuousOn
      (Y.homeo.continuous.comp_continuousOn ((T.continuousOn_disc j).mono hsub)))
    fun x hx => by
      obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
      exact Y.isLocalDiffeomorphAt_read Y' h j (closedBall_subset_ball (by norm_num) hz)
  let K : C(I × Y'.surface.carrier, Y'.surface.carrier) :=
    ⟨fun p => H (p.1, d.symm p.2),
      H.continuous.comp (continuous_fst.prodMk (d.symm.continuous.comp continuous_snd))⟩
  have hd0 : ∀ x ∈ V, d x = b' x := fun x hx => by rw [← h1, hHV 1 x hx, h0]
  obtain ⟨q', hq'⟩ := hq.exists_moved (G' := G) rfl d
    (preserves_of_path (Y.preserves_read Y' h) H hbij h0 h1) K
    (fun s => (hbij s).comp d.symm.bijective)
    (fun y => (h1 _).trans (d.apply_symm_apply y)) (U := b' '' V) (b'.isOpenMap V hV)
    (fun s y ⟨x, hx, hxy⟩ => by
      show H (s, d.symm y) = y
      rw [← hxy, ← hd0 x hx, d.symm_apply_apply, hHV s x hx, h0, hd0 x hx])
    (fun j z hz => by
      have hmem : Y.disc j z ∈ V := hPV (mem_iUnion.2 ⟨j, z, hz, rfl⟩)
      exact ⟨(hd0 _ hmem).trans (Y.read_disc Y' h j (hsub hz)),
        ⟨_, hmem, Y.read_disc Y' h j (hsub hz)⟩⟩)
    (fun x _ => by
      show H (0, d.symm (d _)) = _
      rw [d.symm_apply_apply, h0, hb])
    fun j z hz => by
      show H (0, d.symm (d _)) = _
      rw [d.symm_apply_apply, h0]
      exact Y.read_disc Y' h j hz
  exact ⟨_, q', hq'⟩

end BordismPresentation.ModularFunctor

end
