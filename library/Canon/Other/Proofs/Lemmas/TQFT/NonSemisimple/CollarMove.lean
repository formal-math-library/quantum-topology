import Canon.Other.Proofs.Lemmas.Manifold.Collar.Change
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Cores
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar

/-!
# Moving a straight collar to another one

A collar of the outgoing boundary of a bordism in which the strands of a graph end straight is
moved to any other collar with the same boundary parametrisation whose lines over the marked
points start in the graph, by a diffeomorphism isotopic to the identity rel boundary that carries
the graph to itself.

## Main results

* `Canon.Bordism.HasStraightEnds.exists_collarMove`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold

section Line

variable {M : Type*} [TopologicalSpace M]

/-- An injective map that keeps a line, fixing its end and its high points, covers the line, so
only its points are sent to it. -/
lemma fst_eq_of_map_fst_eq {K : M × EuclideanHalfSpace 1 → M × EuclideanHalfSpace 1}
    (hK : Continuous K) (hinj : Injective K) {p : M} (hline : ∀ z, (K (p, z)).1 = p)
    (h0 : K (p, 0) = (p, 0)) {δ : ℝ} (hfix : ∀ q, δ ≤ halfLineCoord q.2 → K q = q)
    {q : M × EuclideanHalfSpace 1} (hq : (K q).1 = p) : q.1 = p := by
  set b := max δ (halfLineCoord (K q).2)
  have hb : 0 ≤ b := (halfLineCoord_nonneg _).trans (le_max_right _ _)
  set f : ℝ → ℝ := fun t ↦ halfLineCoord (K (p, halfLineMk t)).2
  have hf : Continuous f := continuous_halfLineCoord.comp (continuous_snd.comp
    (hK.comp (continuous_const.prodMk continuous_halfLineMk)))
  have hf0 : f 0 = 0 := by
    simp only [f, halfLineMk_of_nonpos le_rfl, h0, halfLineCoord_zero]
  have hfb : f b = b := by
    have hc : halfLineCoord (halfLineMk b) = b := by rw [halfLineCoord_mk, max_eq_left hb]
    simp only [f, hfix (p, halfLineMk b) (hc.symm ▸ le_max_left _ _), hc]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hb hf.continuousOn
    (show halfLineCoord (K q).2 ∈ Icc (f 0) (f b) by
      rw [hf0, hfb]; exact ⟨halfLineCoord_nonneg _, le_max_right _ _⟩)
  obtain rfl : (p, halfLineMk t) = q :=
    hinj (Prod.ext ((hline _).trans hq.symm) (halfLineCoord_injective ht))
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

/-- A smooth injective immersion that keeps a line and fixes its end runs up the line. -/
lemma exists_pos_mfderiv_line {Φ : M × EuclideanHalfSpace 1 → M × EuclideanHalfSpace 1}
    (hΦ : MDifferentiable (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) Φ) (hinj : Injective Φ)
    {p : M} (hline : ∀ z, (Φ (p, z)).1 = p) (h0 : Φ (p, 0) = (p, 0)) {z : EuclideanHalfSpace 1}
    (hd : Injective (mfderiv (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) Φ (p, z))) :
    ∃ m : ℝ, 0 < m ∧ ∀ w : EuclideanSpace ℝ (Fin 1),
      (mfderiv (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) Φ (p, z) ((0 : E), w) :
        E × EuclideanSpace ℝ (Fin 1)) = (0, m • w) := by
  set L : E × EuclideanSpace ℝ (Fin 1) →L[ℝ] E × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓘(ℝ, E).prod (𝓡∂ 1)) (𝓘(ℝ, E).prod (𝓡∂ 1)) Φ (p, z)
  have hι : HasMFDerivAt (𝓡∂ 1) (𝓘(ℝ, E).prod (𝓡∂ 1)) (fun z' : EuclideanHalfSpace 1 ↦ Φ (p, z'))
      z (L.comp ((0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] E).prod (ContinuousLinearMap.id ℝ _))) :=
    (hΦ _).hasMFDerivAt.comp z ((hasMFDerivAt_const p z).prodMk (hasMFDerivAt_id z))
  have hfst : ∀ w : EuclideanSpace ℝ (Fin 1), (L (0, w)).1 = 0 := fun w ↦ by
    have h := ((hasMFDerivAt_fst (Φ (p, z))).comp z hι).mfderiv
    rw [show Prod.fst ∘ (fun z' : EuclideanHalfSpace 1 ↦ Φ (p, z')) = fun _ ↦ p from funext hline,
      mfderiv_const] at h
    exact (DFunLike.congr_fun h w).symm
  set t := halfLineCoord z with ht
  have ht0 : t ∈ Ici (0 : ℝ) := halfLineCoord_nonneg z
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Ici (0 : ℝ)) t :=
    (uniqueDiffOn_Ici 0 t ht0).uniqueMDiffWithinAt
  have hmk : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) t
      (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) t) :=
    ((contMDiffOn_halfLineMk (n := ∞) t ht0).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt
  set e : EuclideanSpace ℝ (Fin 1) := mfderivWithin 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) t (1 : ℝ)
  have hH : ∀ z', HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord z'
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := fun z' ↦
    ((EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp z' (𝓡∂ 1).hasMFDerivAt
  have hmkz : halfLineMk t = z := halfLineMk_coord z
  have he : e 0 = 1 := by
    have h := (hH (halfLineMk t)).comp_hasMFDerivWithinAt t hmk
    have hd' : derivWithin (halfLineCoord ∘ halfLineMk) (Ici 0) t = e 0 := by
      rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin]
      exact DFunLike.congr_fun (h.mfderivWithin hu) (1 : ℝ)
    rw [← hd', derivWithin_congr (f := fun s ↦ s) (fun s hs ↦ by
      show halfLineCoord (halfLineMk s) = s
      rw [halfLineCoord_mk, max_eq_left hs])
      (by show halfLineCoord (halfLineMk t) = t; rw [halfLineCoord_mk, max_eq_left ht0])]
    exact derivWithin_id' _ _ (uniqueDiffOn_Ici 0 t ht0)
  set f : ℝ → ℝ := fun s ↦ halfLineCoord (Φ (p, halfLineMk s)).2
  have hderiv : derivWithin f (Ici 0) t = (L (0, e)).2 0 := by
    have h₁ := (hH _).comp z ((hasMFDerivAt_snd (Φ (p, z))).comp z hι)
    rw [← hmkz] at h₁
    have h := h₁.comp_hasMFDerivWithinAt t hmk
    rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin]
    exact DFunLike.congr_fun (h.mfderivWithin hu) (1 : ℝ)
  have hmono : MonotoneOn f (Ici 0) := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    refine (ContinuousOn.strictMonoOn_of_injOn_Icc (a := 0) hb ?_
      (continuous_halfLineCoord.comp (continuous_snd.comp (hΦ.continuous.comp
        (continuous_const.prodMk continuous_halfLineMk)))).continuousOn ?_
      ⟨ha, hab.le⟩ ⟨hb, le_rfl⟩ hab).le
    · show halfLineCoord (Φ (p, halfLineMk 0)).2 ≤ halfLineCoord _
      rw [halfLineMk_of_nonpos le_rfl, h0, halfLineCoord_zero]
      exact halfLineCoord_nonneg _
    · intro s hs s' hs' hss'
      have h := hinj (Prod.ext ((hline (halfLineMk s)).trans (hline (halfLineMk s')).symm)
        (halfLineCoord_injective hss'))
      have h' := congrArg (fun q : M × EuclideanHalfSpace 1 ↦ halfLineCoord q.2) h
      simpa only [halfLineCoord_mk, max_eq_left hs.1, max_eq_left hs'.1] using h'
  have hm : 0 ≤ (L (0, e)).2 0 := hderiv ▸ hmono.derivWithin_nonneg
  have hvert : ∀ w : EuclideanSpace ℝ (Fin 1), w = w 0 • e := fun w ↦ PiLp.ext fun j ↦ by
    rw [Subsingleton.elim j 0, PiLp.smul_apply, he, smul_eq_mul, mul_one]
  have hLe : L (0, e) = (0, (L (0, e)).2 0 • e) := Prod.ext (hfst e) (hvert _)
  refine ⟨(L (0, e)).2 0, hm.lt_of_ne fun h ↦ ?_, fun w ↦ ?_⟩
  · rw [← h, zero_smul] at hLe
    have := congrArg (fun v : E × EuclideanSpace ℝ (Fin 1) ↦ v.2 0)
      (hd (hLe.trans (map_zero L).symm))
    simp [he] at this
  · show L (0, w) = _
    conv_lhs => rw [hvert w, show ((0 : E), w 0 • e) = w 0 • ((0 : E), e) by simp, map_smul, hLe]
    rw [Prod.smul_mk, smul_zero, smul_comm, ← hvert w]

end Line

namespace Bordism

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X Y : ClosedOrientedManifold 2} {B : Bordism X Y}
  {G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier} {P : EndPoints κ Y}
  {c : Y.Collar → B.carrier}

namespace HasStraightEnds

variable (hc : B.HasStraightEnds G P c)
include hc

/-- In the collar the graph is the lines over the points. -/
lemma mem_image_iff (q : Y.Collar) : c q ∈ G.image ↔ q.1 ∈ range P.point := by
  refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
  · rcases h with h | h
    · obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 h
      obtain ⟨j, z, w, hline, -⟩ := hc.strand e t ht (he ▸ mem_range_self q)
      exact ⟨j, congrArg Prod.fst (hc.isOpenEmbedding.injective (hline.symm.trans he))⟩
    · obtain ⟨k, p, hp, he⟩ := mem_iUnion.1 h
      exact absurd (he ▸ mem_range_self q) (hc.coupon_notMem k p hp)
  · obtain ⟨y, z⟩ := q
    obtain rfl : P.point j = y := hj
    exact hc.line_mem j z

/-- A point of a line lies on a strand, along the line. -/
lemma exists_strand_at (j : Fin P.num) (z : EuclideanHalfSpace 1) :
    ∃ e, ∃ t ∈ G.domain e, ∃ w : EuclideanSpace ℝ (Fin 1),
      G.curve e t = c (P.point j, z) ∧ G.strandColour e = P.colour j ∧
      G.velocity e t = differential (collarModel 2) (collarModel 2) c
        (P.point j, z) ((0 : EuclideanSpace ℝ (Fin 2)), w) ∧
      0 < (if P.starts j then (1 : ℝ) else -1) * w 0 := by
  rcases hc.line_mem j z with h | h
  · obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 h
    obtain ⟨j', z', w, hline, h'⟩ := hc.strand e t ht (he ▸ mem_range_self _)
    obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 (hc.isOpenEmbedding.injective (he.symm.trans hline))
    obtain rfl := P.injective_point h₁
    exact ⟨e, t, ht, w, hline, h'⟩
  · obtain ⟨k, p, hp, he⟩ := mem_iUnion.1 h
    exact absurd (he ▸ mem_range_self _) (hc.coupon_notMem k p hp)

open scoped RealInnerProductSpace in
/-- A diffeomorphism of a straight collar that keeps the lines, is supported low in it and there
turns the horizontal vectors little carries the graph to itself. -/
lemma isCarriedBy_of_collarDiffeomorph [Nonempty Y.carrier] (hG : B.HasGraphEnds G P)
    {h : B.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B.carrier}
    {Φ : Y.Collar ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ Y.Collar} {δ : ℝ}
    (hδ : ∀ e, ∀ t ∈ G.domain e, ∀ j z, G.curve e t = c (P.point j, z) → halfLineCoord z ≤ δ →
      ‖horizontal c (G.band e t)‖ * ‖P.vector j‖ < 2 * ⟪horizontal c (G.band e t), P.vector j⟫)
    (hin : ∀ q, h (c q) = c (Φ q))
    (hout : ∀ x, x ∉ c '' (univ ×ˢ {z | halfLineCoord z ≤ δ}) → h x = x)
    (hΦ0 : ∀ y, Φ (y, 0) = (y, 0)) (hfix : ∀ q, δ ≤ halfLineCoord q.2 → Φ q = q)
    (hlines : ∀ j z, (Φ (P.point j, z)).1 = P.point j)
    (hnear : ∀ j z, ∀ v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1),
      ‖(show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from
          mfderiv (collarModel 2) (collarModel 2) Φ (P.point j, z) v).1 - v.1‖ ≤
        1 / 4 * ‖v.1‖) :
    EmbeddedRibbonGraph.IsCarriedBy h G G := by
  have hhs : ContMDiff (collarModel 2) (collarModel 2) ∞ h := h.contMDiff
  have himm : ∀ x, Injective (mfderiv (collarModel 2) (collarModel 2) h x) := fun x ↦
    (h.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hclosed : IsClosed (c '' (univ ×ˢ {z | halfLineCoord z ≤ δ})) :=
    ((isCompact_univ.prod ((isCompact_Icc (a := (0 : ℝ)) (b := δ)).image continuous_halfLineMk
      |>.of_isClosed_subset (isClosed_le continuous_halfLineCoord continuous_const) fun z hz =>
        ⟨halfLineCoord z, ⟨halfLineCoord_nonneg z, hz⟩, halfLineMk_coord z⟩)).image
      hc.isOpenEmbedding.continuous).isClosed
  have hid : ∀ x, x ∉ c '' (univ ×ˢ {z | halfLineCoord z ≤ δ}) →
      ∀ v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1),
        (differential (collarModel 2) (collarModel 2) h x v :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = v := fun x hx v ↦ by
    have he : h =ᶠ[𝓝 x] id := eventually_of_mem (hclosed.isOpen_compl.mem_nhds hx) hout
    rw [differential, he.mfderiv_eq, mfderiv_id]
    rfl
  have hpush : ∀ (q : Y.Collar) (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      (differential (collarModel 2) (collarModel 2) h (c q)
        (differential (collarModel 2) (collarModel 2) c q v) :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      differential (collarModel 2) (collarModel 2) c (Φ q)
        (mfderiv (collarModel 2) (collarModel 2) Φ q v) := fun q v ↦ by
    have e₁ := mfderiv_comp q (hhs.mdifferentiable (by simp) (c q))
      (hc.isLocalDiffeomorph.mdifferentiable (by simp) q)
    have e₂ := mfderiv_comp q (hc.isLocalDiffeomorph.mdifferentiable (by simp) (Φ q))
      (Φ.mdifferentiable (by simp) q)
    rw [show h ∘ c = c ∘ Φ from funext hin] at e₁
    exact DFunLike.congr_fun (e₁.symm.trans e₂) v
  have hout' : ∀ x, x ∉ range c → h x = x := fun x hx ↦
    hout x fun hx' ↦ hx (image_subset_range _ _ hx')
  -- below the level points of lines go to points of lines below the level
  have hlow : ∀ j z, halfLineCoord z ≤ δ → ∃ z', halfLineCoord z' ≤ δ ∧
      Φ (P.point j, z) = (P.point j, z') := fun j z hz ↦ by
    have hΦ : Φ (P.point j, z) = (P.point j, (Φ (P.point j, z)).2) :=
      Prod.ext (hlines j z) rfl
    refine ⟨_, le_of_not_gt fun hlt ↦ ?_, hΦ⟩
    have := Φ.injective ((hfix (P.point j, (Φ (P.point j, z)).2) hlt.le).trans hΦ.symm)
    exact (hz.trans_lt hlt).ne (congrArg (fun q : Y.Collar ↦ halfLineCoord q.2) this).symm
  -- a strand at a point below the level
  have hbelow : ∀ e, ∀ t ∈ G.domain e,
      G.curve e t ∈ c '' (univ ×ˢ {z | halfLineCoord z ≤ δ}) →
      ∃ j z, ∃ w : EuclideanSpace ℝ (Fin 1), halfLineCoord z ≤ δ ∧
        G.curve e t = c (P.point j, z) ∧ G.strandColour e = P.colour j ∧
        G.velocity e t = differential (collarModel 2) (collarModel 2) c
          (P.point j, z) ((0 : EuclideanSpace ℝ (Fin 2)), w) ∧
        0 < (if P.starts j then (1 : ℝ) else -1) * w 0 := by
    rintro e t ht ⟨q, ⟨-, hq⟩, hqe⟩
    obtain ⟨j, z, w, hline, h'⟩ := hc.strand e t ht ⟨q, hqe⟩
    obtain rfl := hc.isOpenEmbedding.injective (hqe.trans hline)
    exact ⟨j, z, w, hq, hline, h'⟩
  have h₁ : ∀ e, ∀ t ∈ G.domain e, ∃ e' t', t' ∈ G.domain e' ∧
      G.curve e' t' = h (G.curve e t) ∧ G.strandColour e' = G.strandColour e ∧
      ∃ r : ℝ, 0 < r ∧ (differential (collarModel 2) (collarModel 2) h (G.curve e t)
        (G.velocity e t) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          r • G.velocity e' t' := by
    intro e t ht
    by_cases hx : G.curve e t ∈ c '' (univ ×ˢ {z | halfLineCoord z ≤ δ})
    swap
    · exact ⟨e, t, ht, (hout _ hx).symm, rfl, 1, one_pos, by rw [hid _ hx, one_smul]⟩
    obtain ⟨j, z, w, hz, hline, hcol, hvel, hw⟩ := hbelow e t ht hx
    obtain ⟨z', -, hΦz⟩ := hlow j z hz
    obtain ⟨e', t', ht', w', hline', hcol', hvel', hw'⟩ := hc.exists_strand_at j z'
    obtain ⟨m, hm, hmw⟩ := exists_pos_mfderiv_line (Φ.mdifferentiable (by simp)) Φ.injective
      (hlines j) (hΦ0 _) (Φ.mfderivToContinuousLinearEquiv (by simp) (P.point j, z)).injective
    have hw0 : w' 0 ≠ 0 := fun h0 ↦ by simp [h0] at hw'
    refine ⟨e', t', ht', by rw [hline', hline, hin, hΦz], hcol'.trans hcol.symm,
      m * w 0 / w' 0, ?_, ?_⟩
    · rw [mul_div_assoc]
      refine mul_pos hm ?_
      rcases Bool.eq_false_or_eq_true (P.starts j) with hs | hs <;> simp [hs] at hw hw'
      · exact div_pos hw hw'
      · exact div_pos_of_neg_of_neg hw hw'
    · rw [hline, hvel, hpush, hΦz, hvel', ← map_smul]
      refine congrArg _ ((hmw w).trans (Prod.ext (smul_zero _).symm (PiLp.ext fun i ↦ ?_)))
      simp [Subsingleton.elim i 0, div_mul_cancel₀ _ hw0]
  have h₂ : ∀ e', ∀ t' ∈ G.domain e', ∃ e t, t ∈ G.domain e ∧
      h (G.curve e t) = G.curve e' t' := by
    intro e' t' ht'
    by_cases hx : G.curve e' t' ∈ range c
    swap
    · exact ⟨e', t', ht', hout' _ hx⟩
    obtain ⟨j, z', w', hline', -⟩ := hc.strand e' t' ht' hx
    have hq : (Φ.symm (P.point j, z')).1 = P.point j := fst_eq_of_map_fst_eq Φ.continuous
      Φ.injective (hlines j) (hΦ0 _) hfix (by rw [Φ.apply_symm_apply])
    obtain ⟨e, t, ht, w, hline, -⟩ := hc.exists_strand_at j (Φ.symm (P.point j, z')).2
    refine ⟨e, t, ht, ?_⟩
    rw [hline, hin, hline', show (P.point j, (Φ.symm (P.point j, z')).2) = Φ.symm (P.point j, z')
      from Prod.ext hq.symm rfl, Φ.apply_symm_apply]
  -- the parameters of the image strands
  set Q := G.map hhs h.injective himm
  have hdom : ∀ e, Q.domain e = G.domain e := fun e ↦ by rcases e with i | i <;> rfl
  have hQ : EmbeddedRibbonGraph.CoresLie Q G := fun e t ht ↦ by
    obtain ⟨e', t', ht', hcu, hcl, r, hr, hv⟩ := h₁ e t (hdom e ▸ ht)
    exact ⟨e', t', ht', hcu.trans (G.curve_map hhs h.injective himm e t).symm,
      hcl.trans (by rcases e with i | i <;> rfl), r, hr,
      (G.velocity_map hhs h.injective himm e (hdom e ▸ ht)).trans hv⟩
  have hQ' : EmbeddedRibbonGraph.CoresLie G Q := fun e' t' ht' ↦ by
    obtain ⟨e, t, ht, hcu⟩ := h₂ e' t' ht'
    obtain ⟨e₁, t₁, ht₁, hc₁, hcl, r, hr, hv⟩ := h₁ e t ht
    obtain ⟨rfl, -⟩ := G.exists_shift_of_curve_eq ht₁ ht' (hc₁.trans hcu)
    refine ⟨e, t, (hdom e).symm ▸ ht, (G.curve_map hhs h.injective himm e t).trans hcu,
      (show Q.strandColour e = G.strandColour e by rcases e with i | i <;> rfl).trans hcl.symm,
      r⁻¹, inv_pos.2 hr, ?_⟩
    rw [G.velocity_map hhs h.injective himm e ht]
    refine Eq.trans ?_ (congrArg (r⁻¹ • ·) hv).symm
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact G.velocity_eq_of_curve_eq ht' ht₁ (hc₁.trans hcu).symm
  obtain ⟨eL, eE, φ, ψ, -, -, -, hψ, hψm, -, hψb⟩ :=
    EmbeddedRibbonGraph.exists_strandParameters hQ hQ' hQ'.loop_ne_edge_zero
      hQ.loop_ne_edge_zero
  have hψc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (G.edge (eE i) (ψ i t)).proj = h (G.edge i t).proj :=
    fun i t ht ↦ hψb i t ht
  let F : G.Strand → ℝ × ℝ → TangentBundle (collarModel 2) B.carrier :=
    Sum.elim (fun l x ↦ G.loop l x.2) fun i x ↦ lineBetween
      (tangentMap (collarModel 2) (collarModel 2) h (G.edge i x.2)) (G.edge (eE i) (ψ i x.2)) x.1
  have hloop : ∀ l t, (G.loop l t).proj ∉ c '' (univ ×ˢ {z | halfLineCoord z ≤ δ}) :=
    fun l t ht ↦ hc.loop_notMem l t (image_subset_range _ _ ht)
  -- where the map stands still or the point is an end, the deformation stands still
  have hconst : ∀ i t, t ∈ Icc (0 : ℝ) 1 → h (G.edge i t).proj = (G.edge i t).proj →
      (differential (collarModel 2) (collarModel 2) h (G.edge i t).proj (G.edge i t).2 :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = (G.edge i t).2 →
      ∀ u, ((F (Sum.inr i) (u, t)).2 :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = (G.edge i t).2 := by
    intro i t ht hp hd u
    have hb := (G.band_eq_of_curve_eq (e := Sum.inr i) (e' := Sum.inr (eE i)) ht
      (hψm i ht) (hp.symm.trans (hψc i t ht).symm)).symm
    show ((lineBetween _ _ u).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = _
    rw [show G.edge (eE i) (ψ i t) = G.edge i t from hb, lineBetween_snd]
    show (1 - u) • (differential (collarModel 2) (collarModel 2) h (G.edge i t).proj
      (G.edge i t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) + _ = _
    rw [hd]
    exact Convex.combo_self (sub_add_cancel 1 u) _
  refine .of_cores (F := F) hhs h.injective himm h₁ h₂ (Equiv.refl _) (fun _ ↦ rfl)
    (fun cp ↦ ⟨id, contDiff_id, bijOn_id _, fun _ _ ↦ rfl, fun p hp ↦
      hout' _ (hc.coupon_notMem cp p hp)⟩) ?_ ?_ ?_ ?_ ?_ fun l u t ↦
    G.isFramedLinkBand.periodic l t
  · rintro (l | i)
    · exact ((G.isFramedLinkBand.smooth l).comp
        (contMDiff_iff_contDiff.2 contDiff_snd)).contMDiffOn
    · intro x hx
      have hsnd : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ)
          (Icc 0 1 ×ˢ Icc 0 1) x :=
        (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffAt.contMDiffWithinAt
      refine contMDiffWithinAt_lineBetween
        ((((hhs.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn
          (G.smooth_edge i)) x.2 hx.2).comp x hsnd fun y hy ↦ hy.2)
        (((G.smooth_edge (eE i)).comp (hψ i).1.contMDiffOn (hψm i) x.2 hx.2).comp x hsnd
          fun y hy ↦ hy.2)
        (contMDiff_iff_contDiff.2 contDiff_fst).contMDiffAt.contMDiffWithinAt hx fun y hy ↦ ?_
      exact hψc i y.2 hy.2
  · rintro (l | i) u hu t ht
    · refine ⟨(hout _ (hloop l t)).symm, ?_⟩
      rw [hid _ (show G.curve (Sum.inl l) t ∉ _ from hloop l t)]
      show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
        ![mfderivWithin 𝓘(ℝ) (collarModel 2) (fun v ↦ (G.loop l v).proj) univ t (1 : ℝ), _]
      rw [mfderivWithin_univ]
      exact G.isFramedLinkBand.independent l t
    refine ⟨rfl, ?_⟩
    by_cases hx : G.curve (Sum.inr i) t ∈ c '' (univ ×ˢ {z | halfLineCoord z ≤ δ})
    swap
    · rw [hid _ hx]
      erw [hconst i t ht (hout _ hx) (hid _ hx _) u]
      exact G.independent_edge i t ht
    obtain ⟨j, z, w, hz, hline, -, hvel, hw⟩ := hbelow (Sum.inr i) t ht hx
    obtain ⟨z', hz', hΦz⟩ := hlow j z hz
    obtain ⟨m, hm, hmw⟩ := exists_pos_mfderiv_line (Φ.mdifferentiable (by simp)) Φ.injective
      (hlines j) (hΦ0 _) (Φ.mfderivToContinuousLinearEquiv (by simp) (P.point j, z)).injective
    have hline' : G.curve (Sum.inr (eE i)) (ψ i t) = c (P.point j, z') := by
      rw [show G.curve (Sum.inr (eE i)) (ψ i t) = h (G.curve (Sum.inr i) t) from hψc i t ht,
        hline, hin, hΦz]
    obtain ⟨a, ha⟩ := hc.exists_differential_eq (P.point j, z) (G.edge i t).2
    obtain ⟨a', ha'⟩ := hc.exists_differential_eq (P.point j, z') (G.edge (eE i) (ψ i t)).2
    have hA : ∀ e s q v, G.curve e s = c q →
        ((G.band e s).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          differential (collarModel 2) (collarModel 2) c q v →
        horizontal c (G.band e s) = v.1 := fun e s q v hs hv ↦ by
      rw [show G.band e s = (⟨c q, differential (collarModel 2) (collarModel 2) c q v⟩ :
        TangentBundle (collarModel 2) B.carrier) from Bundle.TotalSpace.ext hs (heq_of_eq hv),
        hc.horizontal_differential]
    have hang := hδ (Sum.inr i) t ht j z hline hz
    have hang' := hδ (Sum.inr (eE i)) (ψ i t) (hψm i ht) j z' hline' hz'
    rw [hA (Sum.inr i) t _ a hline ha] at hang
    rw [hA (Sum.inr (eE i)) (ψ i t) _ a' hline' ha'] at hang'
    set b : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
      mfderiv (collarModel 2) (collarModel 2) Φ (P.point j, z) a
    have hb : 0 < ⟪b.1, P.vector j⟫ := by
      have h₁ := (abs_real_inner_le_norm (b.1 - a.1) (P.vector j)).trans
        (mul_le_mul_of_nonneg_right (hnear j z a) (norm_nonneg _))
      rw [inner_sub_left] at h₁
      linarith [(abs_le.1 h₁).1, mul_nonneg (norm_nonneg a.1) (norm_nonneg (P.vector j))]
    have hb' : 0 < ⟪a'.1, P.vector j⟫ := by
      linarith [mul_nonneg (norm_nonneg a'.1) (norm_nonneg (P.vector j))]
    have hne : (1 - u) • b.1 + u • a'.1 ≠ 0 := fun h0 ↦ by
      have h1 : ⟪(1 - u) • b.1 + u • a'.1, P.vector j⟫ = 0 := by rw [h0, inner_zero_left]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
      rcases hu.1.eq_or_lt with rfl | hu0
      · linarith
      · linarith [mul_pos hu0 hb', mul_nonneg (sub_nonneg.2 hu.2) hb.le]
    have hF : ((F (Sum.inr i) (u, t)).2 :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        differential (collarModel 2) (collarModel 2) c (P.point j, z') ((1 - u) • b + u • a') := by
      refine (lineBetween_snd _ _ _).trans ?_
      show (1 - u) • (differential (collarModel 2) (collarModel 2) h (G.curve (Sum.inr i) t)
        (G.edge i t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) +
        u • (show EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) from
          (G.edge (eE i) (ψ i t)).2) = _
      rw [hline, ha, ha', hpush, hΦz]
      exact ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))).symm
    have hV : (differential (collarModel 2) (collarModel 2) h (G.curve (Sum.inr i) t)
        (G.velocity (Sum.inr i) t) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        differential (collarModel 2) (collarModel 2) c (P.point j, z') (0, m • w) := by
      rw [hline, hvel, hpush, hΦz]
      exact congrArg _ (hmw w)
    rw [hV, hF]
    refine LinearIndependent.pair_iff.2 fun r s hrs ↦ ?_
    rw [← map_smul, ← map_smul, ← map_add] at hrs
    have h2 := (injective_iff_map_eq_zero _).1
      (bijective_differential (hc.isLocalDiffeomorph _) (by simp)).1 _ hrs
    have hs : s = 0 := (smul_eq_zero.1
      (show s • ((1 - u) • b.1 + u • a'.1) = 0 by simpa using congrArg Prod.fst h2)).resolve_right
        hne
    subst hs
    have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
    have h3 := congrArg Prod.snd h2
    simp [hw0, hm.ne'] at h3
    exact ⟨h3, rfl⟩
  · rintro (l | i) t ht
    · exact (hid _ (hloop l t) _).symm
    · show ((lineBetween _ _ 0).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = _
      rw [lineBetween_zero]
      rfl
  · rintro (l | i) t ht e' t' ht' he'
    · exact congrArg (fun A : TangentBundle (collarModel 2) B.carrier ↦
        (A.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
        (G.band_eq_of_curve_eq (e := Sum.inl l) ht ht'
          ((he'.trans (hout _ (hloop l t))).symm))
    · show ((lineBetween _ _ 1).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = _
      rw [lineBetween_one _ _ (hψc i t ht)]
      exact congrArg (fun A : TangentBundle (collarModel 2) B.carrier ↦
        (A.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
        (G.band_eq_of_curve_eq (e := Sum.inr (eE i)) (hψm i ht) ht'
          ((hψc i t ht).trans he'.symm))
  · intro i u _ t ht
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, ((b : ℕ) : ℝ) = t := by
      rcases ht with rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
    have htm := arcEnd_mem_Icc b
    refine ⟨1, one_pos, ?_⟩
    rw [one_smul]
    suffices hs : h (G.edge i ((b : ℕ) : ℝ)).proj = (G.edge i ((b : ℕ) : ℝ)).proj ∧
        (differential (collarModel 2) (collarModel 2) h (G.edge i ((b : ℕ) : ℝ)).proj
          (G.edge i ((b : ℕ) : ℝ)).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          (G.edge i ((b : ℕ) : ℝ)).2 from
      (hconst i _ htm hs.1 hs.2 u).trans (hconst i _ htm hs.1 hs.2 0).symm
    by_cases hx : (G.edge i ((b : ℕ) : ℝ)).proj ∈ c '' (univ ×ˢ {z | halfLineCoord z ≤ δ})
    swap
    · exact ⟨hout _ hx, hid _ hx _⟩
    have hr : (G.edge i ((b : ℕ) : ℝ)).proj ∈ range c := image_subset_range _ _ hx
    rcases he : G.endpoint (i, b) with ⟨cp, q⟩ | e
    · exact absurd ((G.attached i b cp q he).2.2.1 ▸ hr)
        (hc.coupon_notMem cp _ ((G.label cp).portPoint_mem q))
    obtain ⟨j, hline⟩ : ∃ j, G.curve (Sum.inr i) ((b : ℕ) : ℝ) = c (P.point j, 0) := by
      rcases B.boundary_eq ▸ hG.free_mem_boundary i b e he with ⟨⟨x, z⟩, hz, e'⟩ | ⟨⟨y, z⟩, hz, e'⟩
      · cases hz
        exact absurd (show B.inFace x ∈ range c by rw [← e'] at hr; exact hr) (hc.inFace_notMem x)
      · cases hz
        obtain ⟨j, rfl⟩ := hG.mem_image y (Or.inl (mem_iUnion.2 ⟨Sum.inr i, _, htm, e'.symm⟩))
        exact ⟨j, e'.symm.trans (hc.face _).symm⟩
    obtain ⟨a, -, hv⟩ := hc.band_at_face hG (e := Sum.inr i) htm hline
    rw [← map_smul] at hv
    refine ⟨?_, ?_⟩
    · rw [show (G.edge i ((b : ℕ) : ℝ)).proj = c (P.point j, 0) from hline, hin, hΦ0]
    · rw [show (G.edge i ((b : ℕ) : ℝ)).proj = c (P.point j, 0) from hline,
        show (G.edge i ((b : ℕ) : ℝ)).2 = _ from hv, hpush, hΦ0]
      refine congrArg _ ?_
      rw [Prod.smul_mk, smul_zero]
      have hι : HasMFDerivAt (𝓡 2) (collarModel 2)
          (fun y : Y.carrier ↦ (y, (0 : EuclideanHalfSpace 1))) (P.point j)
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0) :=
        (hasMFDerivAt_id _).prodMk (hasMFDerivAt_const (0 : EuclideanHalfSpace 1) _)
      exact DFunLike.congr_fun (hasMFDerivAt_unique
        (((Φ.mdifferentiable (by simp) _).hasMFDerivAt.comp (P.point j) hι).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ (hΦ0 y).symm)) hι) (a • P.vector j)

/-- A straight collar is moved to a collar with the same parametrisation of the boundary whose
lines start in the graph, by a diffeomorphism that carries the graph to itself and is joined to the
identity by maps fixing the boundary and keeping the graph. -/
theorem exists_collarMove (hG : B.HasGraphEnds G P) {k : Y.Collar → B.carrier}
    (hk : ContMDiff (collarModel 2) (collarModel 2) ∞ k)
    (hkd : ∀ y, Injective (differential (collarModel 2) (collarModel 2) k (y, 0)))
    (hk0 : ∀ y, k (y, 0) = B.outFace y)
    (hline : ∀ j, ∀ᶠ z in 𝓝 0, k (P.point j, z) ∈ G.image) :
    ∃ (h : B.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B.carrier)
      (H : ℝ → B.carrier → B.carrier),
      IsOrientationPreserving B.orientation B.orientation h ∧
      EmbeddedRibbonGraph.IsCarriedBy h G G ∧ Continuous (uncurry H) ∧ (∀ x, H 0 x = x) ∧
      (∀ x, H 1 x = h x) ∧
      (∀ u, ∀ x ∈ (collarModel 2).boundary B.carrier, H u x = x) ∧
      (∀ u x, H u x ∈ G.image ↔ x ∈ G.image) ∧
      ∃ a > 0, ∀ q, halfLineCoord q.2 ≤ a → h (c q) = k q := by
  rcases isEmpty_or_nonempty Y.carrier with hY | hY
  · exact ⟨Diffeomorph.refl _ _ _, fun _ x ↦ x, isOrientationPreserving_id _, G.isCarriedBy_id,
      continuous_snd, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ Iff.rfl, 1, one_pos,
      fun q ↦ isEmptyElim q.1⟩
  have : Nonempty Y.Collar := ⟨(hY.some, 0)⟩
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  set O : Set Y.Collar := k ⁻¹' range c
  have hO : IsOpen O := hc.isOpenEmbedding.isOpen_range.preimage hk.continuous
  have hO0 : ∀ y, (y, (0 : EuclideanHalfSpace 1)) ∈ O := fun y ↦
    ⟨(y, 0), (hc.face y).trans (hk0 y).symm⟩
  set g : Y.Collar → Y.Collar := invFun c ∘ k
  have hg : ContMDiffOn (collarModel 2) (collarModel 2) ∞ g O :=
    hc.contMDiffOn_invFun.comp hk.contMDiffOn fun q hq ↦ hq
  have hg0 : ∀ y, g (y, 0) = (y, 0) := fun y ↦ by
    show invFun c (k (y, 0)) = _
    rw [hk0, ← hc.face, hc.invFun_apply]
  have hgd : ∀ y, Injective (mfderiv (collarModel 2) (collarModel 2) g (y, 0)) := fun y ↦ by
    have hev : c ∘ g =ᶠ[𝓝 (y, 0)] k :=
      eventually_of_mem (hO.mem_nhds (hO0 y)) fun q hq ↦ invFun_eq hq
    have h := mfderiv_comp (y, (0 : EuclideanHalfSpace 1))
      (hc.isLocalDiffeomorph.mdifferentiable (by simp) _)
      ((hg.contMDiffAt (hO.mem_nhds (hO0 y))).mdifferentiableAt (by simp))
    rw [hev.mfderiv_eq] at h
    have hi : Injective (mfderiv (collarModel 2) (collarModel 2) k (y, 0)) := hkd y
    rw [h] at hi
    exact Injective.of_comp hi
  have hgline : ∀ p ∈ range P.point, ∀ᶠ z in 𝓝 0, (g (p, z)).1 = p := by
    rintro _ ⟨j, rfl⟩
    have hcont : ContinuousAt (fun z ↦ (g (P.point j, z)).1) 0 :=
      continuous_fst.continuousAt.comp ((hg.continuousOn.continuousAt
        (hO.mem_nhds (hO0 _))).comp (continuous_const.prodMk continuous_id).continuousAt)
    have hne : ∀ᶠ z in 𝓝 (0 : EuclideanHalfSpace 1),
        (g (P.point j, z)).1 ∉ P.point '' {i | i ≠ j} := by
      refine hcont.eventually (((Set.toFinite _).image _).isClosed.isOpen_compl.mem_nhds ?_)
      show (g (P.point j, 0)).1 ∉ _
      rw [hg0]
      exact fun ⟨i, hi, e⟩ ↦ hi (P.injective_point e)
    filter_upwards [hline j, hne,
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hO.mem_nhds (hO0 (P.point j)))] with z hz hz' hzO
    obtain ⟨i, hi⟩ := (hc.mem_image_iff (g (P.point j, z))).1 (by
      rw [show c (g (P.point j, z)) = k (P.point j, z) from invFun_eq hzO]; exact hz)
    by_contra hne'
    exact hz' ⟨i, fun e ↦ hne' (by rw [← hi, e]), hi⟩
  obtain ⟨η, hη, hangle⟩ := hc.exists_height hG
  obtain ⟨Φ, H, hH, hH0, hH1, hHinj, hHbd, hHfix, hHline, ⟨a, ha, hΦg⟩, hnear⟩ :=
    exists_collarChange hO hO0 hg hg0 hgd (finite_range P.point) hgline (half_pos hη)
      (show (0 : ℝ) < 1 / 4 by norm_num)
  have hΦ0 : ∀ y, Φ (y, 0) = (y, 0) := fun y ↦ (hH1 _).symm.trans (hHbd 1 y)
  have hΦfix : ∀ q, η / 2 ≤ halfLineCoord q.2 → Φ q = q := fun q hq ↦
    (hH1 q).symm.trans (hHfix 1 q hq)
  set C : Set Y.Collar := univ ×ˢ {z | halfLineCoord z ≤ η / 2}
  have hC : IsCompact C := isCompact_univ.prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := η / 2)).image continuous_halfLineMk
      |>.of_isClosed_subset (isClosed_le continuous_halfLineCoord continuous_const) fun z hz =>
        ⟨halfLineCoord z, ⟨halfLineCoord_nonneg z, hz⟩, halfLineMk_coord z⟩)
  have hoff : ∀ q, q ∉ C → η / 2 ≤ halfLineCoord q.2 := fun q hq ↦
    le_of_not_ge fun hle ↦ hq ⟨trivial, hle⟩
  obtain ⟨T, -, hTin, -, hTout⟩ := exists_diffeomorph_extend (P := ℝ) hc.isOpenEmbedding
    hc.isLocalDiffeomorph.contMDiff
    (fun q ↦ show Bijective (differential (collarModel 2) (collarModel 2) c q) from
      bijective_differential (hc.isLocalDiffeomorph q) (by simp))
    (g := fun _ q ↦ Φ q) (Φ.contMDiff.comp contMDiff_snd) (fun _ ↦ Φ.bijective)
    (fun _ q ↦ (Φ.mfderivToContinuousLinearEquiv (by simp) q).bijective) hC
    fun _ q hq ↦ hΦfix q (hoff q hq)
  set h := T 0
  have hclosed : IsClosed (c '' C) := (hC.image hc.isOpenEmbedding.continuous).isClosed
  set H' : ℝ → B.carrier → B.carrier := fun u ↦ Function.extend c (c ∘ H u) id
  have hH'in : ∀ u q, H' u (c q) = c (H u q) := fun u q ↦
    hc.isOpenEmbedding.injective.extend_apply _ _ q
  have hH'out : ∀ u x, x ∉ c '' C → H' u x = x := fun u x hx ↦ by
    by_cases hr : x ∈ range c
    · obtain ⟨q, rfl⟩ := hr
      rw [hH'in, hHfix u q (hoff q fun hq ↦ hx ⟨q, hq, rfl⟩)]
    · exact extend_apply' _ _ _ hr
  refine ⟨h, H', fun x ↦ ?_, hc.isCarriedBy_of_collarDiffeomorph hG (Φ := Φ) (δ := η / 2)
    (fun e t ht j z hl hz ↦ hangle e t ht j z hl (hz.trans_lt (half_lt_self hη)))
    (hTin 0) (hTout 0) hΦ0 hΦfix (fun j z ↦ (congrArg Prod.fst (hH1 _)).symm.trans
      (hHline _ (mem_range_self j) 1 z)) (fun j z v ↦ hnear _ (mem_range_self j) z v),
    ?_, fun x ↦ ?_, fun x ↦ ?_, fun u x hx ↦ ?_, fun u x ↦ ?_, a, ha, fun q hq ↦ ?_⟩
  · have hnbhd : ∀ y, y ∉ c '' C → PreservesOrientationAt B.orientation B.orientation h y :=
      fun y hy ↦ (preservesOrientationAt_id _).congr
        (eventually_of_mem (hclosed.isOpen_compl.mem_nhds hy) fun p hp ↦ hTout 0 p hp)
    by_cases hx : x ∈ range c
    swap
    · exact hnbhd x fun hx' ↦ hx (image_subset_range _ _ hx')
    obtain ⟨⟨y, z⟩, rfl⟩ := hx
    have : PreconnectedSpace (EuclideanHalfSpace 1) :=
      (Surjective.denseRange fun s => ⟨_, halfLineMk_coord s⟩).preconnectedSpace
        continuous_halfLineMk
    refine PreservesOrientationAt.of_isPreconnected (x := c (y, halfLineMk η))
      ((isPreconnected_singleton.prod isPreconnected_univ :
        IsPreconnected (({y} : Set Y.carrier) ×ˢ (univ : Set (EuclideanHalfSpace 1)))).image c
          hc.isOpenEmbedding.continuous.continuousOn)
      (fun p _ ↦ h.contMDiff.contMDiffAt.of_le (by simp))
      (fun p _ ↦ (h.mfderivToContinuousLinearEquiv (by simp) p).bijective)
      ⟨(y, halfLineMk η), ⟨mem_singleton y, trivial⟩, rfl⟩ (hnbhd _ ?_)
      ⟨(y, z), ⟨mem_singleton y, trivial⟩, rfl⟩
    rintro ⟨q, ⟨-, hq⟩, he⟩
    obtain rfl := hc.isOpenEmbedding.injective he
    have hq' : halfLineCoord (halfLineMk η) ≤ η / 2 := hq
    rw [halfLineCoord_mk, max_eq_left hη.le] at hq'
    linarith
  · refine continuous_iff_continuousAt.2 fun ⟨u, x⟩ ↦ ?_
    by_cases hx : x ∈ range c
    · have hx' : (univ ×ˢ range c : Set (ℝ × B.carrier)) ∈ 𝓝 (u, x) :=
        (isOpen_univ.prod hc.isOpenEmbedding.isOpen_range).mem_nhds ⟨trivial, hx⟩
      refine ContinuousOn.continuousAt ?_ hx'
      refine (hc.isOpenEmbedding.continuous.comp_continuousOn (hH.comp_continuousOn
        (continuous_fst.continuousOn.prodMk
          (hc.contMDiffOn_invFun.continuousOn.comp continuous_snd.continuousOn
            fun p hp ↦ hp.2)))).congr ?_
      rintro ⟨v, _⟩ ⟨-, q, rfl⟩
      show H' v (c q) = c (H v (invFun c (c q)))
      rw [hH'in, hc.invFun_apply]
    · refine continuous_snd.continuousAt.congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually_mem
        (hclosed.isOpen_compl.mem_nhds fun hx' ↦ hx (image_subset_range _ _ hx'))] with p hp
      exact (hH'out p.1 p.2 hp).symm
  · by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [hH'in, hH0]
    · exact extend_apply' _ _ _ hx
  · by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [hH'in, hH1]
      exact (hTin 0 q).symm
    · have hx' : x ∉ c '' C := fun hx' ↦ hx (image_subset_range _ _ hx')
      rw [hH'out 1 x hx']
      exact (hTout 0 x hx').symm
  · rw [B.boundary_eq] at hx
    rcases hx with ⟨⟨y, z⟩, hz, rfl⟩ | ⟨⟨y, z⟩, hz, rfl⟩
    · cases hz
      exact hH'out u _ fun hx' ↦ hc.inFace_notMem y (image_subset_range _ _ hx')
    · cases hz
      show H' u (B.outFace y) = B.outFace y
      rw [← hc.face, hH'in, hHbd]
  · by_cases hx : x ∈ range c
    swap
    · rw [hH'out u x fun hx' ↦ hx (image_subset_range _ _ hx')]
    obtain ⟨⟨y, z⟩, rfl⟩ := hx
    rw [hH'in, hc.mem_image_iff, hc.mem_image_iff]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · exact ⟨j, (fst_eq_of_map_fst_eq (hH.comp (continuous_const.prodMk continuous_id))
        (hHinj u) (fun z ↦ hHline _ (mem_range_self j) u z) (hHbd u _) (hHfix u) hj.symm).symm⟩
    · obtain rfl : P.point j = y := hj
      exact ⟨j, (hHline _ (mem_range_self j) u z).symm⟩
  · obtain ⟨hqO, hqg⟩ := hΦg q hq
    rw [show h (c q) = c (Φ q) from hTin 0 q, hqg]
    exact invFun_eq hqO

end HasStraightEnds

end Bordism

end Canon

end
