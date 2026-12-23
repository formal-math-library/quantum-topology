import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.SlabClass

/-!
# The bordism class determines the 2-cell

An equivalence of the slabs of two 2-bordisms over one straight interval agrees with the
collars near the two ends, so it extends by the identity to a diffeomorphism of the surfaces, and
this is a signed map which is the identity outside a box, if it preserves orientations or there
is only one sign.

## Main results

* `TwoCell.toBord_injective`, `TwoCell.toUnorientedBord_injective`.
-/

open Set Filter Topology Function CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

open Canon.Manifold SignedSubmanifold

variable {ε : Type} [InvolutiveNeg ε]

namespace TwoBordism

section

variable {M N : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty}
  {S S' : TwoBordism M N} {a b : ℝ}

/-- A diffeomorphism of surfaces comes from a smooth map which is the identity off the surface. -/
theorem exists_map_surface (G : S.Surface ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ S'.Surface) :
    ∃ f : SurfaceAmbient → SurfaceAmbient, ContDiffOn ℝ ∞ f S.toSubmanifold.carrier ∧
      (∀ p, f (S.toSubmanifold.incl p) =
        S'.toSubmanifold.incl (((S.surfaceEquiv.trans G).trans S'.surfaceEquiv.symm) p)) ∧
      (∀ z, f (S.surfaceVal z) = S'.surfaceVal (G z)) ∧
      ∀ q ∉ S.toSubmanifold.carrier, f q = q := by
  classical
  set P := S.toSubmanifold
  set P' := S'.toSubmanifold
  let e := (S.surfaceEquiv.trans G).trans S'.surfaceEquiv.symm
  let f : SurfaceAmbient → SurfaceAmbient := fun q ↦
    if hq : q ∈ P.carrier then P'.incl (e (P.point q hq)) else q
  have hfe : ∀ p, f (P.incl p) = P'.incl (e p) := fun p ↦ by
    simp only [f, dif_pos (P.incl_mem p)]
    rfl
  refine ⟨f, P.contDiffOn_of_comp_incl ?_, hfe, fun z ↦ ?_, fun q hq ↦ dif_neg hq⟩
  · rw [show f ∘ P.incl = P'.incl ∘ e from funext hfe]
    exact P'.contMDiff_incl.comp e.contMDiff
  · rw [surfaceVal, hfe]
    show S'.surfaceVal (G (S.surfaceEquiv (S.surfaceEquiv.symm z))) = _
    rw [Diffeomorph.apply_symm_apply]

/-- The surface over the source at every height, meant below `a + 1`. -/
def IsStraight.bottomEnd (h : S.IsStraight a b) : M.toSubmanifold.Space × ℝ → S.Surface :=
  S.surfaceEquiv ∘ endPoint h.agreeOn_bottom ⟨a, lt_add_one a⟩

/-- The surface over the target at every height, meant above `b - 1`. -/
def IsStraight.topEnd (h : S.IsStraight a b) : N.toSubmanifold.Space × ℝ → S.Surface :=
  S.surfaceEquiv ∘ endPoint h.agreeOn_top ⟨b, sub_one_lt b⟩

theorem IsStraight.surfaceVal_bottomEnd (h : S.IsStraight a b) {p : M.toSubmanifold.Space × ℝ}
    (hp : p.2 < a + 1) : S.surfaceVal (h.bottomEnd p) = (p.2, M.toSubmanifold.incl p.1) :=
  (S.surfaceVal_surfaceEquiv _).trans (incl_endPoint _ _ hp)

theorem IsStraight.surfaceVal_topEnd (h : S.IsStraight a b) {p : N.toSubmanifold.Space × ℝ}
    (hp : b - 1 < p.2) : S.surfaceVal (h.topEnd p) = (p.2, N.toSubmanifold.incl p.1) :=
  (S.surfaceVal_surfaceEquiv _).trans (incl_endPoint _ _ hp)

theorem IsStraight.exists_bottomEnd_eq (h : S.IsStraight a b) {z : S.Surface}
    (hz : (S.surfaceVal z).1 < a + 1) : ∃ x, h.bottomEnd (x, (S.surfaceVal z).1) = z :=
  ⟨M.toSubmanifold.point _ ((h.mem_bottom hz).1 (S.range_surfaceVal ▸ mem_range_self z)),
    S.isEmbedding_surfaceVal.injective (h.surfaceVal_bottomEnd hz)⟩

theorem IsStraight.exists_topEnd_eq (h : S.IsStraight a b) {z : S.Surface}
    (hz : b - 1 < (S.surfaceVal z).1) : ∃ x, h.topEnd (x, (S.surfaceVal z).1) = z :=
  ⟨N.toSubmanifold.point _ ((h.mem_top hz).1 (S.range_surfaceVal ▸ mem_range_self z)),
    S.isEmbedding_surfaceVal.injective (h.surfaceVal_topEnd hz)⟩

/-- Off the slab the surfaces of two 2-bordisms which are straight over the same interval have
the same points. -/
theorem IsStraight.mem_carrier_of_notMem (h : S.IsStraight a b) (h' : S'.IsStraight a b)
    {z : S.Surface} (hz : z ∉ slabCarrier S a b) :
    S.surfaceVal z ∈ S'.toSubmanifold.carrier := by
  have hmem : S.surfaceVal z ∈ S.toSubmanifold.carrier := S.range_surfaceVal ▸ mem_range_self z
  rcases not_and_or.1 hz with hz | hz
  · have hz := not_le.1 hz
    exact (h'.mem_bottom (hz.trans (lt_add_one a))).2
      ((h.mem_bottom (hz.trans (lt_add_one a))).1 hmem)
  · have hz := not_le.1 hz
    exact (h'.mem_top ((sub_one_lt b).trans hz)).2
      ((h.mem_top ((sub_one_lt b).trans hz)).1 hmem)

open scoped Classical in
/-- A map of slabs continued to the surfaces by keeping the points outside. -/
def slabExtend (h : S.IsStraight a b) (h' : S'.IsStraight a b)
    (φ : h.slabPiece.Space → h'.slabPiece.Space) (z : S.Surface) : S'.Surface :=
  if hz : z ∈ slabCarrier S a b then h'.slabPiece.val (φ ⟨z, hz⟩)
  else S'.surfaceEquiv (S'.toSubmanifold.point _ (h.mem_carrier_of_notMem h' hz))

variable {h : S.IsStraight a b} {h' : S'.IsStraight a b}
  {φ : h.slabPiece.Space → h'.slabPiece.Space}

theorem slabExtend_val (q : h.slabPiece.Space) :
    slabExtend h h' φ (h.slabPiece.val q) = h'.slabPiece.val (φ q) :=
  dif_pos (h.slabPiece.val_mem q)

theorem surfaceVal_slabExtend_of_notMem {z : S.Surface} (hz : z ∉ slabCarrier S a b) :
    S'.surfaceVal (slabExtend h h' φ z) = S.surfaceVal z := by
  rw [slabExtend, dif_neg hz, surfaceVal_surfaceEquiv]
  rfl

theorem slabExtend_leftInverse {ψ : h'.slabPiece.Space → h.slabPiece.Space} (hψ : LeftInverse ψ φ) :
    LeftInverse (slabExtend h' h ψ) (slabExtend h h' φ) := fun z ↦ by
  by_cases hz : z ∈ slabCarrier S a b
  · obtain ⟨q, rfl⟩ : ∃ q, h.slabPiece.val q = z := ⟨⟨z, hz⟩, rfl⟩
    rw [slabExtend_val, slabExtend_val, hψ]
  · have hv := surfaceVal_slabExtend_of_notMem (h := h) (h' := h') (φ := φ) hz
    refine S.isEmbedding_surfaceVal.injective ((surfaceVal_slabExtend_of_notMem ?_).trans hv)
    show (S'.surfaceVal _).1 ∉ Icc a b
    rwa [hv]

/-- A map of slabs which agrees with the incoming collars near the boundary continues to a map
which is straight near the lower end. -/
theorem slabExtend_bottomEnd
    (hin : ∀ x, φ ∘ h.slabPiece.inIncl =ᶠ[𝓝 (x, 0)] h'.slabPiece.inIncl)
    {p : M.toSubmanifold.Space × ℝ} (hp : p.2 ≤ a) :
    slabExtend h h' φ ∘ h.bottomEnd =ᶠ[𝓝 p] h'.bottomEnd := by
  have hlow : ∀ q : M.toSubmanifold.Space × ℝ, q.2 < a →
      slabExtend h h' φ (h.bottomEnd q) = h'.bottomEnd q := fun q hq ↦ by
    refine S'.isEmbedding_surfaceVal.injective ((surfaceVal_slabExtend_of_notMem ?_).trans ?_)
    · show (S.surfaceVal _).1 ∉ Icc a b
      rw [h.surfaceVal_bottomEnd (hq.trans (lt_add_one a))]
      exact fun hc ↦ hc.1.not_gt hq
    · rw [h.surfaceVal_bottomEnd (hq.trans (lt_add_one a)),
        h'.surfaceVal_bottomEnd (hq.trans (lt_add_one a))]
  rcases hp.lt_or_eq with hp | hp
  · exact mem_of_superset ((isOpen_Iio.preimage continuous_snd).mem_nhds hp) hlow
  obtain ⟨x, s⟩ := p
  obtain rfl : s = a := hp
  have hΦ : IsInducing (Prod.map (id : M.toSubmanifold.Space → _) (climb s)) :=
    IsInducing.id.prodMap (isEmbedding_climb s).isInducing
  have hx := hin x
  rw [EventuallyEq, Filter.Eventually, hΦ.nhds_eq_comap (x, 0), mem_comap] at hx
  obtain ⟨W, hW, hWsub⟩ := hx
  have hW' : W ∈ 𝓝 ((x, s) : M.toSubmanifold.Space × ℝ) := by
    simpa [climb_eq_self_iff.2] using hW
  filter_upwards [hW', (isOpen_Iio (a := s + 1 / 4)).preimage continuous_snd |>.mem_nhds
    (show s < s + 1 / 4 by norm_num)] with q hqW hq
  rcases lt_or_ge q.2 s with hqs | hqs
  · exact hlow q hqs
  obtain ⟨r, hr⟩ := exists_climb_eq (a := s) (s := q.2) ⟨hqs, hq⟩
  have hqr : Prod.map id (climb s) (q.1, r) = q := Prod.ext rfl hr
  have heq : φ (h.slabPiece.inIncl (q.1, r)) = h'.slabPiece.inIncl (q.1, r) :=
    hWsub (show Prod.map id (climb s) (q.1, r) ∈ W from hqr.symm ▸ hqW)
  show slabExtend h h' φ (h.bottomEnd q) = h'.bottomEnd q
  rw [← hqr]
  exact (slabExtend_val (h.slabPiece.inIncl (q.1, r))).trans (congrArg h'.slabPiece.val heq)

/-- A map of slabs which agrees with the outgoing collars near the boundary continues to a map
which is straight near the upper end. -/
theorem slabExtend_topEnd
    (hout : ∀ y, φ ∘ h.slabPiece.outIncl =ᶠ[𝓝 (y, 0)] h'.slabPiece.outIncl)
    {p : N.toSubmanifold.Space × ℝ} (hp : b ≤ p.2) :
    slabExtend h h' φ ∘ h.topEnd =ᶠ[𝓝 p] h'.topEnd := by
  have hhigh : ∀ q : N.toSubmanifold.Space × ℝ, b < q.2 →
      slabExtend h h' φ (h.topEnd q) = h'.topEnd q := fun q hq ↦ by
    refine S'.isEmbedding_surfaceVal.injective ((surfaceVal_slabExtend_of_notMem ?_).trans ?_)
    · show (S.surfaceVal _).1 ∉ Icc a b
      rw [h.surfaceVal_topEnd ((sub_one_lt b).trans hq)]
      exact fun hc ↦ hc.2.not_gt hq
    · rw [h.surfaceVal_topEnd ((sub_one_lt b).trans hq),
        h'.surfaceVal_topEnd ((sub_one_lt b).trans hq)]
  rcases hp.lt_or_eq with hp | hp
  · exact mem_of_superset ((isOpen_Ioi.preimage continuous_snd).mem_nhds hp) hhigh
  obtain ⟨y, s⟩ := p
  obtain rfl : b = s := hp
  have hΦ : IsInducing (Prod.map (id : N.toSubmanifold.Space → _) (descend b)) :=
    IsInducing.id.prodMap (isEmbedding_descend b).isInducing
  have hy := hout y
  rw [EventuallyEq, Filter.Eventually, hΦ.nhds_eq_comap (y, 0), mem_comap] at hy
  obtain ⟨W, hW, hWsub⟩ := hy
  have hW' : W ∈ 𝓝 ((y, b) : N.toSubmanifold.Space × ℝ) := by
    simpa [descend_eq_self_iff.2] using hW
  filter_upwards [hW', (isOpen_Ioi (a := b - 1 / 4)).preimage continuous_snd |>.mem_nhds
    (show b - 1 / 4 < b by norm_num)] with q hqW hq
  rcases lt_or_ge b q.2 with hqs | hqs
  · exact hhigh q hqs
  have hq' : b - 1 / 4 < q.2 := hq
  obtain ⟨r, hr⟩ := exists_climb_eq (a := -b) (s := -q.2) ⟨neg_le_neg hqs, by linarith⟩
  have hqr : Prod.map id (descend b) (q.1, r) = q := Prod.ext rfl (by
    show descend b r = q.2
    simp only [climb, descend] at hr ⊢
    linarith)
  have heq : φ (h.slabPiece.outIncl (q.1, r)) = h'.slabPiece.outIncl (q.1, r) :=
    hWsub (show Prod.map id (descend b) (q.1, r) ∈ W from hqr.symm ▸ hqW)
  show slabExtend h h' φ (h.topEnd q) = h'.topEnd q
  rw [← hqr]
  exact (slabExtend_val (h.slabPiece.outIncl (q.1, r))).trans (congrArg h'.slabPiece.val heq)

/-- An equivalence of two slabs over the same interval extends to the surfaces, with straight
ends and keeping the points off the slab. -/
theorem exists_extend {h : S.IsStraight a b} {h' : S'.IsStraight a b}
    (φ : h.slabPiece.Space ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ h'.slabPiece.Space)
    (hin : ∀ x, φ ∘ h.slabPiece.inIncl =ᶠ[𝓝 (x, 0)] h'.slabPiece.inIncl)
    (hout : ∀ y, φ ∘ h.slabPiece.outIncl =ᶠ[𝓝 (y, 0)] h'.slabPiece.outIncl) :
    ∃ G : S.Surface ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ S'.Surface,
      (∀ {p}, p.2 ≤ a → G ∘ h.bottomEnd =ᶠ[𝓝 p] h'.bottomEnd) ∧
      (∀ {p}, b ≤ p.2 → G ∘ h.topEnd =ᶠ[𝓝 p] h'.topEnd) ∧
      (∀ q, G (h.slabPiece.val q) = h'.slabPiece.val (φ q)) ∧
      ∀ z ∉ slabCarrier S a b, S'.surfaceVal (G z) = S.surfaceVal z := by
  set G := slabExtend h h' φ
  have hlocal : ∀ z, IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ G z := by
    intro z
    rcases le_or_gt (S.surfaceVal z).1 a with hza | hza
    · have hlt := hza.trans_lt (lt_add_one a)
      obtain ⟨x, hx⟩ := h.exists_bottomEnd_eq hlt
      have hev := slabExtend_bottomEnd (h := h) (h' := h') (φ := φ) hin
        (p := (x, (S.surfaceVal z).1)) hza
      have hl := (isLocalDiffeomorphAt_endPoint h.agreeOn_bottom ⟨a, lt_add_one a⟩ isOpen_Iio
        (p := (x, (S.surfaceVal z).1)) hlt).comp _ _ (S.surfaceEquiv.isLocalDiffeomorph _)
      have hl' := (isLocalDiffeomorphAt_endPoint h'.agreeOn_bottom ⟨a, lt_add_one a⟩ isOpen_Iio
        (p := (x, (S.surfaceVal z).1)) hlt).comp _ _ (S'.surfaceEquiv.isLocalDiffeomorph _)
      have hG := hl.of_comp_right (hl'.congr_of_eventuallyEq hev)
      exact hx ▸ hG
    rcases le_or_gt b (S.surfaceVal z).1 with hzb | hzb
    · have hlt := (sub_one_lt b).trans_le hzb
      obtain ⟨x, hx⟩ := h.exists_topEnd_eq hlt
      have hev := slabExtend_topEnd (h := h) (h' := h') (φ := φ) hout
        (p := (x, (S.surfaceVal z).1)) hzb
      have hl := (isLocalDiffeomorphAt_endPoint h.agreeOn_top ⟨b, sub_one_lt b⟩ isOpen_Ioi
        (p := (x, (S.surfaceVal z).1)) hlt).comp _ _ (S.surfaceEquiv.isLocalDiffeomorph _)
      have hl' := (isLocalDiffeomorphAt_endPoint h'.agreeOn_top ⟨b, sub_one_lt b⟩ isOpen_Ioi
        (p := (x, (S.surfaceVal z).1)) hlt).comp _ _ (S'.surfaceEquiv.isLocalDiffeomorph _)
      have hG := hl.of_comp_right (hl'.congr_of_eventuallyEq hev)
      exact hx ▸ hG
    obtain ⟨q, rfl⟩ : ∃ q, h.slabPiece.val q = z := ⟨⟨z, hza.le, hzb.le⟩, rfl⟩
    have hq : h.slabPiece.val q ∈ h.slabPiece.inner := by
      refine ⟨h.slabPiece.val_mem q, ?_⟩
      rintro (⟨p, hp, hpq⟩ | ⟨p, hp, hpq⟩)
      · rw [← hpq] at hza
        have hp' : climb a p.2 = a := climb_eq_self_iff.2 hp
        have := surfaceVal_climb h p
        rw [show h.slabPiece.inMap p =
          endCollar h.agreeOn_bottom ⟨a, lt_add_one a⟩ (climb a) p from rfl,
          this, hp'] at hza
        exact lt_irrefl a hza
      · rw [← hpq] at hzb
        have hp' : descend b p.2 = b := descend_eq_self_iff.2 hp
        rw [show h.slabPiece.outMap p =
          endCollar h.agreeOn_top ⟨b, sub_one_lt b⟩ (descend b) p from rfl,
          surfaceVal_descend h, hp'] at hzb
        exact lt_irrefl b hzb
    have hq' : h'.slabPiece.val (φ q) ∈ h'.slabPiece.inner := by
      refine ⟨h'.slabPiece.val_mem _, ?_⟩
      rintro (⟨⟨x, t⟩, (rfl : t = 0), hx⟩ | ⟨⟨y, t⟩, (rfl : t = 0), hy⟩)
      · have := φ.injective ((hin x).self_of_nhds.trans (h'.slabPiece.val_injective hx))
        exact hq.2 (.inl ⟨(x, 0), rfl, congrArg h.slabPiece.val this⟩)
      · have := φ.injective ((hout y).self_of_nhds.trans (h'.slabPiece.val_injective hy))
        exact hq.2 (.inr ⟨(y, 0), rfl, congrArg h.slabPiece.val this⟩)
    have hcomp : G ∘ h.slabPiece.val = h'.slabPiece.val ∘ φ := funext slabExtend_val
    have hl := h.slabPiece.isLocalDiffeomorphAt_val hq
    have hl' : IsLocalDiffeomorphAt (collarModel 1) (collarModel 1) ∞ (h'.slabPiece.val ∘ φ) q :=
      (φ.isLocalDiffeomorph q).comp _ _ (h'.slabPiece.isLocalDiffeomorphAt_val hq')
    have hG := hl.of_comp_right (h := G) (hcomp ▸ hl')
    exact hG
  exact ⟨Manifold.diffeomorphOfBijectiveLocal G hlocal
    ⟨(slabExtend_leftInverse φ.symm_apply_apply).injective,
      (slabExtend_leftInverse φ.apply_symm_apply).surjective⟩,
    slabExtend_bottomEnd hin, slabExtend_topEnd hout, slabExtend_val,
    fun z hz ↦ surfaceVal_slabExtend_of_notMem hz⟩

/-- Over empty ends a 2-bordism has no points of very small or very large time. -/
theorem exists_time_bound (S : TwoBordism M N) :
    ∃ R, ∀ q ∈ S.toSubmanifold.carrier, |q.2.1| ≤ R := by
  obtain ⟨δ, hδ, hl⟩ := S.exists_left
  obtain ⟨R, hr⟩ := S.exists_right
  refine ⟨max R 0, fun q hq ↦ abs_le.2 ⟨?_, ?_⟩⟩ <;> by_contra hc
  · exact ((hl q ⟨trivial, show q.2.1 < δ by linarith [le_max_right R 0], trivial⟩).1.1 hq).2.2
  · exact ((hr q ⟨trivial, show R < q.2.1 by linarith [le_max_left R 0], trivial⟩).1.1 hq).2.2

/-- 2-bordisms straight over one interval are equivalent when signed maps give a diffeomorphism
of the surfaces and its inverse, fixing the points off the slab. -/
theorem IsStraight.isEquivalent_of_surface (h : S.IsStraight a b) (h' : S'.IsStraight a b)
    (G : S.Surface ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ S'.Surface)
    {f g : SurfaceAmbient → SurfaceAmbient}
    (hf : IsSignedMap f S.toSubmanifold S'.toSubmanifold)
    (hg : IsSignedMap g S'.toSubmanifold S.toSubmanifold)
    (hfG : ∀ z, f (S.surfaceVal z) = S'.surfaceVal (G z))
    (hgG : ∀ z, g (S'.surfaceVal z) = S.surfaceVal (G.symm z))
    (hout : ∀ z ∉ slabCarrier S a b, S'.surfaceVal (G z) = S.surfaceVal z) :
    S.IsEquivalent S' := by
  obtain ⟨R₁, hR₁⟩ := S.exists_time_bound
  obtain ⟨R₂, hR₂⟩ := S'.exists_time_bound
  set R := max (max R₁ R₂) (max |a| |b|) with hRdef
  have hS : ∀ {T : TwoBordism M N} {q}, q ∈ T.toSubmanifold.carrier → ∃ z, T.surfaceVal z = q :=
    fun {T q} hq ↦ mem_range.1 (T.range_surfaceVal.symm ▸ hq)
  have hheight : ∀ q : SurfaceAmbient, q ∈ exterior R → |q.2.1| ≤ max R₁ R₂ → q.1 ∉ Icc a b := by
    intro q hq hqt hc
    rcases hq with hq | hq
    · have := abs_le_max_abs_abs hc.1 hc.2
      linarith [le_max_right (max R₁ R₂) (max |a| |b|)]
    · linarith [le_max_left (max R₁ R₂) (max |a| |b|)]
  refine ⟨R, f, g, hf, hg, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hS hq
    rw [hfG, hgG, Diffeomorph.symm_apply_apply]
  · obtain ⟨z, rfl⟩ := hS hq
    rw [hgG, hfG, Diffeomorph.apply_symm_apply]
  · obtain ⟨z, rfl⟩ := hS hq.1
    rw [hfG, id, hout z (hheight _ hq.2 ((hR₁ _ hq.1).trans (le_max_left _ _)))]
  · obtain ⟨z, rfl⟩ := hS hq.1
    have hz := hheight _ hq.2 ((hR₂ _ hq.1).trans (le_max_right _ _))
    obtain ⟨w, hw⟩ := hS (h'.mem_carrier_of_notMem h hz)
    have hGw : G w = z := S'.isEmbedding_surfaceVal.injective
      ((hout w (show (S.surfaceVal w).1 ∉ Icc a b by rwa [hw])).trans hw)
    rw [hgG, id, ← hGw, Diffeomorph.symm_apply_apply, hout w
      (show (S.surfaceVal w).1 ∉ Icc a b by rwa [hw])]

/-- A diffeomorphism of surfaces with one sign comes from a signed map. -/
theorem exists_signedMap_of_subsingleton [Subsingleton ε]
    (G : S.Surface ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ S'.Surface) :
    ∃ f : SurfaceAmbient → SurfaceAmbient,
      IsSignedMap f S.toSubmanifold S'.toSubmanifold ∧
      ∀ z, f (S.surfaceVal z) = S'.surfaceVal (G z) :=
  let ⟨f, hf, hfe, hfG, _⟩ := exists_map_surface G
  ⟨f, isSignedMap_of_subsingleton hf hfe fun p ↦
    (bijective_differential (Diffeomorph.isLocalDiffeomorph _ p) (by simp)).1, hfG⟩

/-- With one sign, 2-bordisms with equivalent slabs are equivalent. -/
theorem IsStraight.isEquivalent_of_slabPiece [Subsingleton ε] (h : S.IsStraight a b)
    (h' : S'.IsStraight a b)
    (he : UnorientedBordism.IsEquivalent
      (h.slabPiece.toUnorientedBordism (X := M.curve) (Y := N.curve))
      (h'.slabPiece.toUnorientedBordism (X := M.curve) (Y := N.curve))) : S.IsEquivalent S' := by
  obtain ⟨φ, hin, hout⟩ := he
  obtain ⟨G, -, -, -, hG⟩ := exists_extend (h := h) (h' := h') φ hin hout
  obtain ⟨f, hf, hfG⟩ := exists_signedMap_of_subsingleton G
  obtain ⟨g, hg, hgG⟩ := exists_signedMap_of_subsingleton G.symm
  exact h.isEquivalent_of_surface h' G hf hg hfG hgG hG

end

variable {M N : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty}
  {S S' : TwoBordism M N} {a b : ℝ}

/-- A diffeomorphism of surfaces which preserves orientation comes from a signed map which is the
identity off the surface. -/
theorem exists_signedMap (G : S.Surface ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ S'.Surface)
    (hG : IsOrientationPreserving S.surfaceOrientation S'.surfaceOrientation G) :
    ∃ f : SurfaceAmbient → SurfaceAmbient,
      IsSignedMap f S.toSubmanifold S'.toSubmanifold ∧
      (∀ z, f (S.surfaceVal z) = S'.surfaceVal (G z)) ∧
      ∀ q ∉ S.toSubmanifold.carrier, f q = q := by
  obtain ⟨f, hf, hfe, hfG, hf₀⟩ := exists_map_surface G
  let e := (S.surfaceEquiv.trans G).trans S'.surfaceEquiv.symm
  have he : IsOrientationPreserving (-S.toSubmanifold.orientation)
      (-S'.toSubmanifold.orientation) e :=
    S'.isOrientationPreserving_surfaceEquiv.symm_diffeomorph.comp
      (hG.comp S.isOrientationPreserving_surfaceEquiv (G.mdifferentiable (by simp))
        (S.surfaceEquiv.mdifferentiable (by simp)))
      (S'.surfaceEquiv.symm.mdifferentiable (by simp))
      ((G.mdifferentiable (by simp)).comp (S.surfaceEquiv.mdifferentiable (by simp)))
  exact ⟨f,
    isSignedMap_of_isOrientationPreserving hf hfe (isOrientationPreserving_neg_neg_iff.1 he),
    hfG, hf₀⟩

/-- An equivalence of two slabs over the same interval extends to the surfaces. -/
theorem exists_extend_diffeomorph (h : S.IsStraight a b) (h' : S'.IsStraight a b)
    (he : Bordism.IsEquivalent h.slab.toBordism h'.slab.toBordism) :
    ∃ G : S.Surface ≃ₘ^∞⟮collarModel 1, collarModel 1⟯ S'.Surface,
      IsOrientationPreserving S.surfaceOrientation S'.surfaceOrientation G ∧
      ∀ z ∉ slabCarrier S a b, S'.surfaceVal (G z) = S.surfaceVal z := by
  obtain ⟨φ, hφ, hin, hout⟩ := he
  obtain ⟨G, hbot, htop, hval, hG⟩ := exists_extend (h := h) (h' := h') φ hin hout
  refine ⟨G, fun z ↦ ?_, hG⟩
  rcases le_or_gt (S.surfaceVal z).1 a with hza | hza
  · have hlt := hza.trans_lt (lt_add_one a)
    obtain ⟨x, hx⟩ := h.exists_bottomEnd_eq hlt
    have hev := hbot (p := (x, (S.surfaceVal z).1)) hza
    have hl := (isLocalDiffeomorphAt_endPoint h.agreeOn_bottom ⟨a, lt_add_one a⟩ isOpen_Iio
      (p := (x, (S.surfaceVal z).1)) hlt).comp _ _ (S.surfaceEquiv.isLocalDiffeomorph _)
    have ho := PreservesOrientationAt.of_comp_right (f := h.bottomEnd) (g := G)
      (preservesOrientationAt_surfaceEquiv_endPoint h.agreeOn_bottom _ isOpen_Iio
        (q := (x, (S.surfaceVal z).1)) hlt)
      ((preservesOrientationAt_surfaceEquiv_endPoint h'.agreeOn_bottom _ isOpen_Iio
        (q := (x, (S.surfaceVal z).1)) hlt).congr
        hev) (G.mdifferentiable (by simp) _) (hl.mdifferentiableAt (by simp))
    exact hx ▸ ho
  rcases le_or_gt b (S.surfaceVal z).1 with hzb | hzb
  · have hlt := (sub_one_lt b).trans_le hzb
    obtain ⟨x, hx⟩ := h.exists_topEnd_eq hlt
    have hev := htop (p := (x, (S.surfaceVal z).1)) hzb
    have hl := (isLocalDiffeomorphAt_endPoint h.agreeOn_top ⟨b, sub_one_lt b⟩ isOpen_Ioi
      (p := (x, (S.surfaceVal z).1)) hlt).comp _ _ (S.surfaceEquiv.isLocalDiffeomorph _)
    have ho := PreservesOrientationAt.of_comp_right (f := h.topEnd) (g := G)
      (preservesOrientationAt_surfaceEquiv_endPoint h.agreeOn_top _ isOpen_Ioi
        (q := (x, (S.surfaceVal z).1)) hlt)
      ((preservesOrientationAt_surfaceEquiv_endPoint h'.agreeOn_top _ isOpen_Ioi
        (q := (x, (S.surfaceVal z).1)) hlt).congr
        hev) (G.mdifferentiable (by simp) _) (hl.mdifferentiableAt (by simp))
    exact hx ▸ ho
  obtain ⟨q, rfl⟩ : ∃ q, h.slab.val q = z := ⟨⟨z, hza.le, hzb.le⟩, rfl⟩
  refine PreservesOrientationAt.of_comp_right (h.slab.isOrientationPreserving_val q) (g := G)
    (PreservesOrientationAt.congr (PreservesOrientationAt.comp (g := h'.slab.val)
      (h'.slab.isOrientationPreserving_val (φ q)) (hφ q)
      ((h'.slab.contMDiff_val _).mdifferentiableAt (by simp))
      (φ.mdifferentiable (by simp) q)) (.of_forall fun r ↦ hval r))
    (G.mdifferentiable (by simp) _) ((h.slab.contMDiff_val _).mdifferentiableAt (by simp))

/-- 2-bordisms with equivalent slabs are equivalent. -/
theorem IsStraight.isEquivalent_of_slab (h : S.IsStraight a b) (h' : S'.IsStraight a b)
    (he : Bordism.IsEquivalent h.slab.toBordism h'.slab.toBordism) : S.IsEquivalent S' := by
  obtain ⟨G, hG, hout⟩ := exists_extend_diffeomorph h h' he
  obtain ⟨f, hf, hfG, -⟩ := exists_signedMap G hG
  obtain ⟨g, hg, hgG, -⟩ := exists_signedMap G.symm hG.symm_diffeomorph
  exact h.isEquivalent_of_surface h' G hf hg hfG hgG hout

end TwoBordism

/-- A 2-cell between closed oriented Moore bordisms is determined by its bordism class. -/
theorem TwoCell.toBord_injective
    {M N : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty} :
    Injective (TwoCell.toBord (M := M) (N := N)) := by
  intro x y hxy
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨S', rfl⟩ := y.exists_rep
  obtain ⟨a, b, -, -, h⟩ := S.exists_isStraight 0
  obtain ⟨a', b', -, -, h'⟩ := S'.exists_isStraight 0
  have H := h.mono (min_le_left a a') (le_max_left b b')
  have H' := h'.mono (min_le_right a a') (le_max_right b b')
  rw [TwoCell.toBord_mk H, TwoCell.toBord_mk H'] at hxy
  exact TwoCell.mk_eq_mk_iff.2 (H.isEquivalent_of_slab H' (Bord.homMk_eq_iff.1 hxy))

/-- A 2-cell between closed Moore bordisms with one sign is determined by its
class of bordisms without orientation. -/
theorem TwoCell.toUnorientedBord_injective [Subsingleton ε]
    {M N : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty} :
    Injective (TwoCell.toUnorientedBord (M := M) (N := N)) := by
  intro x y hxy
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨S', rfl⟩ := y.exists_rep
  obtain ⟨a, b, -, -, h⟩ := S.exists_isStraight 0
  obtain ⟨a', b', -, -, h'⟩ := S'.exists_isStraight 0
  have H := h.mono (min_le_left a a') (le_max_left b b')
  have H' := h'.mono (min_le_right a a') (le_max_right b b')
  rw [TwoCell.toUnorientedBord_mk H, TwoCell.toUnorientedBord_mk H'] at hxy
  exact TwoCell.mk_eq_mk_iff.2 (H.isEquivalent_of_slabPiece H' (UnorientedBord.homMk_eq_iff.1 hxy))

end Canon
