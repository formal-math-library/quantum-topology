import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Modified

/-!
# Sums along a sphere with a modified piece

A modification of a piece in a box off the capped balls gives the same sum along a sphere of the
modified triples. No coupon crosses the boundary of a capped ball, as the collar shows a row.

## Main results

* `Canon.ColouredTriple.IsSphereSum.exists_modification₁`,
  `Canon.ColouredTriple.IsSphereSum.exists_modification₂`
* `Canon.ColouredTriple.IsSelfSum.exists_modification`
-/

noncomputable section

open CategoryTheory Set Function Metric
open scoped Manifold ContDiff

namespace Canon

open Skein EmbeddedRibbonGraph

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace ColouredTriple

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {X Y Y₁ Y₂ : ColouredTriple r}
  {P W : UnrolledWeightModule r} {α : ℂ}
  {f : CouponColour (UnrolledWeightModule r) [(P, true)]
    [(highestWeightModule r α, true), (W, true)]}
  {g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
    [(P, true)]}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}

namespace IsModificationWith

variable {χ : E3 → Y.manifold.carrier}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) Y.manifold.carrier}
  {θ : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  (h : Y.IsModificationWith χ f g G θ)
include h

/-- A region off the box shows the old picture. -/
theorem restrict_eq_of_disjoint {U : Set Y.manifold.carrier}
    (hU : Disjoint U (χ '' modificationBox)) :
    (RibbonPicture.ofGraph G).restrict U = (RibbonPicture.ofGraph Y.graph).restrict U := by
  have hV : U ⊆ (χ '' modificationBox)ᶜ := fun y hy => disjoint_left.1 hU hy
  have hs : G.strandsAlong (𝓡 3) id U = Y.graph.strandsAlong (𝓡 3) id U := by
    rw [← inter_eq_self_of_subset_right hV, strandsAlong_inter, strandsAlong_inter,
      h.strandsAlong_compl]
  refine Prod.ext (ribbons_restrict_eq_of_strandsAlong_eq hs) (Set.ext fun c => ?_)
  constructor
  · rintro ⟨⟨k, rfl⟩, hp⟩
    rcases h.couponsAlong_eq.subset ⟨k, rfl⟩ with ⟨k', hk⟩ | ⟨q, hq, hk⟩
    · exact ⟨⟨k', congrArg Prod.swap hk⟩, hp⟩
    · obtain ⟨p, hp⟩ := hp
      exact absurd ⟨_, drawnCoupons_mem_modificationBox f g hq p,
        congrFun (congrArg Prod.snd hk) p⟩ (disjoint_left.1 hU hp)
  · rintro ⟨⟨k, rfl⟩, hp⟩
    obtain ⟨k', hk⟩ := h.couponsAlong_eq.superset (.inl ⟨k, rfl⟩)
    exact ⟨⟨k', congrArg Prod.swap hk⟩, hp⟩

/-- A ball chart whose ball misses the box is one of the modification. -/
theorem isBallChart (hG : G.numEnds = 0) {φ : E3 → Y.manifold.carrier} (hφ : Y.IsBallChart φ)
    (hd : Disjoint (φ '' closedBall 0 4) (χ '' modificationBox)) :
    IsBallChart ⟨Y.manifold, G, hG, θ⟩ φ := by
  have hmem : ∀ v ∈ closedBall (0 : E3) 4, φ v ∈ G.image ↔ φ v ∈ Y.graph.image := fun v hv =>
    have hb := disjoint_left.1 hd (mem_image_of_mem φ hv)
    ⟨fun hm => (h.image_diff.subset ⟨hm, hb⟩).1, fun hm => (h.image_diff.superset ⟨hm, hb⟩).1⟩
  refine ⟨hφ.isLocalDiffeomorph, hφ.injective, hφ.positive,
    (hmem 0 (mem_closedBall_self (by norm_num))).2 hφ.center_mem, fun v hv hm s hs => ?_⟩
  refine (hmem (s • v) ?_).2 (hφ.star v hv ((hmem v hv).1 hm) s hs)
  rw [mem_closedBall_zero_iff] at hv ⊢
  rw [norm_smul, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans hv

/-- A row in the collar of a ball that misses the box stays. -/
theorem showsRowInCollar (hG : G.numEnds = 0) {φ : E3 → Y.manifold.carrier}
    (hrow : Y.ShowsRowInCollar φ t x)
    (hd : Disjoint (φ '' closedBall 0 4) (χ '' modificationBox)) :
    ShowsRowInCollar ⟨Y.manifold, G, hG, θ⟩ φ t x := by
  obtain ⟨Q, hQ, hQY⟩ := hrow
  refine ⟨Q, hQ, (h.restrict_eq_of_disjoint (hd.mono_left (image_mono fun v hv => ?_))).trans hQY⟩
  exact mem_closedBall_zero_iff.2 hv.2.le

end IsModificationWith

lemma image_closedBall_one_subset (φ : E3 → Y.manifold.carrier) :
    φ '' closedBall 0 1 ⊆ φ '' closedBall 0 4 :=
  image_mono (closedBall_subset_closedBall (by norm_num))

lemma image_collarShell_subset (φ : E3 → Y.manifold.carrier) :
    φ '' collarShell ⊆ φ '' closedBall 0 4 :=
  image_mono fun _ hv => mem_closedBall_zero_iff.2 hv.2.le

lemma IsBallChart.isClosed_image {φ : E3 → Y.manifold.carrier} (h : Y.IsBallChart φ) (R : ℝ) :
    IsClosed (φ '' closedBall 0 R) :=
  ((isCompact_closedBall 0 R).image h.isLocalDiffeomorph.contMDiff.continuous).isClosed

/-- A connected set that misses the collar of a ball lies in the small ball if it meets it. -/
lemma IsBallChart.subset_image_of_disjoint {φ : E3 → Y.manifold.carrier} (h : Y.IsBallChart φ)
    {S : Set Y.manifold.carrier} (hS : IsPreconnected S)
    (hd : Disjoint S (φ '' collarShell)) (hne : (S ∩ φ '' closedBall 0 1).Nonempty) :
    S ⊆ φ '' closedBall 0 1 := by
  have hopen : IsOpen (φ '' ball 0 4) := h.isLocalDiffeomorph.isOpenMap _ isOpen_ball
  have hsub : φ '' closedBall 0 1 ⊆ φ '' ball 0 4 :=
    image_mono (closedBall_subset_ball (by norm_num))
  intro y hy
  by_contra hn
  by_cases hy4 : y ∈ φ '' ball 0 4
  · obtain ⟨v, hv, rfl⟩ := hy4
    refine disjoint_left.1 hd hy ⟨v, ⟨?_, mem_ball_zero_iff.1 hv⟩, rfl⟩
    by_contra! h1
    exact hn ⟨v, mem_closedBall_zero_iff.2 h1, rfl⟩
  · obtain ⟨z, hzS, hz⟩ := hne
    obtain ⟨w, hwS, hw⟩ := hS (φ '' ball 0 4) (φ '' closedBall 0 1)ᶜ hopen
      (h.isClosed_image 1).isOpen_compl (fun w _ => (em (w ∈ φ '' closedBall 0 1)).imp
        (fun h' => hsub h') id) ⟨z, hzS, hsub hz⟩ ⟨y, hy, hn⟩
    obtain ⟨⟨v, hv, rfl⟩, hw1⟩ := hw
    refine disjoint_left.1 hd hwS ⟨v, ⟨?_, mem_ball_zero_iff.1 hv⟩, rfl⟩
    by_contra! h1
    exact hw1 ⟨v, mem_closedBall_zero_iff.2 h1, rfl⟩

/-- The square of a coupon is connected. -/
lemma isPreconnected_coupon (c : Fin Y.graph.numCoupons) :
    IsPreconnected (Y.graph.coupon c '' Icc 0 1) :=
  (convex_Icc (0 : ℝ × ℝ) 1).isPreconnected.image _
    (Y.graph.smooth_coupon c).continuous.continuousOn

namespace ShowsRowInCollar

variable {φ : E3 → Y.manifold.carrier} (h : Y.ShowsRowInCollar φ t x)
include h

/-- No coupon meets the collar. -/
theorem disjoint_coupon (c : Fin Y.graph.numCoupons) :
    Disjoint (Y.graph.coupon c '' Icc 0 1) (φ '' collarShell) := by
  obtain ⟨Q, hQ, hQY⟩ := h
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ hm
  obtain ⟨q, hq, -⟩ := (congrArg RibbonPicture.coupons hQY).subset
    (show (_, _) ∈ ((RibbonPicture.ofGraph Y.graph).restrict (φ '' collarShell)).coupons from
      ⟨⟨c, rfl⟩, ⟨p, hp⟩, hm⟩)
  exact (hQ.coupons ▸ hq : q ∈ (∅ : Set _))

end ShowsRowInCollar

/-- A coupon that meets the small ball of a collar with no coupon stays in it. -/
lemma IsBallChart.coupon_mem {φ : E3 → Y.manifold.carrier} (h : Y.IsBallChart φ)
    (hd : ∀ c, Disjoint (Y.graph.coupon c '' Icc 0 1) (φ '' collarShell))
    {c : Fin Y.graph.numCoupons} {p q : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) (hm : Y.graph.coupon c p ∈ φ '' closedBall 0 1) :
    Y.graph.coupon c q ∈ φ '' closedBall 0 1 :=
  h.subset_image_of_disjoint (isPreconnected_coupon c) (hd c)
    ⟨_, mem_image_of_mem _ hp, hm⟩ (mem_image_of_mem _ hq)

lemma notMem_closedBall_one {v : E3} (hv : v ∈ collarShell) : v ∉ closedBall (0 : E3) 1 :=
  fun h => absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hv.1)

namespace IsSphereSum

variable {φ₁ : E3 → Y₁.manifold.carrier} {φ₂ : E3 → Y₂.manifold.carrier}
  {e₁ : Y₁.manifold.carrier → X.manifold.carrier} {e₂ : Y₂.manifold.carrier → X.manifold.carrier}
  (h : IsSphereSum X Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x)
include h

/-- A point in the collar of the first ball is outside its small ball. -/
lemma collar₁ {v : E3} (hv : v ∈ collarShell) : φ₁ v ∉ φ₁ '' closedBall 0 1 := fun hm =>
  notMem_closedBall_one hv (h.chart₁.injective.mem_set_image.1 hm)

/-- A point in the collar of the second ball is outside its small ball. -/
lemma collar₂ {v : E3} (hv : v ∈ collarShell) : φ₂ v ∉ φ₂ '' closedBall 0 1 := fun hm =>
  notMem_closedBall_one hv (h.chart₂.injective.mem_set_image.1 hm)

/-- No coupon of the second piece meets its collar. -/
theorem disjoint_coupon₂ (c : Fin Y₂.graph.numCoupons) :
    Disjoint (Y₂.graph.coupon c '' Icc 0 1) (φ₂ '' collarShell) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨v, hv, hvc⟩
  have hw := sphereTurn_mem_collarShell hv
  have heq : e₁ (φ₁ (sphereTurn v)) = e₂ (Y₂.graph.coupon c p) := by
    rw [h.turn _ hw, sphereTurn_sphereTurn, hvc]
  obtain ⟨hc, -⟩ := (congrArg RibbonPicture.coupons h.exterior₂.picture).subset
    ⟨_, ⟨⟨c, rfl⟩, ⟨p, hp⟩, show Y₂.graph.coupon c p ∉ φ₂ '' closedBall 0 1 from
      hvc ▸ h.collar₂ hv⟩, rfl⟩
  obtain ⟨c₁, ⟨⟨k, hk⟩, ⟨s, hs⟩⟩, hc₁⟩ :=
    (congrArg RibbonPicture.coupons h.exterior₁.picture).superset
      (show (_, _) ∈ ((RibbonPicture.ofGraph X.graph).restrict
          (e₁ '' (φ₁ '' closedBall 0 1)ᶜ)).coupons from
        ⟨hc, ⟨p, hp⟩, φ₁ (sphereTurn v), h.collar₁ hw, heq⟩)
  subst hk
  by_cases hp1 : Y₁.graph.coupon k p ∈ φ₁ '' closedBall 0 1
  · exact hs (h.chart₁.coupon_mem h.row.disjoint_coupon hp s.2 hp1)
  · refine disjoint_left.1 (h.row.disjoint_coupon k) ⟨p, hp, rfl⟩
      ⟨sphereTurn v, hw, h.injOn₁ (h.collar₁ hw) hp1 (heq.trans ?_)⟩
    exact (congrFun (congrArg Prod.fst hc₁) ⟨p, hp⟩).symm

/-- **A modification of the first piece.** A box of the first piece off its ball gives a
modification of the sum, along the same sphere. -/
theorem exists_modification₁ (hX : X.IsCompatible) (hY : Y₁.IsCompatible)
    {χ : E3 → Y₁.manifold.carrier} (hχ : Y₁.IsModificationBox P χ)
    (hd : Disjoint (φ₁ '' closedBall 0 4) (range χ)) (hα : ∀ n : ℤ, α ≠ n) (hfg : f ≫ g = 𝟙 _)
    (hW : ∀ d, weightDegree d P → weightDegree (d - QuotientAddGroup.mk (α + r - 1)) W) :
    ∃ (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) Y₁.manifold.carrier) (hG : G.numEnds = 0)
      (θ : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (G' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) X.manifold.carrier) (hG' : G'.numEnds = 0)
      (θ' : singularHomology 1 ↥G'.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      Y₁.IsModificationWith χ f g G θ ∧ X.IsModificationWith (e₁ ∘ χ) f g G' θ' ∧
        IsSphereSum ⟨X.manifold, G', hG', θ'⟩ ⟨Y₁.manifold, G, hG, θ⟩ Y₂ φ₁ φ₂ e₁ e₂ t x := by
  have hd1 := hd.mono_left (image_closedBall_one_subset φ₁)
  have hd' := hd.mono_right (image_subset_range χ modificationBox)
  obtain ⟨G, θ, hm⟩ := hχ.exists_isModificationWith_of_weightDegree hY f g hα hfg hW
  obtain ⟨hG, -⟩ := id hm.isCompatible
  obtain ⟨G', hG', θ', hm', he⟩ := h.exterior₁.exists_modification
    (h.chart₁.isClosed_image 1)
    (fun c p hp q hq => h.chart₁.coupon_mem h.row.disjoint_coupon hp hq) hX hχ
    (fun v => disjoint_right.1 hd1 (mem_range_self v))
    (h.injOn₁.mono fun y hy => disjoint_right.1 hd1 hy)
    (fun p hp ⟨q, hq, hqe⟩ =>
      h.injOn₁ (disjoint_right.1 hd1 (image_subset_range χ _ hq)) hp hqe ▸ hq)
    hα hfg hW hG hm
  refine ⟨G, hG, θ, G', hG', θ', hm, hm', hm.isBallChart hG h.chart₁ hd', h.chart₂,
    hm.showsRowInCollar hG h.row hd', he,
    h.exterior₂.of_modification hG' hm' (disjoint_right.2 ?_),
    h.injOn₁, h.injOn₂, h.turn, h.cover, h.overlap⟩
  rintro _ ⟨v, hv, rfl⟩ hy
  obtain ⟨_, ⟨w, hw, rfl⟩, hwe⟩ := h.overlap
    ⟨mem_image_of_mem e₁ (disjoint_right.1 hd1 (mem_range_self v)), hy⟩
  exact disjoint_left.1 hd (image_collarShell_subset φ₁ ⟨w, hw, rfl⟩)
    ⟨v, (h.injOn₁ (h.collar₁ hw) (disjoint_right.1 hd1 (mem_range_self v)) hwe).symm⟩

/-- **A modification of the second piece.** Each modification of the second piece in a box off
its ball goes with one of the sum, along the same sphere. -/
theorem exists_modification₂ (hX : X.IsCompatible)
    {χ : E3 → Y₂.manifold.carrier} (hχ : Y₂.IsModificationBox P χ)
    (hd : Disjoint (φ₂ '' closedBall 0 4) (range χ)) (hα : ∀ n : ℤ, α ≠ n) (hfg : f ≫ g = 𝟙 _)
    (hW : ∀ d, weightDegree d P → weightDegree (d - QuotientAddGroup.mk (α + r - 1)) W)
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) Y₂.manifold.carrier} (hG : G.numEnds = 0)
    {θ : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hm : Y₂.IsModificationWith χ f g G θ) :
    ∃ (G' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) X.manifold.carrier) (hG' : G'.numEnds = 0)
      (θ' : singularHomology 1 ↥G'.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      X.IsModificationWith (e₂ ∘ χ) f g G' θ' ∧
        IsSphereSum ⟨X.manifold, G', hG', θ'⟩ Y₁ ⟨Y₂.manifold, G, hG, θ⟩ φ₁ φ₂ e₁ e₂ t x := by
  have hd1 := hd.mono_left (image_closedBall_one_subset φ₂)
  have hd' := hd.mono_right (image_subset_range χ modificationBox)
  obtain ⟨G', hG', θ', hm', he⟩ := h.exterior₂.exists_modification
    (h.chart₂.isClosed_image 1)
    (fun c p hp q hq => h.chart₂.coupon_mem h.disjoint_coupon₂ hp hq) hX hχ
    (fun v => disjoint_right.1 hd1 (mem_range_self v))
    (h.injOn₂.mono fun y hy => disjoint_right.1 hd1 hy)
    (fun p hp ⟨q, hq, hqe⟩ =>
      h.injOn₂ (disjoint_right.1 hd1 (image_subset_range χ _ hq)) hp hqe ▸ hq)
    hα hfg hW hG hm
  refine ⟨G', hG', θ', hm', h.chart₁, hm.isBallChart hG h.chart₂ hd', h.row,
    h.exterior₁.of_modification hG' hm' (disjoint_right.2 ?_), he,
    h.injOn₁, h.injOn₂, h.turn, h.cover, h.overlap⟩
  rintro _ ⟨v, hv, rfl⟩ hy
  obtain ⟨_, ⟨w, hw, rfl⟩, hwe⟩ := h.overlap
    ⟨hy, mem_image_of_mem e₂ (disjoint_right.1 hd1 (mem_range_self v))⟩
  rw [h.turn w hw] at hwe
  have hw' := sphereTurn_mem_collarShell hw
  exact disjoint_left.1 hd (image_collarShell_subset φ₂ ⟨_, hw', rfl⟩)
    ⟨v, (h.injOn₂ (h.collar₂ hw') (disjoint_right.1 hd1 (mem_range_self v)) hwe).symm⟩

end IsSphereSum

/-- About a projective strand off a closed set there is a box off it. -/
lemma exists_isModificationBox_off {B : Set Y.manifold.carrier} (hB : IsClosed B)
    (hp : ∃ e, Projective (Y.graph.strandColour e) ∧
      ∃ s ∈ interior (Y.graph.domain e), Y.graph.curve e s ∉ B) :
    ∃ (P : UnrolledWeightModule r) (χ : E3 → Y.manifold.carrier),
      Y.IsModificationBox P χ ∧ Disjoint B (range χ) := by
  obtain ⟨e, hP, s, hs, hsB⟩ := hp
  obtain ⟨χ, hχ, hr, -⟩ := Y.exists_isModificationBox hP hs (hB.isOpen_compl.mem_nhds hsB)
  exact ⟨_, χ, hχ, disjoint_right.2 fun y hy => hr hy⟩

namespace IsSelfSum

variable {φ₁ φ₂ : E3 → Y.manifold.carrier} {e : Y.manifold.carrier → X.manifold.carrier}
  (h : IsSelfSum X Y φ₁ φ₂ e t x)
include h

/-- A point in the collar of the first ball is outside both small balls. -/
lemma collar₁ {v : E3} (hv : v ∈ collarShell) :
    φ₁ v ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := fun hm => hm.elim
  (fun hm => notMem_closedBall_one hv (h.chart₁.injective.mem_set_image.1 hm))
  fun hm => disjoint_left.1 h.disjoint (image_collarShell_subset φ₁ ⟨v, hv, rfl⟩)
    (image_closedBall_one_subset φ₂ hm)

/-- A point in the collar of the second ball is outside both small balls. -/
lemma collar₂ {v : E3} (hv : v ∈ collarShell) :
    φ₂ v ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := fun hm => hm.elim
  (fun hm => disjoint_left.1 h.disjoint (image_closedBall_one_subset φ₁ hm)
    (image_collarShell_subset φ₂ ⟨v, hv, rfl⟩))
  fun hm => notMem_closedBall_one hv (h.chart₂.injective.mem_set_image.1 hm)

/-- No coupon meets the collar of the second ball. -/
theorem disjoint_coupon₂ (c : Fin Y.graph.numCoupons) :
    Disjoint (Y.graph.coupon c '' Icc 0 1) (φ₂ '' collarShell) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p₀, hp₀, rfl⟩ hm₀
  -- the coupon meets the collar in a point off its sides
  have hshell : IsOpen collarShell :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hopen : IsOpen ((fun y => Y.graph.coupon c (p₀.1, y)) ⁻¹' (φ₂ '' collarShell)) :=
    (h.chart₂.isLocalDiffeomorph.isOpenMap _ hshell).preimage
      ((Y.graph.smooth_coupon c).continuous.comp (by fun_prop))
  have hy₀ : p₀.2 ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    exact ⟨hp₀.1.2, hp₀.2.2⟩
  obtain ⟨y, ⟨v, hv, hvc'⟩, hy⟩ := mem_closure_iff.1 hy₀ _ hopen hm₀
  have hvc : φ₂ v = Y.graph.coupon c (p₀.1, y) := hvc'
  have hp : ((p₀.1, y) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := ⟨⟨hp₀.1.1, hy.1.le⟩, hp₀.2.1, hy.2.le⟩
  have hw := sphereTurn_mem_collarShell hv
  have heq : e (φ₁ (sphereTurn v)) = e (Y.graph.coupon c (p₀.1, y)) := by
    rw [h.turn _ hw, sphereTurn_sphereTurn, hvc]
  -- in the triple it is an inner point of a coupon
  obtain ⟨⟨k, hk⟩, -⟩ := (congrArg RibbonPicture.coupons h.exterior.picture).subset
    ⟨_, ⟨⟨c, rfl⟩, ⟨_, hp⟩, show Y.graph.coupon c (p₀.1, y) ∉
      φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 from hvc ▸ h.collar₂ hv⟩, rfl⟩
  have hmem : X.graph.coupon k (p₀.1, y) = e (φ₁ (sphereTurn v)) :=
    (congrFun (congrArg Prod.fst hk) ⟨_, hp⟩).trans heq.symm
  -- at the first collar it is a point of a strand
  rcases (h.exterior.mem_image_iff (h.collar₁ hw)).1
    (hmem ▸ .inr (mem_iUnion.2 ⟨k, _, hp, rfl⟩) : e (φ₁ (sphereTurn v)) ∈ X.graph.image)
    with hY | hY
  · obtain ⟨i, s, hs, hsY⟩ := mem_iUnion.1 hY
    obtain ⟨⟨i', s', hs', ρ, -, hd⟩, -⟩ :=
      (congrArg RibbonPicture.ribbons h.exterior.picture).subset
        ⟨_, ⟨⟨i, s, hs, 1, one_pos, rfl⟩, show Y.graph.curve i s ∉
          φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 from hsY.symm ▸ h.collar₁ hw⟩, rfl⟩
    have hX' : X.graph.curve i' s' = X.graph.coupon k (p₀.1, y) := by
      rw [hmem, ← hsY]
      exact (congrArg (fun d => d.1.proj) hd).symm
    rcases i' with l | l
    · exact X.graph.loop_notMem_coupon l s' k ⟨_, hp, hX'.symm⟩
    · by_cases h01 : s' ∈ Ioo (0 : ℝ) 1
      · exact X.graph.edge_notMem_coupon l s' h01 k ⟨_, hp, hX'.symm⟩
      · obtain ⟨b, rfl⟩ : ∃ b : Fin 2, s' = ((b : ℕ) : ℝ) := by
          change s' ∈ Icc (0 : ℝ) 1 at hs'
          rcases eq_or_lt_of_le hs'.1 with h0 | h0
          · exact ⟨0, by simp [← h0]⟩
          · exact ⟨1, by simpa using le_antisymm hs'.2 (not_lt.1 fun h1 => h01 ⟨h0, h1⟩)⟩
        obtain ⟨⟨k', q⟩, hkq⟩ := X.graph.exists_endpoint_eq_inl X.isClosed (l, b)
        obtain ⟨-, -, hat, -⟩ := X.graph.attached l b k' q hkq
        have e2 := X.graph.injOn_coupon (x₁ := (k, (p₀.1, y)))
          (x₂ := (k', (X.graph.label k').portPoint q)) hp
          ((X.graph.label k').portPoint_mem q) (hX'.symm.trans hat)
        have hy2 : y = ((X.graph.label k').portPoint q).2 := congrArg (fun z => z.2.2) e2
        rcases q with q | q <;> simp [CouponLabel.portPoint] at hy2 <;> linarith [hy.1, hy.2]
  · obtain ⟨j, q, hq, hjY⟩ := mem_iUnion.1 hY
    exact disjoint_left.1 (h.row.disjoint_coupon j) ⟨q, hq, hjY⟩ ⟨_, hw, rfl⟩

/-- **A modification of the piece.** A box of the piece off both balls gives a modification of
the self-sum, along the same sphere. -/
theorem exists_modification (hX : X.IsCompatible) (hY : Y.IsCompatible)
    {χ : E3 → Y.manifold.carrier} (hχ : Y.IsModificationBox P χ)
    (hd₁ : Disjoint (φ₁ '' closedBall 0 4) (range χ))
    (hd₂ : Disjoint (φ₂ '' closedBall 0 4) (range χ)) (hα : ∀ n : ℤ, α ≠ n) (hfg : f ≫ g = 𝟙 _)
    (hW : ∀ d, weightDegree d P → weightDegree (d - QuotientAddGroup.mk (α + r - 1)) W) :
    ∃ (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) Y.manifold.carrier) (hG : G.numEnds = 0)
      (θ : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (G' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) X.manifold.carrier) (hG' : G'.numEnds = 0)
      (θ' : singularHomology 1 ↥G'.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      Y.IsModificationWith χ f g G θ ∧ X.IsModificationWith (e ∘ χ) f g G' θ' ∧
        IsSelfSum ⟨X.manifold, G', hG', θ'⟩ ⟨Y.manifold, G, hG, θ⟩ φ₁ φ₂ e t x := by
  have hB : ∀ v, χ v ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := fun v hm => hm.elim
    (fun hm => disjoint_left.1 hd₁ (image_closedBall_one_subset φ₁ hm) (mem_range_self v))
    fun hm => disjoint_left.1 hd₂ (image_closedBall_one_subset φ₂ hm) (mem_range_self v)
  have heq : ∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1, ∀ v, e p = e (χ v) → p = χ v := by
    intro p hp v hpe
    rcases h.eq_iff p hp _ (hB v) hpe with h' | ⟨w, hw, ⟨-, hq⟩ | ⟨hq, -⟩⟩
    · exact h'
    · exact absurd (mem_range_self v) (disjoint_left.1 hd₂
        (hq ▸ image_collarShell_subset φ₂ ⟨_, sphereTurn_mem_collarShell hw, rfl⟩))
    · exact absurd (mem_range_self v)
        (disjoint_left.1 hd₁ (hq ▸ image_collarShell_subset φ₁ ⟨_, hw, rfl⟩))
  obtain ⟨G, θ, hm⟩ := hχ.exists_isModificationWith_of_weightDegree hY f g hα hfg hW
  obtain ⟨hG, -⟩ := id hm.isCompatible
  obtain ⟨G', hG', θ', hm', he⟩ := h.exterior.exists_modification
    ((h.chart₁.isClosed_image 1).union (h.chart₂.isClosed_image 1))
    (fun c p hp q hq hmem => hmem.imp (h.chart₁.coupon_mem h.row.disjoint_coupon hp hq)
      (h.chart₂.coupon_mem h.disjoint_coupon₂ hp hq)) hX hχ hB
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab; exact heq _ (hB a) b hab)
    (by rintro p hp ⟨_, ⟨v, hv, rfl⟩, hve⟩; exact ⟨v, hv, (heq p hp v hve.symm).symm⟩)
    hα hfg hW hG hm
  exact ⟨G, hG, θ, G', hG', θ', hm, hm',
    hm.isBallChart hG h.chart₁ (hd₁.mono_right (image_subset_range χ _)),
    hm.isBallChart hG h.chart₂ (hd₂.mono_right (image_subset_range χ _)), h.disjoint,
    hm.showsRowInCollar hG h.row (hd₁.mono_right (image_subset_range χ _)), he, h.turn,
    h.surjective, h.eq_iff⟩

end IsSelfSum

end ColouredTriple

end Canon

end
