/-
A handle and a reversed handle, read on the folded cylinder of a surface with two pairs of circles.
-/
import Canon.Bordism.Reverse
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Exchange.FoldSurface

/-!
# A handle and a reversed handle on the folded cylinder

Let two pairs of circles of `U` be glued in both orders, so that the square commutes.  The handle
space of the second gluing of one order, followed by that of the other order read backwards, is
covered by the folded cylinder of `U`: by the first space up to the height `1`, by the second from
there on.  Two points have one image exactly when they are related by the seams.

## Main definitions

* `BordismPresentation.ModularFunctor.piecesMap`: the map on the folded cylinder.

## Main results

* `BordismPresentation.ModularFunctor.piecesMap_eq_iff`, `continuousOn_piecesMap`,
  `surjOn_piecesMap`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface Metric Set Function

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {U : ParametrizedSurface}

/-- A point has at most one corresponding point. -/
theorem Corresponds.unique {a c : U.index} (hac : a ≠ c) {x y y' : U.surface.carrier}
    (h : Corresponds U a c x y) (h' : Corresponds U a c x y') : y = y' := by
  obtain ⟨i, j, z, hz, hij, h1, h2⟩ := h.exists_pair
  obtain ⟨i', j', z', hz', hij', h1', h2'⟩ := h'.exists_pair
  obtain ⟨rfl, rfl⟩ := disc_eq_disc_imp hz hz' (h1.symm.trans h1')
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hij' with ⟨e, rfl⟩ | ⟨e, rfl⟩
  exacts [h2.trans h2'.symm, absurd e hac, absurd e.symm hac, h2.trans h2'.symm]

/-- Corresponding points lie in the closed discs of their circles. -/
theorem Corresponds.mem {a c : U.index} {x y : U.surface.carrier} (h : Corresponds U a c x y) :
    x ∈ U.disc a '' closedBall 0 1 ∪ U.disc c '' closedBall 0 1 := by
  obtain ⟨i, j, z, hz, hij, rfl, -⟩ := h.exists_pair
  rcases hij with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [Or.inl ⟨z, hz, rfl⟩, Or.inr ⟨z, hz, rfl⟩]

/-- Seam partners correspond. -/
theorem corresponds_of_seam {a c : U.index} {x y : U.surface.carrier}
    (h : U.Seam a c x y ∨ U.Seam a c y x) : Corresponds U a c x y := by
  rcases h with ⟨w, hw, h1, h2⟩ | ⟨w, hw, h1, h2⟩
  · exact ⟨w, sphere_subset_closedBall hw, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨w, sphere_subset_closedBall hw, Or.inr ⟨h2, h1⟩⟩

/-- A closed disc lies off the open caps of two other circles. -/
theorem disc_mem_pairBody {i a c : U.index} (ha : i ≠ a) (hc : i ≠ c) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : U.disc i z ∈ pairBody U a c := by
  rintro (⟨w, hw, e⟩ | ⟨w, hw, e⟩)
  exacts [ha (disc_eq_disc_imp hz (ball_subset_closedBall hw) e.symm).1,
    hc (disc_eq_disc_imp hz (ball_subset_closedBall hw) e.symm).1]

/-- The pair bodies are closed. -/
theorem isClosed_pairBody (U : ParametrizedSurface) (a c : U.index) :
    IsClosed (pairBody U a c) := by
  obtain ⟨D, hD, hDe, -⟩ := exists_extendedDiscs U
  have h : ∀ i, IsOpen (U.disc i '' ball (0 : ℂ) 1) := fun i => by
    rw [← image_congr fun z hz => hDe i (ball_subset_closedBall hz)]
    exact (hD i).isOpenMap _ isOpen_ball
  exact ((h a).union (h c)).isClosed_compl

section Side

variable {S T : ParametrizedSurface} {a c b d : U.index} {b' d' : S.index}
  {G : Gluing U a c S} {G' : Gluing S b' d' T} {X : SmoothModel S} {Y : SmoothModel T}
  {B : BordismB X.surface Y.surface} {q : X.surface.carrier × ℝ → B.carrier} {r : ℝ}

/-- The top of a handle space in the continued gluing map. -/
theorem IsHandleMap.top_cappedMap (hq : IsHandleMap G' X Y B q r) {w : S.surface.carrier}
    (hw : w ∈ pairBody S b' d') : q (X.homeo w, 1) = B.outEnd (Y.homeo (cappedMap G' w)) := by
  rw [pairBody_eq G'] at hw
  rcases hw with hw | hw
  · rw [hq.top_body w hw, cappedMap_of_mem_body G' hw]
  · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hw
    rw [cappedMap_disc G' j hz]
    exact hq.top_disc j z hz

/-- A point which is off the open caps of both pairs goes off those of the second pair. -/
theorem mapsTo_cappedMap (hb : G.keep b' = b) (hd : G.keep d' = d) :
    MapsTo (cappedMap G) (pairBody U a c ∩ pairBody U b d) (pairBody S b' d') := by
  rintro x ⟨hx, hx'⟩ h
  have hsub : ∀ j : S.index, ∀ z ∈ ball (0 : ℂ) 1, cappedMap G x = S.disc j z →
      x = U.disc (G.keep j) z := fun j z hz e => by
    have hz' := ball_subset_closedBall hz
    have hm : U.disc (G.keep j) z ∈ pairBody U a c :=
      disc_mem_pairBody (keep_ne_glued G j).1 (keep_ne_glued G j).2 hz'
    rw [← cappedMap_disc G j hz', cappedMap_eq_iff G hx hm] at e
    refine e.resolve_right fun h => ?_
    rcases (corresponds_of_seam h).symm.mem with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    exacts [(keep_ne_glued G j).1 (disc_eq_disc_imp hz' hw e.symm).1,
      (keep_ne_glued G j).2 (disc_eq_disc_imp hz' hw e.symm).1]
  rcases h with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
  · exact hx' (Or.inl ⟨z, hz, hb ▸ (hsub b' z hz e.symm).symm⟩)
  · exact hx' (Or.inr ⟨z, hz, hd ▸ (hsub d' z hz e.symm).symm⟩)

/-- What a handle map over a continued gluing identifies. -/
theorem IsHandleMap.apply_cappedMap_eq_iff (hq : IsHandleMap G' X Y B q r) (hb : G.keep b' = b)
    (hd : G.keep d' = d) {x x' : U.surface.carrier} (hx : x ∈ pairBody U a c)
    (hx' : x' ∈ pairBody U a c) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    q (X.homeo (cappedMap G x), t) = q (X.homeo (cappedMap G x'), t') ↔
      t = t' ∧ (x = x' ∨ (U.Seam a c x x' ∨ U.Seam a c x' x) ∨
        t = 1 ∧ Corresponds U b d x x') := by
  subst hb hd
  rw [hq.eq_iff _ ⟨trivial, ht⟩ _ ⟨trivial, ht'⟩]
  have hr : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → seamReflection z ∈ closedBall (0 : ℂ) 1 :=
    fun hz => by simpa [norm_seamReflection] using hz
  have hof : ∀ {x}, x ∈ pairBody U a c → ∀ {j : S.index} {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 →
      X.homeo (cappedMap G x) = X.disc j z → x = U.disc (G.keep j) z := fun {x} hx {j z} hz e => by
    have hj := keep_ne_glued G j
    have hm : U.disc (G.keep j) z ∈ pairBody U a c := disc_mem_pairBody hj.1 hj.2 hz
    have e' := X.homeo.injective e
    rw [← cappedMap_disc G j hz, cappedMap_eq_iff G hx hm] at e'
    refine e'.resolve_right fun h => ?_
    rcases (corresponds_of_seam h).symm.mem with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    exacts [hj.1 (disc_eq_disc_imp hz hw e.symm).1, hj.2 (disc_eq_disc_imp hz hw e.symm).1]
  constructor
  · rintro (e | ⟨rfl, rfl, h⟩)
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact ⟨e2, ((cappedMap_eq_iff G hx hx').1 (X.homeo.injective e1)).imp id Or.inl⟩
    · refine ⟨rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
      rcases h with ⟨z, hz, h1, h2⟩ | ⟨z, hz, h1, h2⟩
      · exact ⟨z, hz, Or.inl ⟨hof hx hz h1, hof hx' (hr hz) h2⟩⟩
      · exact ⟨z, hz, Or.inr ⟨hof hx (hr hz) h2, hof hx' hz h1⟩⟩
  · rintro ⟨rfl, h⟩
    rcases h with h | h | ⟨rfl, z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl (by rw [h])
    · exact Or.inl (by rw [(cappedMap_eq_iff G hx hx').2 (Or.inr h)])
    all_goals
      rw [cappedMap_disc G b' hz, cappedMap_disc G d' (hr hz)]
    · exact Or.inr ⟨rfl, rfl, Or.inl ⟨z, hz, rfl, rfl⟩⟩
    · exact Or.inr ⟨rfl, rfl, Or.inr ⟨z, hz, rfl, rfl⟩⟩

end Side

variable {S₁ S₂ T : ParametrizedSurface} {a c b d : U.index} {b₁ d₁ : S₁.index}
  {a₂ c₂ : S₂.index} {G₁ : Gluing U a c S₁} {G₁₂ : Gluing S₁ b₁ d₁ T} {G₂ : Gluing U b d S₂}
  {G₂₁ : Gluing S₂ a₂ c₂ T} {X₁ : SmoothModel S₁} {X₂ : SmoothModel S₂} {Y : SmoothModel T}
  {B₁ : BordismB X₁.surface Y.surface} {B₂ : BordismB X₂.surface Y.surface}
  {Z : BordismB X₁.surface X₂.surface} {j₁ : B₁.carrier → Z.carrier}
  {j₂ : (BordismB.reverse B₂).carrier → Z.carrier} {q₁ : X₁.surface.carrier × ℝ → B₁.carrier}
  {q₂ : X₂.surface.carrier × ℝ → B₂.carrier} {r₁ r₂ : ℝ}

open Classical in
/-- The map of the folded cylinder of `U` by the two spaces. -/
def piecesMap (G₁ : Gluing U a c S₁) (G₂ : Gluing U b d S₂) (X₁ : SmoothModel S₁)
    (X₂ : SmoothModel S₂) {Z : Type*} (p₁ : X₁.surface.carrier × ℝ → Z)
    (p₂ : X₂.surface.carrier × ℝ → Z) (p : U.surface.carrier × ℝ) : Z :=
  if p.2 ≤ 1 ∧ p.1 ∈ pairBody U a c then p₁ (X₁.homeo (cappedMap G₁ p.1), p.2)
  else p₂ (X₂.homeo (cappedMap G₂ p.1), 2 - p.2)

section Square

variable (hkeep : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
  (hfun : ∀ x ∈ U.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
  (hb : G₁.keep b₁ = b) (hd : G₁.keep d₁ = d) (ha : G₂.keep a₂ = a) (hc : G₂.keep c₂ = c)

include hkeep hfun hb hd

/-- Off all four open caps the two ways to the glued surface agree. -/
theorem cappedMap_square {x : U.surface.carrier} (hx : x ∈ pairBody U a c)
    (hx' : x ∈ pairBody U b d) :
    cappedMap G₁₂ (cappedMap G₁ x) = cappedMap G₂₁ (cappedMap G₂ x) := by
  rw [pairBody_eq G₁] at hx
  have hmb : ∀ {S S' : ParametrizedSurface} {i i' : S.index} (G : Gluing S i i' S') {x},
      x ∈ S.body → G.toFun x ∈ S'.body := fun G x hx => G.image_body ▸ mem_image_of_mem _ hx
  rcases hx with hx | hx
  · rw [cappedMap_of_mem_body G₁ hx, cappedMap_of_mem_body G₂ hx,
      cappedMap_of_mem_body G₁₂ (hmb G₁ hx), cappedMap_of_mem_body G₂₁ (hmb G₂ hx), hfun x hx]
  · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
    by_cases hj : j = b₁ ∨ j = d₁
    · rw [← ball_union_sphere] at hz
      rcases hz with hz | hz
      · refine absurd ?_ hx'
        rcases hj with rfl | rfl
        exacts [Or.inl ⟨z, hz, hb ▸ rfl⟩, Or.inr ⟨z, hz, hd ▸ rfl⟩]
      · have hm := disc_mem_body_of_mem_sphere (S := U) (G₁.keep j) hz
        rw [cappedMap_of_mem_body G₁ hm, cappedMap_of_mem_body G₂ hm,
          cappedMap_of_mem_body G₁₂ (hmb G₁ hm), cappedMap_of_mem_body G₂₁ (hmb G₂ hm), hfun _ hm]
    · obtain ⟨k, rfl⟩ : j ∈ range G₁₂.keep := by
        rw [G₁₂.range_keep]
        simpa using hj
      rw [cappedMap_disc G₁ _ hz, hkeep, cappedMap_disc G₂ _ hz, cappedMap_disc G₁₂ _ hz,
        cappedMap_disc G₂₁ _ hz]

omit hfun hkeep in
/-- Every point of the glued surface comes from a point off all four open caps. -/
theorem exists_cappedMap_eq (y : T.surface.carrier) :
    ∃ x ∈ pairBody U a c ∩ pairBody U b d, cappedMap G₁₂ (cappedMap G₁ x) = y := by
  obtain ⟨w, hw, rfl⟩ := surjOn_cappedMap G₁₂ (mem_univ y)
  obtain ⟨x, hx, rfl⟩ := surjOn_cappedMap G₁ (mem_univ w)
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  subst hb hd
  rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    <;> rw [cappedMap_disc G₁ _ (ball_subset_closedBall hz)] at hw
  exacts [hw (Or.inl ⟨z, hz, rfl⟩), hw (Or.inr ⟨z, hz, rfl⟩)]

variable (hg : BordismB.IsGluing B₁ (BordismB.reverse B₂) Z j₁ j₂)
  (hq₁ : IsHandleMap G₁₂ X₁ Y B₁ q₁ r₁) (hq₂ : IsHandleMap G₂₁ X₂ Y B₂ q₂ r₂)

include ha hc hg hq₁ hq₂

/-- At the height `1` off all open caps the two pieces agree. -/
theorem seam_cappedMap {x : U.surface.carrier} (hx : x ∈ pairBody U a c)
    (hx' : x ∈ pairBody U b d) :
    j₁ (q₁ (X₁.homeo (cappedMap G₁ x), 1)) = j₂ (q₂ (X₂.homeo (cappedMap G₂ x), 1)) := by
  rw [hq₁.top_cappedMap (mapsTo_cappedMap hb hd ⟨hx, hx'⟩),
    hq₂.top_cappedMap (mapsTo_cappedMap ha hc ⟨hx', hx⟩),
    cappedMap_square hkeep hfun hb hd hx hx']
  exact (hg.eq_iff _ _).2 ⟨_, rfl, rfl⟩

omit hkeep hfun hb hd ha hc hg hq₁ hq₂ in
/-- The lower piece covers the part below the height `1`. -/
theorem piecesMap_of_le {p : U.surface.carrier × ℝ} (ht : p.2 ≤ 1) (hx : p.1 ∈ pairBody U a c) :
    piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) p =
      j₁ (q₁ (X₁.homeo (cappedMap G₁ p.1), p.2)) :=
  if_pos ⟨ht, hx⟩

/-- The upper piece covers the part above the height `1`. -/
theorem piecesMap_of_ge {p : U.surface.carrier × ℝ} (ht : 1 ≤ p.2) (hx : p.1 ∈ pairBody U b d) :
    piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) p =
      j₂ (q₂ (X₂.homeo (cappedMap G₂ p.1), 2 - p.2)) := by
  rw [piecesMap]
  split_ifs with h
  · obtain ⟨y, t⟩ := p
    obtain rfl : t = 1 := le_antisymm h.1 ht
    show j₁ (q₁ _) = j₂ (q₂ _)
    rw [seam_cappedMap hkeep hfun hb hd ha hc hg hq₁ hq₂ h.2 hx]
    norm_num
  · rfl

omit hkeep hfun ha hc hg hq₁ hq₂ in
/-- Of a folded point one of the two rules applies. -/
theorem foldedCylinder_cases {p : U.surface.carrier × ℝ} (hp : p ∈ foldedCylinder U a c b d) :
    (p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 ∈ pairBody U a c) ∨
      (p.2 ∈ Icc (1 : ℝ) 2 ∧ p.1 ∈ pairBody U b d) := by
  obtain ⟨⟨h0, h2⟩, hl, hu⟩ := hp
  rcases lt_trichotomy p.2 1 with h | h | h
  · exact Or.inl ⟨⟨h0, h.le⟩, hl h⟩
  · by_cases hx : p.1 ∈ pairBody U a c
    · exact Or.inl ⟨⟨h0, h.le⟩, hx⟩
    · obtain ⟨z, hz, e⟩ | ⟨z, hz, e⟩ := not_not.1 hx <;>
        refine Or.inr ⟨⟨h.ge, h2⟩, e ▸ disc_mem_pairBody ?_ ?_ (ball_subset_closedBall hz)⟩
      exacts [hb ▸ (keep_ne_glued G₁ b₁).1.symm, hd ▸ (keep_ne_glued G₁ d₁).1.symm,
        hb ▸ (keep_ne_glued G₁ b₁).2.symm, hd ▸ (keep_ne_glued G₁ d₁).2.symm]
  · exact Or.inr ⟨⟨h.le, h2⟩, hu h⟩

/-- **The map covers the whole space.** -/
theorem surjOn_piecesMap :
    SurjOn (piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂)) (foldedCylinder U a c b d) univ := by
  intro z _
  rcases (hg.range_union ▸ mem_univ z : z ∈ range j₁ ∪ range j₂) with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · obtain ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := hq₁.surjOn (mem_univ w)
    obtain ⟨x, hx, e⟩ := surjOn_cappedMap G₁ (mem_univ (X₁.homeo.symm y))
    refine ⟨(x, t), ⟨⟨ht.1, ht.2.trans one_le_two⟩, fun _ => hx,
      fun h => absurd ht.2 h.not_ge⟩, ?_⟩
    rw [piecesMap_of_le ht.2 hx, e,
      X₁.homeo.apply_symm_apply]
  · obtain ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩ := hq₂.surjOn (mem_univ w)
    obtain ⟨x, hx, e⟩ := surjOn_cappedMap G₂ (mem_univ (X₂.homeo.symm y))
    refine ⟨(x, 2 - t), ⟨⟨by show 0 ≤ 2 - t; linarith [ht.2], by show 2 - t ≤ 2; linarith [ht.1]⟩,
      fun h => absurd ht.2 (by linarith [show 2 - t < 1 from h]), fun _ => hx⟩, ?_⟩
    rw [piecesMap_of_ge hkeep hfun hb hd ha hc hg hq₁ hq₂ (show 1 ≤ 2 - t by linarith [ht.2]) hx,
      e, X₂.homeo.apply_symm_apply, sub_sub_cancel]

/-- **The map is continuous.** -/
theorem continuousOn_piecesMap :
    ContinuousOn (piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂)) (foldedCylinder U a c b d) := by
  have hL : ContinuousOn (piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂))
      (pairBody U a c ×ˢ Icc (0 : ℝ) 1) := by
    refine ((hg.continuous_left.comp_continuousOn (hq₁.continuousOn.comp
      (((X₁.homeo.continuous.comp_continuousOn (continuousOn_cappedMap G₁)).comp continuousOn_fst
        fun p hp => hp.1).prodMk continuousOn_snd) fun p hp => ⟨trivial, hp.2⟩))).congr
      fun p hp => ?_
    exact piecesMap_of_le hp.2.2 hp.1
  have hU : ContinuousOn (piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂))
      (pairBody U b d ×ˢ Icc (1 : ℝ) 2) := by
    refine ((hg.continuous_right.comp_continuousOn (hq₂.continuousOn.comp
      (((X₂.homeo.continuous.comp_continuousOn (continuousOn_cappedMap G₂)).comp continuousOn_fst
        fun p hp => hp.1).prodMk ((continuousOn_const (c := (2 : ℝ))).sub continuousOn_snd))
      fun p hp => ⟨trivial, show 0 ≤ 2 - p.2 by linarith [hp.2.2],
        show 2 - p.2 ≤ 1 by linarith [hp.2.1]⟩))).congr
      fun p hp => ?_
    exact piecesMap_of_ge hkeep hfun hb hd ha hc hg hq₁ hq₂ hp.2.1 hp.1
  refine (hL.union_of_isClosed hU ((isClosed_pairBody U a c).prod isClosed_Icc)
    ((isClosed_pairBody U b d).prod isClosed_Icc)).mono fun p hp => ?_
  exact (foldedCylinder_cases hb hd hp).imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩

/-- **The map identifies exactly the points related by the seams.** -/
theorem piecesMap_eq_iff {p p' : U.surface.carrier × ℝ} (hp : p ∈ foldedCylinder U a c b d)
    (hp' : p' ∈ foldedCylinder U a c b d) :
    piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) p = piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) p' ↔
      SeamRelated a c b d p p' := by
  have hlow : ∀ {p p' : U.surface.carrier × ℝ}, p.2 ∈ Icc (0 : ℝ) 1 → p.1 ∈ pairBody U a c →
      p'.2 ∈ Icc (0 : ℝ) 1 → p'.1 ∈ pairBody U a c →
      (piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) p =
        piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) p' ↔ p.2 = p'.2 ∧ (p.1 = p'.1 ∨
          (U.Seam a c p.1 p'.1 ∨ U.Seam a c p'.1 p.1) ∨
            p.2 = 1 ∧ Corresponds U b d p.1 p'.1)) := fun ht hx ht' hx' => by
    rw [piecesMap_of_le ht.2 hx,
      piecesMap_of_le ht'.2 hx', hg.injective_left.eq_iff,
      hq₁.apply_cappedMap_eq_iff hb hd hx hx' ht ht']
  have hup : ∀ {p p' : U.surface.carrier × ℝ}, p.2 ∈ Icc (1 : ℝ) 2 → p.1 ∈ pairBody U b d →
      p'.2 ∈ Icc (1 : ℝ) 2 → p'.1 ∈ pairBody U b d →
      (piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) p =
        piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) p' ↔ p.2 = p'.2 ∧ (p.1 = p'.1 ∨
          (U.Seam b d p.1 p'.1 ∨ U.Seam b d p'.1 p.1) ∨
            p.2 = 1 ∧ Corresponds U a c p.1 p'.1)) := fun {p p'} ht hx ht' hx' => by
    rw [piecesMap_of_ge hkeep hfun hb hd ha hc hg hq₁ hq₂ ht.1 hx,
      piecesMap_of_ge hkeep hfun hb hd ha hc hg hq₁ hq₂ ht'.1 hx']
    refine hg.injective_right.eq_iff.trans ((hq₂.apply_cappedMap_eq_iff ha hc hx hx'
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [ht'.2], by linarith [ht'.1]⟩).trans ?_)
    rw [show 2 - p.2 = 2 - p'.2 ↔ p.2 = p'.2 from sub_right_inj,
      show 2 - p.2 = (1 : ℝ) ↔ p.2 = 1 from ⟨fun h => by linarith, fun h => by linarith⟩]
  have hmix : ∀ {p p' : U.surface.carrier × ℝ}, p.2 ∈ Icc (0 : ℝ) 1 → p.1 ∈ pairBody U a c →
      p'.2 ∈ Icc (1 : ℝ) 2 → p'.1 ∈ pairBody U b d →
      piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) p =
        piecesMap G₁ G₂ X₁ X₂ (j₁ ∘ q₁) (j₂ ∘ q₂) p' → SeamRelated a c b d p p' := by
    rintro ⟨x, t⟩ ⟨x', t'⟩ ht hx ht' hx' e
    rw [piecesMap_of_le ht.2 hx,
      piecesMap_of_ge hkeep hfun hb hd ha hc hg hq₁ hq₂ ht'.1 hx'] at e
    obtain ⟨y, e1, e2⟩ := (hg.eq_iff _ _).1 e
    obtain ⟨y', hy'⟩ := Y.homeo.surjective y
    obtain ⟨x₀, ⟨h0, h0'⟩, hx₀⟩ := exists_cappedMap_eq (G₁₂ := G₁₂) hb hd y'
    have a1 : q₁ (X₁.homeo (cappedMap G₁ x), t) = q₁ (X₁.homeo (cappedMap G₁ x₀), 1) := by
      rw [hq₁.top_cappedMap (mapsTo_cappedMap hb hd ⟨h0, h0'⟩), hx₀, hy']
      exact e1
    have a2 : q₂ (X₂.homeo (cappedMap G₂ x'), 2 - t') =
        q₂ (X₂.homeo (cappedMap G₂ x₀), 1) := by
      rw [hq₂.top_cappedMap (mapsTo_cappedMap ha hc ⟨h0', h0⟩),
        ← cappedMap_square hkeep hfun hb hd h0 h0', hx₀, hy']
      exact e2
    obtain ⟨rfl, h1⟩ := (hq₁.apply_cappedMap_eq_iff hb hd hx h0 ht ⟨zero_le_one, le_rfl⟩).1 a1
    obtain ⟨ht1, h2⟩ := (hq₂.apply_cappedMap_eq_iff ha hc hx' h0'
      ⟨by linarith [ht'.2], by linarith [ht'.1]⟩ ⟨zero_le_one, le_rfl⟩).1 a2
    obtain rfl : t' = 1 := by linarith
    -- both points correspond to, or are, the common point
    replace h1 : x = x₀ ∨ Corresponds U a c x x₀ ∨ Corresponds U b d x x₀ :=
      h1.imp_right fun h => h.imp corresponds_of_seam And.right
    replace h2 : x' = x₀ ∨ Corresponds U a c x' x₀ ∨ Corresponds U b d x' x₀ :=
      h2.imp_right fun h => h.symm.imp And.right corresponds_of_seam
    have hsplit : ∀ {u v}, Corresponds U a c x₀ u → Corresponds U b d x₀ v → False := by
      intro u v hu hv
      rcases hu.mem with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;>
        rcases hv.mem with ⟨w', hw', e⟩ | ⟨w', hw', e⟩ <;>
        have e' := (disc_eq_disc_imp hw hw' e.symm).1
      exacts [(keep_ne_glued G₁ b₁).1 (hb.trans e'.symm),
        (keep_ne_glued G₁ d₁).1 (hd.trans e'.symm), (keep_ne_glued G₁ b₁).2 (hb.trans e'.symm),
        (keep_ne_glued G₁ d₁).2 (hd.trans e'.symm)]
    have hrel : ∀ {x x'}, Corresponds U a c x x' ∨ Corresponds U b d x x' →
        SeamRelated a c b d (x, (1 : ℝ)) (x', 1) := fun h =>
      Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, h⟩)⟩
    rcases h1 with rfl | h1 | h1 <;> rcases h2 with rfl | h2 | h2
    · exact Or.inl rfl
    · exact hrel (Or.inl h2.symm)
    · exact hrel (Or.inr h2.symm)
    · exact hrel (Or.inl h1)
    · exact Or.inl (by rw [h1.symm.unique G₁.ne h2.symm])
    · exact (hsplit h1.symm h2.symm).elim
    · exact hrel (Or.inr h1)
    · exact (hsplit h2.symm h1.symm).elim
    · exact Or.inl (by rw [h1.symm.unique G₂.ne h2.symm])
  constructor
  · intro e
    rcases foldedCylinder_cases hb hd hp with ⟨ht, hx⟩ | ⟨ht, hx⟩ <;>
      rcases foldedCylinder_cases hb hd hp' with ⟨ht', hx'⟩ | ⟨ht', hx'⟩
    · obtain ⟨h, h'⟩ := (hlow ht hx ht' hx').1 e
      rcases h' with h' | h' | h'
      exacts [Or.inl (Prod.ext h' h), Or.inr ⟨h, Or.inl ⟨ht.2, h'⟩⟩,
        Or.inr ⟨h, Or.inr (Or.inr ⟨h'.1, Or.inr h'.2⟩)⟩]
    · exact hmix ht hx ht' hx' e
    · rcases hmix ht' hx' ht hx e.symm with h | ⟨h, h'⟩
      · exact Or.inl h.symm
      · refine Or.inr ⟨h.symm, h'.imp (fun h' => ⟨h ▸ h'.1, h'.2.symm⟩) fun h' => h'.imp
          (fun h' => ⟨h ▸ h'.1, h'.2.symm⟩) fun h' => ⟨h ▸ h'.1, h'.2.imp ?_ ?_⟩⟩ <;>
          exact Corresponds.symm
    · obtain ⟨h, h'⟩ := (hup ht hx ht' hx').1 e
      rcases h' with h' | h' | h'
      exacts [Or.inl (Prod.ext h' h), Or.inr ⟨h, Or.inr (Or.inl ⟨ht.1, h'⟩)⟩,
        Or.inr ⟨h, Or.inr (Or.inr ⟨h'.1, Or.inl h'.2⟩)⟩]
  · rintro (rfl | ⟨h, h'⟩)
    · rfl
    obtain ⟨h0, h2⟩ := hp.1
    have hin : ∀ {i i' j j' : U.index} {x y : U.surface.carrier}, Corresponds U i i' x y →
        i ≠ j → i ≠ j' → i' ≠ j → i' ≠ j' → x ∈ pairBody U j j' := by
      intro i i' j j' x y h h1 h2 h3 h4
      rcases h.mem with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      exacts [disc_mem_pairBody h1 h2 hw, disc_mem_pairBody h3 h4 hw]
    have hba := hb ▸ (keep_ne_glued G₁ b₁).1
    have hbc := hb ▸ (keep_ne_glued G₁ b₁).2
    have hda := hd ▸ (keep_ne_glued G₁ d₁).1
    have hdc := hd ▸ (keep_ne_glued G₁ d₁).2
    have hsph : ∀ {i i' : U.index} {x y : U.surface.carrier},
        (U.Seam i i' x y ∨ U.Seam i i' y x) → x ∈ U.body := by
      rintro i i' x y (⟨w, hw, rfl, -⟩ | ⟨w, hw, -, rfl⟩)
      exacts [disc_mem_body_of_mem_sphere _ hw, disc_mem_body_of_mem_sphere _ (by simpa using hw)]
    rcases h' with ⟨hle, h'⟩ | ⟨hge, h'⟩ | ⟨h1, h'⟩
    · exact (hlow ⟨h0, hle⟩ (body_subset_pairBody _ _ _ (hsph h')) ⟨h ▸ h0, h ▸ hle⟩
        (body_subset_pairBody _ _ _ (hsph h'.symm))).2 ⟨h, Or.inr (Or.inl h')⟩
    · exact (hup ⟨hge, h2⟩ (body_subset_pairBody _ _ _ (hsph h')) ⟨h ▸ hge, h ▸ h2⟩
        (body_subset_pairBody _ _ _ (hsph h'.symm))).2 ⟨h, Or.inr (Or.inl h')⟩
    · rcases h' with h' | h'
      · exact (hup ⟨h1.ge, h2⟩ (hin h' hba.symm hda.symm hbc.symm hdc.symm) ⟨h ▸ h1.ge, h ▸ h2⟩
          (hin h'.symm hba.symm hda.symm hbc.symm hdc.symm)).2 ⟨h, Or.inr (Or.inr ⟨h1, h'⟩)⟩
      · exact (hlow ⟨h0, h1.le⟩ (hin h' hba hbc hda hdc) ⟨h ▸ h0, h ▸ h1.le⟩
          (hin h'.symm hba hbc hda hdc)).2 ⟨h, Or.inr (Or.inr ⟨h1, h'⟩)⟩

end Square

end BordismPresentation.ModularFunctor

end
