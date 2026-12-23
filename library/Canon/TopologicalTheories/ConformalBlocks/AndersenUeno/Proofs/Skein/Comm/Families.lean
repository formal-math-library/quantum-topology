/-
Families of discs for two glueings in either order.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Comm.SeamDiscs
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Dictionary.Gluing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommTransport

/-!
# Discs for two handles

For glueings at two pairs of points in either order one family of discs with disjoint planes
serves both pairs, and the lifted families serve the second glueing of each order, all four pairs
being seam discs.  The two ways round then give one map of the surface without the open discs
onto the twice glued surface.

## Main results

* `FarTopology.ConformalBlocks.Skein.keep_keep_eq`: the points lie over one point both ways.
* `FarTopology.ConformalBlocks.Skein.exists_commutingFamilies`: the families.
-/

open BordismB BordismB.MarkedSurface BordismPresentation.ModularFunctor
open Function Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- Shrinkings in two disjoint pairs of planes commute. -/
theorem shrinkMap_comm {X : Type} {P Q A B : ℂ → X} (hP : Injective P) (hQ : Injective Q)
    (hA : Injective A) (hB : Injective B) (hPQ : Disjoint (range P) (range Q))
    (hAB : Disjoint (range A) (range B))
    (h : Disjoint (range P ∪ range Q) (range A ∪ range B)) (x : X) :
    shrinkMap A B (shrinkMap P Q x) = shrinkMap P Q (shrinkMap A B x) := by
  have fix₁ : ∀ {y}, y ∈ range P ∪ range Q → shrinkMap A B y = y := fun hy =>
    shrinkMap_of_far hA hB fun hm => disjoint_left.1 h hy
      (hm.imp (fun hm => image_subset_range _ _ hm) fun hm => image_subset_range _ _ hm)
  have fix₂ : ∀ {y}, y ∈ range A ∪ range B → shrinkMap P Q y = y := fun hy =>
    shrinkMap_of_far hP hQ fun hm => disjoint_left.1 h
      (hm.imp (fun hm => image_subset_range _ _ hm) fun hm => image_subset_range _ _ hm) hy
  rcases shrinkMap_cases hP hQ hPQ x with ⟨w, rfl, e⟩ | ⟨w, rfl, e⟩ | ⟨h1, h2, e⟩
  · rw [fix₁ (Or.inl ⟨w, rfl⟩), e, fix₁ (Or.inl ⟨_, rfl⟩)]
  · rw [fix₁ (Or.inr ⟨w, rfl⟩), e, fix₁ (Or.inr ⟨_, rfl⟩)]
  · rw [e]
    rcases shrinkMap_cases hA hB hAB x with ⟨w, rfl, e'⟩ | ⟨w, rfl, e'⟩ | ⟨-, -, e'⟩
    · rw [e', fix₂ (Or.inl ⟨_, rfl⟩)]
    · rw [e', fix₂ (Or.inr ⟨_, rfl⟩)]
    · rw [e', e]

namespace Skein

variable {S' S₁ S₂ S₁₂ : MarkedSurface} {a b : S.points} {a₁ b₁ : S₁.points}
  {p₂ q₂ : S₂.points}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
  {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}

/-- Planes lying over disjoint planes are disjoint. -/
theorem pairwise_disjoint_range_lift {G : S.Glueing p q c S'} {D : DiscFamily S}
    {D' : DiscFamily S'} (hd : Pairwise fun x y => Disjoint (range (D.disc x)) (range (D.disc y)))
    (hl : ∀ y z, G.collapse (D'.disc y z) = D.disc (G.keep y) z) :
    Pairwise fun x y => Disjoint (range (D'.disc x)) (range (D'.disc y)) := by
  intro x y hxy
  refine disjoint_left.2 ?_
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  exact disjoint_left.1 (hd (G.injective_keep.ne hxy)) ⟨z, (hl x z).symm⟩
    ⟨w, (hl y w).symm.trans (congrArg G.collapse hw)⟩

/-- Two glueing discs of a family with disjoint planes fit the glueing. -/
theorem isGlueingFamily_of_disjoint {G : S.Glueing p q c S'} {D : DiscFamily S}
    {D' : DiscFamily S'} (hd : Pairwise fun x y => Disjoint (range (D.disc x)) (range (D.disc y)))
    (h : IsGlueingDiscs c (D.disc p) (D.disc q))
    (hl : ∀ y z, G.collapse (D'.disc y z) = D.disc (G.keep y) z ∧ D'.disc y z ∉ range G.seam) :
    IsGlueingFamily G D D' :=
  ⟨h, fun _ hp hq => disjoint_union_right.2
    ⟨(hd hp).mono (image_subset_range _ _) (image_subset_range _ _),
      (hd hq).mono (image_subset_range _ _) (image_subset_range _ _)⟩, hl⟩

variable {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂} {G₂ : S.Glueing a b d S₂}
  {G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂}

/-- The marked points of the twice glued surface lie over one point both ways. -/
theorem keep_keep_eq (h : Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁) (y : S₁₂.points) :
    G₁.keep (G₁₂.keep y) = G₂.keep (G₂₁.keep y) :=
  Subtype.ext (h.collapse_comp y ((G₁₂.mem_points_iff _).1 y.2).1
    ((G₁.mem_points_iff _).1 (G₁₂.keep y).2).1)

/-- **The glueing discs of the second glueing lift** to glueing discs. -/
theorem isGlueingDiscs_lift (h : Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁)
    {A B : ℂ → S.surface.carrier} {A₁ B₁ : ℂ → S₁.surface.carrier} (hD : IsGlueingDiscs d A B)
    (hA : IsMarkedDisc S₁ a₁ A₁) (hB : IsMarkedDisc S₁ b₁ B₁) (hA₁ : G₁.collapse ∘ A₁ = A)
    (hB₁ : G₁.collapse ∘ B₁ = B) : IsGlueingDiscs d₁ A₁ B₁ := by
  obtain ⟨D, D', eD, eD', hd⟩ := h.exists_glueingMap_eq
  subst hA₁ hB₁
  obtain ⟨-, -, hdis, hc⟩ := hD
  refine ⟨hA, hB, disjoint_left.2 ?_, fun z hz hz' => ?_⟩
  · rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 hdis ⟨u, rfl⟩ ⟨v, congrArg G₁.collapse hv⟩
  have chain : ∀ {y : S₁.points} {R : ℂ → S₁.surface.carrier}, IsMarkedDisc S₁ y R → ∀ w : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (G₁.collapse ∘ R) 0 w : EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡 2) (𝓡 2) G₁.collapse (y : S₁.surface.carrier)
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) R 0 w : EuclideanSpace ℝ (Fin 2)) := fun {y R} hR w => by
    rw [mfderiv_comp 0 (show MDifferentiableAt (𝓡 2) (𝓡 2) G₁.collapse (R 0) by
      rw [hR.1]
      exact (G₁.contMDiffAt_collapse ((G₁.mem_points_iff _).1 y.2).1).mdifferentiableAt (by simp))
      ((hR.2.1 0).mdifferentiableAt (by simp)), hR.1]
    rfl
  have hv := D.map_ne_zero_iff.2 hz
  have hv' := D'.map_ne_zero_iff.2 hz'
  have e := (chain hA z).trans (eD _).symm
  have e' := (chain hB (starRingEnd ℂ z)).trans (eD' _).symm
  refine (Module.Ray.map D').injective (((hd _).1).symm.trans ?_)
  refine (congrArg d (Module.Ray.map_apply (R := ℝ) D _ _)).trans
    (Eq.trans ?_ (Module.Ray.map_apply (R := ℝ) D' _ _).symm)
  refine Eq.trans ?_ ((hc z (e.trans_ne hv) (e'.trans_ne hv')).trans ?_)
  · exact congrArg d ((ray_eq_iff _ _).2 (by rw [e]))
  · exact (ray_eq_iff _ _).2 (by rw [e']; exact SameRay.refl _)

variable {D : DiscFamily S} {D₁ : DiscFamily S₁} {D₂ : DiscFamily S₂} {D₁₂ : DiscFamily S₁₂}

/-- The discs of the twice glued surface lie over those of the other order as well. -/
theorem lift_other_order (h : Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁)
    (h1 : ∀ y z, G₁.collapse (D₁.disc y z) = D.disc (G₁.keep y) z ∧
      D₁.disc y z ∉ range G₁.seam)
    (h12 : ∀ y z, G₁₂.collapse (D₁₂.disc y z) = D₁.disc (G₁₂.keep y) z ∧
      D₁₂.disc y z ∉ range G₁₂.seam)
    (h2 : ∀ y z, G₂.collapse (D₂.disc y z) = D.disc (G₂.keep y) z ∧
      D₂.disc y z ∉ range G₂.seam) (y : S₁₂.points) (z : ℂ) :
    G₂₁.collapse (D₁₂.disc y z) = D₂.disc (G₂₁.keep y) z ∧
      D₁₂.disc y z ∉ range G₂₁.seam := by
  obtain ⟨e, he⟩ := h12 y z
  have hs1 : G₁₂.collapse (D₁₂.disc y z) ∉ range G₁.seam := e ▸ (h1 _ z).2
  have h21 : D₁₂.disc y z ∉ range G₂₁.seam := fun hm => hs1 ((h.collapse_mem_seam_iff he).2 hm)
  have hs2 : G₂₁.collapse (D₁₂.disc y z) ∉ range G₂.seam := fun hm =>
    he ((h.symm.collapse_mem_seam_iff h21).1 hm)
  refine ⟨G₂.bijOn_collapse.injOn hs2 (h2 _ z).2 ?_, h21⟩
  rw [← h.collapse_comp _ he hs1, e, (h1 _ z).1, (h2 _ z).1, keep_keep_eq h y]

/-- Off the four closed discs the twofold gluing map lifts the two shrinkings. -/
theorem collapse_collapse_gluingMap (hd : Pairwise fun x y => Disjoint (range (D.disc x))
      (range (D.disc y)))
    (hp : IsGlueingFamily G₁ D D₁) (hpa : IsGlueingFamily G₁₂ D₁ D₁₂) (ha : G₁.keep a₁ = a)
    (hb : G₁.keep b₁ = b) {x : S.surface.carrier}
    (hx : ∀ y ∈ ({p, q, a, b} : Set S.points), x ∉ D.disc y '' closedBall 0 1) :
    G₁₂.gluingMap (D₁.disc a₁) (D₁.disc b₁) (G₁.gluingMap (D.disc p) (D.disc q) x) ∉
        range G₁₂.seam ∧
      G₁₂.collapse (G₁₂.gluingMap (D₁.disc a₁) (D₁.disc b₁)
          (G₁.gluingMap (D.disc p) (D.disc q) x)) ∉ range G₁.seam ∧
      G₁.collapse (G₁₂.collapse (G₁₂.gluingMap (D₁.disc a₁) (D₁.disc b₁)
          (G₁.gluingMap (D.disc p) (D.disc q) x))) =
        shrinkMap (D.disc a) (D.disc b) (shrinkMap (D.disc p) (D.disc q) x) := by
  subst ha hb
  obtain ⟨hy, ey⟩ := Glueing.gluingMap_spec (G := G₁) hp.discs
    (fun hm => hm.elim (hx p (by simp)) (hx q (by simp)))
  set y := G₁.gluingMap (D.disc p) (D.disc q) x
  -- a point of a disc which stays is not moved by the first shrinking
  have hstay : ∀ (k : S₁.points) (w : ℂ), D₁.disc k w = y → x = D.disc (G₁.keep k) w := by
    intro k w hw
    obtain ⟨hkp, hkq⟩ := IsGlueingFamily.keep_ne (G := G₁) k
    have e : shrinkMap (D.disc p) (D.disc q) x = D.disc (G₁.keep k) w := by
      rw [← ey, ← hw, (hp.lift k w).1]
    rcases shrinkMap_cases (D.isMarkedDisc p).2.2.1 (D.isMarkedDisc q).2.2.1
      (hd G₁.isGlueingMap.1) x with ⟨u, -, h⟩ | ⟨u, -, h⟩ | ⟨-, -, h⟩
    · exact absurd ⟨w, e.symm.trans h⟩ (disjoint_left.1 (hd (Ne.symm hkp)) ⟨_, rfl⟩)
    · exact absurd ⟨w, e.symm.trans h⟩ (disjoint_left.1 (hd (Ne.symm hkq)) ⟨_, rfl⟩)
    · exact h.symm.trans e
  obtain ⟨hy', ey'⟩ := Glueing.gluingMap_spec (G := G₁₂) hpa.discs (x := y) (by
    rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩)
    · exact hx (G₁.keep a₁) (by simp) ⟨w, hw, (hstay _ _ h).symm⟩
    · exact hx (G₁.keep b₁) (by simp) ⟨w, hw, (hstay _ _ h).symm⟩)
  have hA := (D.isMarkedDisc (G₁.keep a₁)).2.2.1
  have hB := (D.isMarkedDisc (G₁.keep b₁)).2.2.1
  have hab : G₁.keep a₁ ≠ G₁.keep b₁ := G₁.injective_keep.ne G₁₂.isGlueingMap.1
  refine ⟨hy', ?_, ?_⟩ <;> rw [ey']
  · rcases shrinkMap_cases hpa.discs.1.2.2.1 hpa.discs.2.1.2.2.1 hpa.discs.2.2.1 y with
      ⟨w, -, h⟩ | ⟨w, -, h⟩ | ⟨-, -, h⟩ <;> rw [h]
    exacts [(hp.lift _ _).2, (hp.lift _ _).2, hy]
  · rw [← ey]
    rcases shrinkMap_cases hpa.discs.1.2.2.1 hpa.discs.2.1.2.2.1 hpa.discs.2.2.1 y with
      ⟨w, hw, h⟩ | ⟨w, hw, h⟩ | ⟨h1, h2, h⟩ <;> rw [h]
    · rw [hw, (hp.lift _ _).1, (hp.lift _ _).1, shrinkMap_left hA]
    · rw [hw, (hp.lift _ _).1, (hp.lift _ _).1, shrinkMap_right hB (hd hab)]
    · refine (shrinkMap_of_far hA hB ?_).symm
      rintro (⟨w, -, e⟩ | ⟨w, -, e⟩)
      · exact h1 ⟨w, G₁.bijOn_collapse.injOn (hp.lift _ _).2 hy ((hp.lift _ _).1.trans e)⟩
      · exact h2 ⟨w, G₁.bijOn_collapse.injOn (hp.lift _ _).2 hy ((hp.lift _ _).1.trans e)⟩

/-- **The two orders give one gluing map** on the surface without the open discs. -/
theorem gluingMap_comp_eq (h : Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁)
    (hd : Pairwise fun x y => Disjoint (range (D.disc x)) (range (D.disc y)))
    (hp : IsGlueingFamily G₁ D D₁) (hpa : IsGlueingFamily G₁₂ D₁ D₁₂)
    (ha : IsGlueingFamily G₂ D D₂) (hap : IsGlueingFamily G₂₁ D₂ D₁₂) {x : S.surface.carrier}
    (hx : x ∈ D.parametrized.body) :
    hpa.gluing.toFun (hp.gluing.toFun x) = hap.gluing.toFun (ha.gluing.toFun x) := by
  have k₁ : G₁.keep a₁ = a := Subtype.ext h.collapse_a
  have k₂ : G₁.keep b₁ = b := Subtype.ext h.collapse_b
  have k₃ : G₂.keep p₂ = p := Subtype.ext h.collapse_p
  have k₄ : G₂.keep q₂ = q := Subtype.ext h.collapse_q
  have hpq : p ≠ q := G₁.isGlueingMap.1
  have hab : a ≠ b := G₂.isGlueingMap.1
  obtain ⟨hap', haq', hbp', hbq'⟩ := h.points_ne
  have hdis : Disjoint (range (D.disc p) ∪ range (D.disc q))
      (range (D.disc a) ∪ range (D.disc b)) := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hd fun e => hap' (congrArg Subtype.val e).symm,
        hd fun e => hbp' (congrArg Subtype.val e).symm⟩,
      hd fun e => haq' (congrArg Subtype.val e).symm,
      hd fun e => hbq' (congrArg Subtype.val e).symm⟩
  -- off the closed discs the collapses tell
  have off : ∀ y, (∀ k ∈ ({p, q, a, b} : Set S.points), y ∉ D.disc k '' closedBall 0 1) →
      hpa.gluing.toFun (hp.gluing.toFun y) = hap.gluing.toFun (ha.gluing.toFun y) := by
    intro y hy
    obtain ⟨h₁, h₁', e₁⟩ := collapse_collapse_gluingMap hd hp hpa k₁ k₂ hy
    obtain ⟨h₂, h₂', e₂⟩ := collapse_collapse_gluingMap hd ha hap k₃ k₄
      fun k hk => hy k (by simp only [mem_insert_iff, mem_singleton_iff] at hk ⊢; tauto)
    rw [shrinkMap_comm (D.isMarkedDisc p).2.2.1 (D.isMarkedDisc q).2.2.1
      (D.isMarkedDisc a).2.2.1 (D.isMarkedDisc b).2.2.1 (hd hpq) (hd hab) hdis] at e₁
    set u := hpa.gluing.toFun (hp.gluing.toFun y)
    set v := hap.gluing.toFun (ha.gluing.toFun y)
    have hu21 : u ∉ range G₂₁.seam := fun hm => h₁' ((h.collapse_mem_seam_iff h₁).2 hm)
    have hu2 : G₂₁.collapse u ∉ range G₂.seam := fun hm =>
      h₁ ((h.symm.collapse_mem_seam_iff hu21).1 hm)
    exact G₂₁.bijOn_collapse.injOn hu21 h₂ (G₂.bijOn_collapse.injOn hu2 h₂'
      ((h.collapse_comp u h₁ h₁').symm.trans (e₁.trans e₂.symm)))
  by_cases hm : ∀ k ∈ ({p, q, a, b} : Set S.points), x ∉ D.disc k '' closedBall 0 1
  · exact off x hm
  push Not at hm
  obtain ⟨k, -, w, hw, rfl⟩ := hm
  have hw1 : ‖w‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun hlt =>
    D.mem_body_iff.1 hx k ⟨w, mem_ball_zero_iff.2 hlt, rfl⟩)
  have hout : ∀ t : ℝ, 1 < t → D.disc k (t • w) ∈ D.parametrized.body ∧
      ∀ k' ∈ ({p, q, a, b} : Set S.points), D.disc k (t • w) ∉ D.disc k' '' closedBall 0 1 := by
    intro t ht
    have hn : ∀ k', D.disc k (t • w) ∉ D.disc k' '' closedBall 0 1 := by
      rintro k' ⟨u, hu, e⟩
      rcases eq_or_ne k' k with rfl | hne
      · have e' := (D.isMarkedDisc k').2.2.1 e
        rw [e', mem_closedBall_zero_iff, norm_smul, hw1, mul_one,
          Real.norm_of_nonneg (one_pos.trans ht).le] at hu
        exact hu.not_gt ht
      · exact disjoint_left.1 (hd hne) ⟨u, rfl⟩ ⟨_, e.symm⟩
    exact ⟨D.mem_body_iff.2 fun k' hk' => hn k' (image_mono ball_subset_closedBall hk'),
      fun k' _ => hn k'⟩
  have hlim : Tendsto (fun t : ℝ => D.disc k (t • w)) (𝓝[>] 1)
      (𝓝[D.parametrized.body] (D.disc k w)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => D.disc k (t • w)) (𝓝 1) (𝓝 (D.disc k ((1 : ℝ) • w))) :=
        ((D.isMarkedDisc k).continuous.comp (continuous_id.smul continuous_const)).tendsto 1
      rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using (hout t ht).1
  have c₁ := hpa.gluing.continuousOn_toFun.comp hp.gluing.continuousOn_toFun
    fun y hy => hp.gluing.image_body ▸ mem_image_of_mem _ hy
  have c₂ := hap.gluing.continuousOn_toFun.comp ha.gluing.continuousOn_toFun
    fun y hy => ha.gluing.image_body ▸ mem_image_of_mem _ hy
  refine tendsto_nhds_unique (((c₁ _ hx).tendsto).comp hlim)
    ((((c₂ _ hx).tendsto).comp hlim).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (off _ (hout t ht).2).symm

/-- **Families of discs for two glueings in either order**: with them the two composites of the
gluings of parametrised surfaces agree, and all four pairs of discs are seam discs. -/
theorem exists_commutingFamilies (h : Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁) :
    ∃ (D : DiscFamily S) (D₁ : DiscFamily S₁) (D₂ : DiscFamily S₂) (D₁₂ : DiscFamily S₁₂)
      (hp : IsGlueingFamily G₁ D D₁) (hpa : IsGlueingFamily G₁₂ D₁ D₁₂)
      (ha : IsGlueingFamily G₂ D D₂) (hap : IsGlueingFamily G₂₁ D₂ D₁₂),
      (∃ K : SeamDiscs G₁, K.P = D.disc p ∧ K.Q = D.disc q) ∧
      (∃ K : SeamDiscs G₁₂, K.P = D₁.disc a₁ ∧ K.Q = D₁.disc b₁) ∧
      (∃ K : SeamDiscs G₂, K.P = D.disc a ∧ K.Q = D.disc b) ∧
      (∃ K : SeamDiscs G₂₁, K.P = D₂.disc p₂ ∧ K.Q = D₂.disc q₂) ∧
      ∀ x ∈ D.parametrized.body,
        hpa.gluing.toFun (hp.gluing.toFun x) = hap.gluing.toFun (ha.gluing.toFun x) := by
  classical
  obtain ⟨hap, haq, hbp, hbq⟩ := h.points_ne
  obtain ⟨V, hV, hVd⟩ := (toFinite (Subtype.val '' (univ : Set S.points))).t2_separation
  have hVn : ∀ x : S.points, V x ∈ 𝓝 (x : S.surface.carrier) := fun x =>
    (hV x).2.mem_nhds (hV x).1
  obtain ⟨L₁⟩ := nonempty_seamDiscs G₁
  obtain ⟨L₂⟩ := nonempty_seamDiscs G₂
  obtain ⟨K₁, hPV, hQV⟩ := L₁.exists_range_subset (hVn p) (hVn q)
  obtain ⟨K₂, hAV, hBV⟩ := L₂.exists_range_subset (hVn a) (hVn b)
  obtain ⟨hPQ, hAB⟩ := And.intro K₁.isGlueingDiscs K₂.isGlueingDiscs
  have hpq : p ≠ q := G₁.isGlueingMap.1
  have hab : a ≠ b := G₂.isGlueingMap.1
  have hap' : a ≠ p := fun e => hap (congrArg Subtype.val e)
  have haq' : a ≠ q := fun e => haq (congrArg Subtype.val e)
  have hbp' : b ≠ p := fun e => hbp (congrArg Subtype.val e)
  have hbq' : b ≠ q := fun e => hbq (congrArg Subtype.val e)
  have hex : ∀ x : S.points, ∃ R, IsMarkedDisc S x R ∧ range R ⊆ V x ∧ (x = p → R = K₁.P) ∧
      (x = q → R = K₁.Q) ∧ (x = a → R = K₂.P) ∧ (x = b → R = K₂.Q) := by
    intro x
    by_cases hp : x = p
    · subst hp
      exact ⟨K₁.P, hPQ.1, hPV, fun _ => rfl, fun e => absurd e hpq, fun e => absurd e.symm hap',
        fun e => absurd e.symm hbp'⟩
    by_cases hq : x = q
    · subst hq
      exact ⟨K₁.Q, hPQ.2.1, hQV, fun e => absurd e hp, fun _ => rfl, fun e => absurd e.symm haq',
        fun e => absurd e.symm hbq'⟩
    by_cases ha : x = a
    · subst ha
      exact ⟨K₂.P, hAB.1, hAV, fun e => absurd e hp, fun e => absurd e hq, fun _ => rfl,
        fun e => absurd e hab⟩
    by_cases hb : x = b
    · subst hb
      exact ⟨K₂.Q, hAB.2.1, hBV, fun e => absurd e hp, fun e => absurd e hq, fun e => absurd e ha,
        fun _ => rfl⟩
    obtain ⟨R, hR, hRV⟩ := exists_isMarkedDisc x (hV x).2 (hV x).1
    exact ⟨R, hR, hRV, fun e => absurd e hp, fun e => absurd e hq, fun e => absurd e ha,
      fun e => absurd e hb⟩
  choose R hR hRV hRp hRq hRa hRb using hex
  have hdis : Pairwise fun x y => Disjoint (range (R x)) (range (R y)) := fun x y hxy =>
    (hVd ⟨x, mem_univ _, rfl⟩ ⟨y, mem_univ _, rfl⟩ fun e => hxy (Subtype.ext e)).mono
      (hRV x) (hRV y)
  let D : DiscFamily S := ⟨R, hR, fun x y hxy =>
    (hdis hxy).mono (image_subset_range _ _) (image_subset_range _ _)⟩
  obtain ⟨D₁, h1⟩ := exists_liftFamily G₁ D
  obtain ⟨D₂, h2⟩ := exists_liftFamily G₂ D
  obtain ⟨D₁₂, h12⟩ := exists_liftFamily G₁₂ D₁
  have k₁ : G₁.keep a₁ = a := Subtype.ext h.collapse_a
  have k₂ : G₁.keep b₁ = b := Subtype.ext h.collapse_b
  have k₃ : G₂.keep p₂ = p := Subtype.ext h.collapse_p
  have k₄ : G₂.keep q₂ = q := Subtype.ext h.collapse_q
  have eP : D.disc p = K₁.P := hRp p rfl
  have eQ : D.disc q = K₁.Q := hRq q rfl
  have eA : D.disc a = K₂.P := hRa a rfl
  have eB : D.disc b = K₂.Q := hRb b rfl
  have hd1 : IsGlueingDiscs d₁ (D₁.disc a₁) (D₁.disc b₁) :=
    isGlueingDiscs_lift h hAB (D₁.isMarkedDisc _) (D₁.isMarkedDisc _)
      (funext fun z => by rw [comp_apply, (h1 _ z).1, k₁, eA])
      (funext fun z => by rw [comp_apply, (h1 _ z).1, k₂, eB])
  have hd2 : IsGlueingDiscs c₂ (D₂.disc p₂) (D₂.disc q₂) :=
    isGlueingDiscs_lift h.symm hPQ (D₂.isMarkedDisc _) (D₂.isMarkedDisc _)
      (funext fun z => by rw [comp_apply, (h2 _ z).1, k₃, eP])
      (funext fun z => by rw [comp_apply, (h2 _ z).1, k₄, eQ])
  have hp : IsGlueingFamily G₁ D D₁ :=
    isGlueingFamily_of_disjoint hdis (by rw [eP, eQ]; exact hPQ) h1
  have ha : IsGlueingFamily G₂ D D₂ :=
    isGlueingFamily_of_disjoint hdis (by rw [eA, eB]; exact hAB) h2
  have hpa : IsGlueingFamily G₁₂ D₁ D₁₂ := isGlueingFamily_of_disjoint
    (pairwise_disjoint_range_lift hdis fun y z => (h1 y z).1) hd1 h12
  have hap₁ : IsGlueingFamily G₂₁ D₂ D₁₂ := isGlueingFamily_of_disjoint
    (pairwise_disjoint_range_lift hdis fun y z => (h2 y z).1) hd2 (lift_other_order h h1 h12 h2)
  obtain ⟨K₁₂, e₁₂, e₁₂'⟩ := K₂.exists_of_isCommuting h hd1
    (fun z => ⟨(h1 _ z).1.trans (by rw [k₁, eA]), (h1 _ z).2⟩)
    fun z => ⟨(h1 _ z).1.trans (by rw [k₂, eB]), (h1 _ z).2⟩
  obtain ⟨K₂₁, e₂₁, e₂₁'⟩ := K₁.exists_of_isCommuting h.symm hd2
    (fun z => ⟨(h2 _ z).1.trans (by rw [k₃, eP]), (h2 _ z).2⟩)
    fun z => ⟨(h2 _ z).1.trans (by rw [k₄, eQ]), (h2 _ z).2⟩
  exact ⟨D, D₁, D₂, D₁₂, hp, hpa, ha, hap₁, ⟨K₁, eP.symm, eQ.symm⟩, ⟨K₁₂, e₁₂, e₁₂'⟩,
    ⟨K₂, eA.symm, eB.symm⟩, ⟨K₂₁, e₂₁, e₂₁'⟩,
    fun _ hx => gluingMap_comp_eq h hdis hp hpa ha hap₁ hx⟩

end Skein

end FarTopology.ConformalBlocks

end
