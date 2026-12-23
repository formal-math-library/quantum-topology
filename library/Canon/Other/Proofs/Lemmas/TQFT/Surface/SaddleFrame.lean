import Canon.Other.Proofs.Lemmas.TQFT.Surface.ExtremumFrame
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelStraightening
import Canon.Other.Proofs.Lemmas.TQFT.Surface.SaddleFrameBasic

/-!
# A thin slab around a saddle has a frame

Pushing a saddle up by a small multiple of its bump makes the slab around its old value a product
of the incoming end, and in this product the levels cross the box in two short arcs. Straightened
onto their middle level, they make the product a frame of the slab.

## Main results

* `CriticalBox.exists_saddleFrame`: the frame, over the incoming end;
* `SaddleFrame.restrict`: the frame of a thinner slab.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

open Canon.Manifold

variable {X Y L : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ} {r : ℝ}

/-- The saddle frame of a thinner slab. -/
def SaddleFrame.restrict {B : CriticalBox W f r 1 (-1)} {η η' : ℝ} (F : SaddleFrame B L η)
    (h₀ : 0 < η') (h : η' ≤ η) : SaddleFrame B L η' where
  toThinFrame := F.toThinFrame.restrict h
  arc := F.arc
  thin := ⟨h₀, h.trans_lt F.thin.2⟩
  isSegment := F.isSegment
  disjoint := F.disjoint
  inner_eq := F.inner_eq
  toFun_arc e he u hu hu' s hs :=
    F.toFun_arc e he u hu hu' s (Ioo_subset_Ioo (neg_le_neg h) h hs)
  mem_window q hq p hp := F.mem_window q hq p ⟨hp.1, Ioo_subset_Ioo (neg_le_neg h) h hp.2⟩

/-- A thin slab around a saddle has a frame over the incoming end. -/
theorem CriticalBox.exists_saddleFrame (B : CriticalBox W f r 1 (-1)) :
    ∃ η, Nonempty (SaddleFrame B X η) := by
  set a := r / 10 with ha_def
  have hr := B.pos
  have ha : 0 < a := B.radius_pos
  set c := f B.centre with hc_def
  obtain ⟨ρ, hρ, hev⟩ := Metric.eventually_nhds_iff.1 B.eventually_isStandardMorse_perturb
  set δ := min (ρ / 2) (a ^ 2)
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδa : δ ≤ a ^ 2 := min_le_right _ _
  have har : a ^ 2 ≤ r ^ 2 := by rw [ha_def]; nlinarith
  obtain ⟨hg, hcrit⟩ := hev (y := δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; linarith [min_le_left (ρ / 2) (a ^ 2)])
  obtain ⟨m₁, m₂⟩ := B.margin
  obtain ⟨P₀, -⟩ := exists_levelProduct_inCollar hg (b := c + δ / 2)
    ⟨by nlinarith, by nlinarith⟩ fun z hz => by
      rw [(hcrit z).1 hz, B.perturb_centre]; linarith
  set η₀ := δ / 2 with hη₀_def
  have hη₀ : 0 < η₀ := half_pos hδ
  set g := B.perturb δ with hg_def
  -- the product of the slab of the pushed function
  set T : X.carrier × ℝ → X.carrier × ℝ := Prod.map id (c + ·)
  set U : Set (X.carrier × ℝ) := univ ×ˢ Ioo (-η₀) η₀
  have hUo : IsOpen U := isOpen_univ.prod isOpen_Ioo
  set P : X.carrier × ℝ → W.carrier := P₀.toFun ∘ T
  have hT : ∀ p ∈ U, T p ∈ (univ : Set X.carrier) ×ˢ Ioo 0 (c + δ / 2) := fun p hp =>
    ⟨trivial, by simp [T]; nlinarith [hp.2.1], by simp [T]; linarith [hp.2.2]⟩
  have hTl : ∀ p, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ T p :=
    fun p => ((Diffeomorph.refl (𝓡 1) X.carrier ∞).isLocalDiffeomorph p.1).prodMap
      (isLocalDiffeomorphAt_line (g := fun u => c + u)
        (contDiff_const.add contDiff_id) (fun r => by simp) _)
  have hPval : ∀ p ∈ U, g (P p) = c + p.2 := fun p hp => P₀.apply_toFun _ (hT p hp)
  have hPinj : InjOn P U := fun p hp q hq h => by
    have h' := P₀.bijOn.injOn (hT p hp) (hT q hq) h
    exact Prod.ext (congrArg Prod.fst h' :) (add_left_cancel (congrArg Prod.snd h' :))
  have hPl : ∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ P p :=
    fun p hp => (hTl p).comp _ _ (P₀.isLocalDiffeomorphOn ⟨_, hT p hp⟩)
  have hPo : ∀ p ∈ U, PreservesOrientationAt (X.orientation.prod ManifoldOrientation.real)
      W.orientation P p := fun p hp => PreservesOrientationAt.comp
    (P₀.preservesOrientation _ (hT p hp))
    ((preservesOrientationAt_id (o := X.orientation) p.1).prodMap
      (preservesOrientationAt_line_of_deriv_pos (g := fun u => c + u) (by simp))
      mdifferentiableAt_id ((differentiableAt_id.const_add c).mdifferentiableAt))
    ((P₀.isLocalDiffeomorphOn ⟨_, hT p hp⟩).mdifferentiableAt (by simp))
    ((hTl p).mdifferentiableAt (by simp))
  have hPsurj : ∀ w, |g w - c| < η₀ → ∃ p ∈ U, P p = w := fun w hw => by
    rw [abs_lt] at hw
    obtain ⟨⟨l, t⟩, ht, he⟩ := P₀.bijOn.surjOn (show w ∈ g ⁻¹' Ioo 0 (c + δ / 2) from
      ⟨by nlinarith, by linarith⟩)
    have hte : t = g w := by rw [← he]; exact (P₀.apply_toFun _ ht).symm
    exact ⟨(l, t - c), ⟨trivial, by linarith, by linarith⟩, by simp [P, T, he]⟩
  -- the two arcs in the product
  set D := arcDomain a η₀
  have hball : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ p ∈ D,
      saddleArc a δ e p ∈ Metric.ball (0 : ℝ × ℝ) r := fun e he p hp => by
    have h := saddleArc_mem ha le_rfl hδ hδa he hp
    rwa [show 10 * a = r by rw [ha_def]; ring] at h
  set F : ℝ → ℝ × ℝ → W.carrier := fun e => B.chart ∘ saddleArc a δ e
  have hFval : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ p ∈ D, g (F e p) = c + p.2 := fun e he p hp => by
    show B.perturb δ (B.chart (saddleArc a δ e p)) = c + p.2
    rw [B.perturb_chart δ (hball e he p hp), add_assoc,
      signedSquares_saddleArc ha le_rfl hδ hδa he hp]
  have hFinj : ∀ e : ℝ, e = 1 ∨ e = -1 → InjOn (F e) D := fun e he p hp q hq h => by
    rw [← saddleArcCoord_saddleArc ha le_rfl hδ hδa he hp,
      B.injOn (hball e he p hp) (hball e he q hq) h,
      saddleArcCoord_saddleArc ha le_rfl hδ hδa he hq]
  have hFl : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ p ∈ D,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ (F e) p ∧
      PreservesOrientationAt planeOrientation W.orientation (F e) p := fun e he p hp => by
    obtain ⟨h₁, h₂⟩ := isLocalDiffeomorphAt_saddleArc ha le_rfl hδ hδa he hp
    have h₃ := B.isLocalDiffeomorphAt (hball e he p hp)
    exact ⟨h₁.comp _ _ h₃,
      PreservesOrientationAt.comp (f := saddleArc a δ e) (g := B.chart)
        (B.preserves _ (hball e he p hp)) h₂ (h₃.mdifferentiableAt (by simp))
        (h₁.mdifferentiableAt (by simp))⟩
  have : Nonempty (X.carrier × ℝ) :=
    ⟨(hPsurj (F 1 (0, 0)) (by
      rw [hFval 1 (.inl rfl) _ ⟨⟨by linarith, by linarith⟩, by linarith, hη₀⟩]
      simpa using hη₀)).choose⟩
  set Q := invFunOn P U
  have hQl : ∀ p ∈ U,
      IsLocalDiffeomorphAt (collarModel 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Q (P p) ∧
      PreservesOrientationAt W.orientation (X.orientation.prod ManifoldOrientation.real) Q
        (P p) := fun p hp => by
    have hev : Q ∘ P =ᶠ[𝓝 p] id :=
      eventually_of_mem (hUo.mem_nhds hp) fun q hq => hPinj.leftInvOn_invFunOn hq
    have h₁ : IsLocalDiffeomorphAt (collarModel 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Q (P p) :=
      IsLocalDiffeomorphAt.of_comp_right (hPl p hp)
        (((Diffeomorph.refl ((𝓡 1).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ) ∞).isLocalDiffeomorph
          _).congr_of_eventuallyEq hev)
    exact ⟨h₁, (hPo p hp).of_comp_right ((preservesOrientationAt_id _).congr hev)
      (h₁.mdifferentiableAt (by simp)) ((hPl p hp).mdifferentiableAt (by simp))⟩
  set H : ℝ → ℝ × ℝ → X.carrier × ℝ := fun e => Q ∘ F e
  have hH : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ p ∈ D, H e p ∈ U ∧ P (H e p) = F e p :=
    fun e he p hp => by
      obtain ⟨h₁, h₂⟩ := hp.2
      obtain ⟨q, hq, hqe⟩ := hPsurj (F e p) (by
        rw [hFval e he p hp, add_sub_cancel_left]; exact abs_lt.2 hp.2)
      exact ⟨invFunOn_mem ⟨q, hq, hqe⟩, invFunOn_eq ⟨q, hq, hqe⟩⟩
  have hH2 : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ p ∈ D, (H e p).2 = p.2 := fun e he p hp =>
    add_left_cancel (a := c) (by
      rw [← hPval _ (hH e he p hp).1, (hH e he p hp).2, hFval e he p hp])
  have hHl : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ p ∈ D,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (H e) p ∧
      PreservesOrientationAt planeOrientation (X.orientation.prod ManifoldOrientation.real)
        (H e) p := fun e he p hp => by
    obtain ⟨hq, hqe⟩ := hH e he p hp
    obtain ⟨hl, ho⟩ := hQl _ hq
    rw [hqe] at hl ho
    obtain ⟨hFl₁, hFl₂⟩ := hFl e he p hp
    exact ⟨hFl₁.comp _ _ hl, PreservesOrientationAt.comp (f := F e) (g := Q) ho hFl₂
      (hl.mdifferentiableAt (by simp)) (hFl₁.mdifferentiableAt (by simp))⟩
  set A : ℝ → ℝ × ℝ → X.carrier := fun e p => (H e p).1
  have hA : ∀ e : ℝ, e = 1 ∨ e = -1 →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ (A e) D := fun e he p hp =>
    (contMDiffAt_fst.comp p (hHl e he p hp).1.contMDiffAt).contMDiffWithinAt
  have hzero : ∀ u ∈ Ioo (-(5 * a)) (5 * a), (u, (0 : ℝ)) ∈ D := fun u hu =>
    ⟨hu, by linarith, hη₀⟩
  have hseg : ∀ e : ℝ, e = 1 ∨ e = -1 → IsSegment X (5 * a) fun u => A e (u, 0) := fun e he =>
    { contMDiffOn := fun u hu =>
        (((hA e he).contMDiffAt ((isOpen_arcDomain a η₀).mem_nhds (hzero u hu))).comp
          (f := fun x : ℝ => (x, (0 : ℝ))) u
          (contMDiffAt_id.prodMk contMDiffAt_const)).contMDiffWithinAt
      injOn := fun u hu v hv huv => by
        have h : H e (u, 0) = H e (v, 0) :=
          Prod.ext huv ((hH2 e he _ (hzero u hu)).trans (hH2 e he _ (hzero v hv)).symm)
        have h' := hFinj e he (hzero u hu) (hzero v hv) (by
          rw [← (hH e he _ (hzero u hu)).2, h, (hH e he _ (hzero v hv)).2])
        exact congrArg Prod.fst h'
      preserves := fun u hu =>
        (preservesOrientationAt_levelPreserving_iff (o := ManifoldOrientation.real)
          (o' := X.orientation) (by simp) ((hHl e he _ (hzero u hu)).1.mdifferentiableAt (by simp))
          (χ := id) (eventually_of_mem ((isOpen_arcDomain a η₀).mem_nhds (hzero u hu))
            (hH2 e he)) (by simp)).1 (hHl e he _ (hzero u hu)).2 }
  have hdisj : ∀ u ∈ Ioo (-(5 * a)) (5 * a), ∀ v ∈ Ioo (-(5 * a)) (5 * a),
      A 1 (u, 0) ≠ A (-1) (v, 0) := fun u hu v hv huv => by
    have h₁ := hH 1 (.inl rfl) _ (hzero u hu)
    have h₂ := hH (-1) (.inr rfl) _ (hzero v hv)
    have h : H 1 (u, 0) = H (-1) (v, 0) := Prod.ext huv
      ((hH2 1 (.inl rfl) _ (hzero u hu)).trans (hH2 (-1) (.inr rfl) _ (hzero v hv)).symm)
    have hF : F 1 (u, 0) = F (-1) (v, 0) := by rw [← h₁.2, h, h₂.2]
    exact saddleArc_ne ha le_rfl hδ hδa (hzero u hu) (hzero v hv)
      (B.injOn (hball 1 (.inl rfl) _ (hzero u hu)) (hball (-1) (.inr rfl) _ (hzero v hv)) hF)
  -- straighten them
  obtain ⟨η₁, hη₁, hη₁₀, Θ₁, hbij₁, hsnd₁, hloc₁, hid₁, hmap₁, heq₁⟩ :=
    exists_levelStraightening (hA 1 (.inl rfl)) hη₀ (hseg 1 (.inl rfl))
      (b := 7 / 2 * a) (R := 9 / 2 * a) (by linarith) (by linarith) (by linarith)
  obtain ⟨η₂, hη₂, hη₂₀, Θ₂, hbij₂, hsnd₂, hloc₂, hid₂, hmap₂, heq₂⟩ :=
    exists_levelStraightening (hA (-1) (.inr rfl)) hη₀ (hseg (-1) (.inr rfl))
      (b := 7 / 2 * a) (R := 9 / 2 * a) (by linarith) (by linarith) (by linarith)
  set η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  have hsub₁ : Ioo (-η) η ⊆ Ioo (-η₁) η₁ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hsub₂ : Ioo (-η) η ⊆ Ioo (-η₂) η₂ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hsub₀ : Ioo (-η) η ⊆ Ioo (-η₀) η₀ :=
    hsub₁.trans (Ioo_subset_Ioo (neg_le_neg hη₁₀) hη₁₀)
  have hwide : Ioo (-(9 / 2 * a)) (9 / 2 * a) ⊆ Ioo (-(5 * a)) (5 * a) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  set Θ : X.carrier × ℝ → X.carrier × ℝ := Θ₁ ∘ Θ₂
  set V : Set (X.carrier × ℝ) := univ ×ˢ Ioo (-η) η
  have hΘsnd : ∀ p, (Θ p).2 = p.2 := fun p => (hsnd₁ _).trans (hsnd₂ p)
  have hΘV : ∀ p ∈ V, Θ p ∈ U := fun p hp => ⟨trivial, (hΘsnd p).symm ▸ hsub₀ hp.2⟩
  have hΘ : ∀ p ∈ V, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Θ p ∧
      PreservesOrientationAt (X.orientation.prod ManifoldOrientation.real)
        (X.orientation.prod ManifoldOrientation.real) Θ p := fun p hp => by
    obtain ⟨h₁, h₂⟩ := hloc₂ p ⟨trivial, hsub₂ hp.2⟩
    obtain ⟨h₃, h₄⟩ := hloc₁ (Θ₂ p) ⟨trivial, (hsnd₂ p).symm ▸ hsub₁ hp.2⟩
    exact ⟨h₁.comp _ _ h₃, h₄.comp h₂ (h₃.mdifferentiableAt (by simp))
      (h₁.mdifferentiableAt (by simp))⟩
  have hΘinj : InjOn Θ V := fun p hp q hq h =>
    hbij₂.injOn ⟨trivial, hsub₂ hp.2⟩ ⟨trivial, hsub₂ hq.2⟩
      (hbij₁.injOn ⟨trivial, (hsnd₂ p).symm ▸ hsub₁ hp.2⟩
        ⟨trivial, (hsnd₂ q).symm ▸ hsub₁ hq.2⟩ h)
  have hΘarc : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ u, |u| ≤ 7 / 2 * a → ∀ s ∈ Ioo (-η) η,
      Θ (A e (u, 0), s) = (A e (u, s), s) := by
    intro e he u hu s hs
    have hu' : u ∈ Ioo (-(9 / 2 * a)) (9 / 2 * a) := abs_lt.1 (by linarith)
    rcases he with rfl | rfl
    · show Θ₁ (Θ₂ (A 1 (u, 0), s)) = _
      rw [hid₂ (A 1 (u, 0), s) (fun ⟨v, hv, hve⟩ => hdisj u (hwide hu') v (hwide hv) hve.symm),
        heq₁ u s hu (hsub₁ hs)]
    · have hmem := hmap₂ (A (-1) (u, 0), s) (mem_image_of_mem _ hu') (hsub₂ hs)
      rw [heq₂ u s hu (hsub₂ hs)] at hmem
      obtain ⟨v, hv, hve⟩ := hmem
      show Θ₁ (Θ₂ (A (-1) (u, 0), s)) = _
      rw [heq₂ u s hu (hsub₂ hs), hid₁ (A (-1) (u, s), s)
        fun ⟨v', hv', hve'⟩ => hdisj v' (hwide hv') v (hwide hv) (hve'.trans hve.symm)]
  have hDmem : ∀ u, |u| ≤ 7 / 2 * a → ∀ s ∈ Ioo (-η) η, (u, s) ∈ D := fun u hu s hs =>
    ⟨abs_lt.1 (by linarith), hsub₀ hs⟩
  have harc : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ u, |u| ≤ 7 / 2 * a → ∀ s ∈ Ioo (-η) η,
      P (Θ (A e (u, 0), s)) = F e (u, s) := fun e he u hu s hs => by
    have hD := hDmem u hu s hs
    rw [hΘarc e he u hu s hs, show (A e (u, s), s) = H e (u, s) from
      Prod.ext rfl (hH2 e he _ hD).symm, (hH e he _ hD).2]
  -- where the frame meets the window
  set inner : Set X.carrier := (fun u => A 1 (u, 0)) '' Icc (-(2 * a)) (2 * a) ∪
    (fun u => A (-1) (u, 0)) '' Icc (-(2 * a)) (2 * a)
  have hnotinner : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ u, A e (u, 0) ∉ inner → 2 * a < |u| :=
    fun e he u hu => by
      by_contra! hle
      rcases he with rfl | rfl
      · exact hu (.inl ⟨u, abs_le.1 hle, rfl⟩)
      · exact hu (.inr ⟨u, abs_le.1 hle, rfl⟩)
  have hwin : ∀ q ∈ slabWindow r, ∀ p ∈ innerᶜ ×ˢ Ioo (-η) η, P (Θ p) = B.chart q →
      ∃ e u : ℝ, (e = 1 ∨ e = -1) ∧ |u| < 3 * a ∧ 4 * a ^ 2 ≤ u ^ 2 ∧ p.1 = A e (u, 0) ∧
        q = saddleArc a δ e (u, p.2) := by
    intro q hq p hp he
    have hval : g (B.chart q) = c + p.2 := by
      rw [← he, hPval _ (hΘV p ⟨trivial, hp.2⟩), hΘsnd]
    rw [hg_def, B.perturb_chart δ (slabWindow_subset hr hq), add_assoc, add_left_cancel_iff]
      at hval
    obtain ⟨e, u, he', hu, hqe⟩ :=
      exists_saddleArc_eq (η := η₀) ha le_rfl hδ hδa (hsub₀ hp.2) hq.1 hval
    have hu' : |u| ≤ 7 / 2 * a := by linarith
    have hpe : p = (A e (u, 0), p.2) := hΘinj ⟨trivial, hp.2⟩ ⟨trivial, hp.2⟩
      (hPinj (hΘV p ⟨trivial, hp.2⟩) (hΘV _ ⟨trivial, hp.2⟩)
        (by rw [he, harc e he' u hu' _ hp.2, hqe]; rfl))
    have hp1 : p.1 = A e (u, 0) := (congrArg Prod.fst hpe :)
    have h2 := hnotinner e he' u (hp1 ▸ hp.1)
    exact ⟨e, u, he', hu, by nlinarith [sq_abs u], hp1, hqe⟩
  have hbump : ∀ p ∈ innerᶜ ×ˢ Ioo (-η) η, B.bump (P (Θ p)) = 0 := fun p hp => by
    by_cases hw : P (Θ p) ∈ B.chart '' slabWindow r
    · obtain ⟨q, hq, he⟩ := hw
      obtain ⟨e, u, he', -, hu2, -, hqe⟩ := hwin q hq p hp he.symm
      rw [← he, B.bump_chart (slabWindow_subset hr hq)]
      refine boxBump_eq_zero ha (.inl ?_)
      rw [hqe]
      simp only [saddleArc]
      rcases he' with rfl | rfl <;> simpa using hu2
    · exact B.bump_eq_zero_of_notMem_window hw
  refine ⟨η, ⟨{
    inner := inner
    isClosed_inner := ?_
    toFun := P ∘ Θ
    apply_toFun := fun p hp => ?_
    injOn := fun p hp q hq h => hΘinj ⟨trivial, hp.2⟩ ⟨trivial, hq.2⟩
      (hPinj (hΘV p ⟨trivial, hp.2⟩) (hΘV q ⟨trivial, hq.2⟩) h)
    isLocalDiffeomorphOn := fun p =>
      (hΘ p.1 ⟨trivial, p.2.2⟩).1.comp _ _ (hPl _ (hΘV p.1 ⟨trivial, p.2.2⟩))
    preserves := fun p hp => (hPo _ (hΘV p ⟨trivial, hp.2⟩)).comp (hΘ p ⟨trivial, hp.2⟩).2
      ((hPl _ (hΘV p ⟨trivial, hp.2⟩)).mdifferentiableAt (by simp))
      ((hΘ p ⟨trivial, hp.2⟩).1.mdifferentiableAt (by simp))
    cover := fun w hw => ?_
    arc := fun e u => A e (u, 0)
    thin := ⟨hη, ?_⟩
    isSegment := fun e he => ⟨(hseg e he).contMDiffOn.mono hwide, (hseg e he).injOn.mono hwide,
      fun u hu => (hseg e he).preserves u (hwide hu)⟩
    disjoint := ?_
    inner_eq := rfl
    toFun_arc := fun e he u hu hu' s hs => ?_
    mem_window := fun q hq p hp he => ?_ }⟩⟩
  · have hI : Icc (-(2 * a)) (2 * a) ⊆ Ioo (-(5 * a)) (5 * a) :=
      Icc_subset_Ioo (by linarith) (by linarith)
    exact ((isCompact_Icc.image_of_continuousOn
      ((hseg 1 (.inl rfl)).contMDiffOn.continuousOn.mono hI)).union
      (isCompact_Icc.image_of_continuousOn
        ((hseg (-1) (.inr rfl)).contMDiffOn.continuousOn.mono hI))).isClosed
  · have h := hPval _ (hΘV p ⟨trivial, hp.2⟩)
    rw [hg_def, CriticalBox.perturb, hbump p hp, mul_zero, add_zero, hΘsnd] at h
    exact h
  · refine or_iff_not_imp_left.2 fun hwin' => ?_
    have hgw : g w = f w := by
      rw [hg_def, CriticalBox.perturb, B.bump_eq_zero_of_notMem_window hwin', mul_zero, add_zero]
    have hsw : f w - c ∈ Ioo (-η) η := abs_lt.1 hw
    obtain ⟨l, hl, hle⟩ := hPsurj w (by rw [hgw]; exact abs_lt.2 (hsub₀ hsw))
    have hl2 : l.2 = f w - c := by linarith [hle ▸ hPval l hl]
    obtain ⟨m, hm, hme⟩ := hbij₁.surjOn (show l ∈ _ from ⟨trivial, hsub₁ (hl2 ▸ hsw)⟩)
    have hm2 : m.2 = f w - c := by rw [← hl2, ← hme, hsnd₁]
    obtain ⟨p, hp, hpe⟩ := hbij₂.surjOn (show m ∈ _ from ⟨trivial, hsub₂ (hm2 ▸ hsw)⟩)
    have hp2 : p.2 = f w - c := by rw [← hm2, ← hpe, hsnd₂]
    have hpw : P (Θ p) = w := by rw [show Θ p = l from (congrArg Θ₁ hpe).trans hme, hle]
    refine ⟨p, ⟨fun hin => hwin' ?_, hp2 ▸ hsw⟩, hpw⟩
    obtain ⟨e, he, u, hu, hpu⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∃ u, |u| ≤ 2 * a ∧
        p.1 = A e (u, 0) := by
      rcases hin with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
      · exact ⟨1, .inl rfl, u, abs_le.2 hu, he.symm⟩
      · exact ⟨-1, .inr rfl, u, abs_le.2 hu, he.symm⟩
    refine ⟨saddleArc a δ e (u, p.2), ⟨?_, ?_⟩, ?_⟩
    · simp only [saddleArc, abs_neg, abs_mul]
      rcases he with rfl | rfl <;> simp <;> linarith
    · simp only [saddleArc, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hR : Real.sqrt (saddleRadicand a δ (u, p.2)) < 4 * a := by
        rw [Real.sqrt_lt' (by linarith), saddleRadicand]
        obtain ⟨s₁, s₂⟩ := hsub₀ (hp2 ▸ hsw : p.2 ∈ Ioo (-η) η)
        have := (narrowBump_mem (a := a) u).2
        nlinarith [sq_abs u, abs_nonneg u]
      rcases he with rfl | rfl <;> simpa using hR
    · have h := harc e he u (by linarith) p.2 (hp2 ▸ hsw)
      rw [← hpu] at h
      exact h.symm.trans hpw
  · have : η ≤ η₀ := (min_le_left _ _).trans hη₁₀
    nlinarith
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hve⟩
    exact hdisj u (hwide hu) v (hwide hv) hve.symm
  · show P (Θ (A e (u, 0), s)) = B.chart (saddleArc a 0 e (u, s))
    have h4 : 4 * a ^ 2 ≤ u ^ 2 := by nlinarith [sq_abs u]
    rw [harc e he u hu' s hs, saddleArc_eq_of_le ha (show 4 * a ^ 2 ≤ (u, s).1 ^ 2 from h4)]
    exact congrArg B.chart (saddleArc_eq_of_le ha h4)
  · obtain ⟨e, u, he', hu, hu2, hp1, hqe⟩ := hwin q hq p hp he
    refine ⟨e, u, he', hu, hp1, hqe.trans ?_⟩
    rw [saddleArc_eq_of_le ha (show 4 * a ^ 2 ≤ (u, p.2).1 ^ 2 from hu2),
      saddleArc_eq_of_le ha (show 4 * a ^ 2 ≤ (u, p.2).1 ^ 2 from hu2)]

end Canon.TQFT
