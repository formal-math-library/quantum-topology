import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningBranches
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Glue
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Other.Proofs.Skein.SkeinCategory
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Stacks of ribbon diagrams

Two ribbon diagrams of a surface that follow each other have a stack: both are moved into
`S × [0, 1]` by changes of height that halve them away from the middle face, and the two graphs
are glued along the middle height.

## Main results

* `Canon.SkeinDiagram.exists_isStack`.
-/

noncomputable section

open Set Filter Function CategoryTheory
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type w} [TopologicalSpace S] [ChartedSpace H S]
  {V : Type u} {Coupon : List (TangleEnd V) → List (TangleEnd V) → Type v}

omit [FiniteDimensional ℝ E] in
/-- The differential of a change of height. -/
lemma hasMFDerivAt_changeHeight {f : ℝ → ℝ} {z : S × ℝ} {c : ℝ} (hf : HasDerivAt f c z.2) :
    HasMFDerivAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map id f) z
      ((ContinuousLinearMap.fst ℝ E ℝ).prod (c • ContinuousLinearMap.snd ℝ E ℝ)) := by
  have h₁ : HasMFDerivAt (I.prod 𝓘(ℝ)) I (Prod.fst : S × ℝ → S) z
      (ContinuousLinearMap.fst ℝ E ℝ) := hasMFDerivAt_fst z
  have h₂ : HasMFDerivAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) (Prod.snd : S × ℝ → ℝ) z
      (ContinuousLinearMap.snd ℝ E ℝ) := hasMFDerivAt_snd z
  have h := h₁.prodMk ((hf.hasFDerivAt.hasMFDerivAt (E := ℝ)).comp z h₂)
  refine HasMFDerivAt.congr_mfderiv h ?_
  refine ContinuousLinearMap.ext fun w => Prod.ext rfl ?_
  show w.2 • c = c * w.2
  rw [smul_eq_mul, mul_comm]

omit [FiniteDimensional ℝ E] in
/-- A change of height with nowhere vanishing derivative is an immersion. -/
lemma injective_mfderiv_changeHeight {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h0 : ∀ t, deriv f t ≠ 0) (z : S × ℝ) :
    Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map id f) z) := by
  rw [(hasMFDerivAt_changeHeight (hf z.2).hasDerivAt).mfderiv]
  intro a b h
  have h₁ : a.1 = b.1 := (congrArg (fun q : E × ℝ => q.1) h :)
  have h₂ : deriv f z.2 * a.2 = deriv f z.2 * b.2 := (congrArg (fun q : E × ℝ => q.2) h :)
  exact Prod.ext h₁ (mul_left_cancel₀ (h0 _) h₂)

namespace SkeinObject

omit [FiniteDimensional ℝ E] in
/-- A change of height moves vertical ribbons to vertical ribbons. -/
lemma column_map (X : SkeinObject V I S) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h0 : ∀ t, 0 < deriv f t) (J : Set ℝ) :
    (X.column Coupon J).map (Prod.map id f) = X.column Coupon (f '' J) := by
  have hmap : ∀ (x : S) (h : ℝ) (a : E) (b : ℝ),
      tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map id f) ⟨(x, h), (a, b)⟩ =
        (⟨(x, f h), (a, deriv f h * b)⟩ : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)) := by
    intro x h a b
    simp only [tangentMap, (hasMFDerivAt_changeHeight (I := I) (z := (x, h))
      (hf h).hasDerivAt).mfderiv]
    rfl
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (image_empty _)
  · rintro ⟨_, ⟨i, h, hh, r, hr, rfl⟩, rfl⟩
    refine ⟨i, f h, mem_image_of_mem f hh, deriv f h * r, mul_pos (h0 h) hr, ?_⟩
    simp only [RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour]
    erw [hmap, hmap]
    cases X.upward i <;> simp
  · rintro ⟨i, _, ⟨h, hh, rfl⟩, r, hr, rfl⟩
    refine ⟨_, ⟨i, h, hh, r / deriv f h, div_pos hr (h0 h), rfl⟩, ?_⟩
    simp only [RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour]
    erw [hmap, hmap]
    cases X.upward i <;> simp [mul_div_cancel₀ _ (h0 h).ne']

omit [FiniteDimensional ℝ E] in
/-- The part in a range of heights of vertical ribbons. -/
lemma restrict_column (X : SkeinObject V I S) (J K : Set ℝ) :
    (X.column Coupon J).restrict {z | z.2 ∈ K} = X.column Coupon (J ∩ K) := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨fun h => h.1, fun h => h.elim⟩)
  · rintro ⟨⟨i, h, hh, r, hr, rfl⟩, hK⟩
    exact ⟨i, h, ⟨hh, hK⟩, r, hr, rfl⟩
  · rintro ⟨i, h, ⟨hh, hK⟩, r, hr, rfl⟩
    exact ⟨⟨i, h, hh, r, hr, rfl⟩, hK⟩

omit [FiniteDimensional ℝ E] in
/-- Vertical ribbons over two sets of heights together. -/
lemma column_union (X : SkeinObject V I S) (J K : Set ℝ) :
    (X.column Coupon J).union (X.column Coupon K) = X.column Coupon (J ∪ K) := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (union_empty _)
  · rintro (⟨i, h, hh, r, hr, rfl⟩ | ⟨i, h, hh, r, hr, rfl⟩)
    exacts [⟨i, h, .inl hh, r, hr, rfl⟩, ⟨i, h, .inr hh, r, hr, rfl⟩]
  · rintro ⟨i, h, hh | hh, r, hr, rfl⟩
    exacts [.inl ⟨i, h, hh, r, hr, rfl⟩, .inr ⟨i, h, hh, r, hr, rfl⟩]

omit [FiniteDimensional ℝ E] in
/-- The points of vertical ribbons. -/
lemma mem_of_mem_points_column {X : SkeinObject V I S} {J : Set ℝ} {z : S × ℝ}
    (h : z ∈ (X.column Coupon J).points) : (∃ i, z.1 = (X.point i).proj) ∧ z.2 ∈ J := by
  rcases h with ⟨_, ⟨i, t, ht, r, -, rfl⟩, rfl⟩ | h
  · exact ⟨⟨i, rfl⟩, ht⟩
  · obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 h
    exact hc.elim

end SkeinObject

namespace SkeinDiagram

variable [IsManifold I ∞ S] [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y Z : SkeinObject V I S}

omit [FiniteDimensional ℝ E] in
/-- A diagram is vertical ribbons in collars of the two faces and a part strictly between. -/
lemma exists_picture_eq (T : SkeinDiagram X Y) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∃ M : RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ),
      (∀ z ∈ M.points, z.2 ∈ Ioo η (1 - η)) ∧
      (∀ d ∈ M.ribbons, d.direction.proj = d.framed.proj) ∧
      T.picture =
        ((X.column (CouponColour V) (Icc 0 η)).union
          (Y.column (CouponColour V) (Icc (1 - η) 1))).union M := by
  obtain ⟨η, h0, h1, hcollar⟩ := T.collar
  refine ⟨η, h0, h1, T.picture.restrict {z | z.2 ∈ Ioo η (1 - η)}, ?_, ?_, ?_⟩
  · rintro z (⟨d, hd, rfl⟩ | hz)
    · exact hd.2
    obtain ⟨c, ⟨hc, -⟩, p, rfl⟩ := mem_iUnion₂.1 hz
    by_contra hn
    have : c ∈ (T.picture.restrict {z | z.2 ∉ Ioo η (1 - η)}).coupons := ⟨hc, p, hn⟩
    rw [hcollar] at this
    exact this.elim id id
  · rintro d ⟨⟨e, t, -, r, -, rfl⟩, -⟩
    cases e <;> rfl
  · rw [← hcollar]
    exact (RibbonPicture.union_restrict_compl _ _).symm

/-- A change of height that halves the heights up to `c` and takes `1` to `3 / 4`. -/
lemma exists_changeHeight {c : ℝ} (hc : c < 1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t ≤ c, f t = t / 2) ∧
      f 1 = 3 / 4 := by
  have hg : 0 < expNegInvGlue (1 - c) := expNegInvGlue.pos_of_pos (by linarith)
  set K : ℝ := (1 / 4) / expNegInvGlue (1 - c) with hK
  have hd : Differentiable ℝ fun t => expNegInvGlue (t - c) :=
    (expNegInvGlue.contDiff (n := 1).differentiable (by simp)).comp
      (differentiable_id.sub_const c)
  refine ⟨fun t => t / 2 + K * expNegInvGlue (t - c), ?_, fun t => ?_, fun t ht => ?_, ?_⟩
  · exact (contDiff_id.div_const _).add
      (contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)))
  · have hm : 0 ≤ deriv (fun t => expNegInvGlue (t - c)) t :=
      (expNegInvGlue.monotone.comp fun a b h => sub_le_sub_right h c).deriv_nonneg
    have hdd : HasDerivAt (fun t => t / 2 + K * expNegInvGlue (t - c))
        (1 / 2 + K * deriv (fun t => expNegInvGlue (t - c)) t) t :=
      ((hasDerivAt_id' t).div_const 2).fun_add ((hd t).hasDerivAt.const_mul K)
    rw [hdd.deriv]
    have : 0 ≤ K * deriv (fun t => expNegInvGlue (t - c)) t := mul_nonneg (by positivity) hm
    linarith
  · simp [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ht)]
  · show (1 : ℝ) / 2 + K * expNegInvGlue (1 - c) = 3 / 4
    rw [hK, div_mul_cancel₀ _ hg.ne']
    norm_num

/-- A change of height that takes `0` to `1 / 4` and moves the heights from `c` on as the
halving into the upper half does. -/
lemma exists_changeHeight' {c : ℝ} (hc : 0 < c) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t, c ≤ t → f t = (t + 1) / 2) ∧
      f 0 = 1 / 4 := by
  obtain ⟨f, hf, hf', hlow, h1⟩ := exists_changeHeight (c := 1 - c) (by linarith)
  refine ⟨fun t => 1 - f (1 - t), contDiff_const.sub (hf.comp (contDiff_const.sub contDiff_id)),
    fun t => ?_, fun t ht => ?_, by norm_num [h1]⟩
  · have hdd : HasDerivAt (fun t => 1 - f (1 - t)) (-(deriv f (1 - t) * -1)) t :=
      ((hf.differentiable (by simp) (1 - t)).hasDerivAt.comp t
        ((hasDerivAt_id' t).const_sub 1)).const_sub 1
    rw [hdd.deriv]
    simpa using hf' (1 - t)
  · show 1 - f (1 - t) = (t + 1) / 2
    rw [hlow (1 - t) (by linarith)]
    ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Two changes of height that agree near the heights of a picture move it alike. -/
lemma map_congr {M : RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)} {f g : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hM : ∀ z ∈ M.points, z.2 ∈ U)
    (hdir : ∀ d ∈ M.ribbons, d.direction.proj = d.framed.proj) (h : EqOn f g U) :
    M.map (Prod.map id f) =
      (M.map (Prod.map id g) : RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)) := by
  have ht : ∀ v : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ), v.proj.2 ∈ U →
      tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map id f) v =
        tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map id g) v := by
    intro v hv
    have he : (Prod.map id f : S × ℝ → S × ℝ) =ᶠ[𝓝 v.proj] Prod.map id g :=
      eventually_of_mem ((hU.preimage continuous_snd).mem_nhds hv)
        fun z hz => Prod.ext rfl (h hz)
    refine Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
    show mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map id f) v.proj v.2 =
      mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (Prod.map id g) v.proj v.2
    rw [he.mfderiv_eq]
    rfl
  refine Prod.ext (image_congr fun d hd => ?_) (image_congr fun c hc => ?_)
  · have hd' : d.framed.proj.2 ∈ U := hM _ (.inl ⟨d, hd, rfl⟩)
    refine Prod.ext (ht _ hd') (Prod.ext (ht _ ?_) rfl)
    rw [hdir d hd]
    exact hd'
  · refine Prod.ext (funext fun p => Prod.ext rfl ?_) rfl
    exact h (hM _ (.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩)))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The points of vertical ribbons in collars and of a part between. -/
lemma mem_of_mem_points_union {A B : SkeinObject V I S} {J K : Set ℝ}
    {M : RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)} {z : S × ℝ}
    (h : z ∈ (((A.column (CouponColour V) J).union (B.column (CouponColour V) K)).union M).points) :
    ((∃ i, z.1 = (A.point i).proj) ∧ z.2 ∈ J) ∨ ((∃ i, z.1 = (B.point i).proj) ∧ z.2 ∈ K) ∨
      z ∈ M.points := by
  rw [RibbonPicture.points_union, RibbonPicture.points_union] at h
  rcases h with (h | h) | h
  exacts [.inl (SkeinObject.mem_of_mem_points_column h),
    .inr (.inl (SkeinObject.mem_of_mem_points_column h)), .inr (.inr h)]

omit [FiniteDimensional ℝ E] in
/-- An increasing continuous function carries an interval onto an interval. -/
lemma image_Icc_eq {f : ℝ → ℝ} (hc : Continuous f) (hm : Monotone f) {a b : ℝ} (h : a ≤ b) :
    f '' Icc a b = Icc (f a) (f b) :=
  (hm.mapsTo_Icc.image_subset).antisymm (intermediate_value_Icc h hc.continuousOn)

/-- Two diagrams that follow each other have a stack. -/
theorem exists_isStack [T2Space S] (T : SkeinDiagram X Y) (T' : SkeinDiagram Y Z) :
    ∃ U : SkeinDiagram X Z, T.IsStack T' U := by
  obtain ⟨η, hη, hη2, M, hM, hMdir, hT⟩ := T.exists_picture_eq
  obtain ⟨η', hη', hη2', M', hM', hMdir', hT'⟩ := T'.exists_picture_eq
  obtain ⟨f, hf, hfd, hflow, hf1⟩ := exists_changeHeight (c := 1 - η) (by linarith)
  obtain ⟨g, hg, hgd, hgup, hg0⟩ := exists_changeHeight' hη'
  set up : ℝ → ℝ := fun t => (t + 1) / 2 with hupdef
  set half : ℝ → ℝ := fun t => t / 2 with hhalfdef
  have hhd : ∀ t, deriv half t = 1 / 2 := fun t => ((hasDerivAt_id' t).div_const 2).deriv
  have hud : ∀ t, deriv up t = 1 / 2 := fun t =>
    (((hasDerivAt_id' t).add_const (1 : ℝ)).div_const 2).deriv
  have hh : Differentiable ℝ half := differentiable_id.div_const 2
  have hu : Differentiable ℝ up := (differentiable_id.add_const 1).div_const 2
  have hsmooth : ∀ {a : ℝ → ℝ}, ContDiff ℝ ∞ a →
      ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (Prod.map id a : S × ℝ → S × ℝ) :=
    fun ha => contMDiff_id.prodMap ha.contMDiff
  have hinj : ∀ {a : ℝ → ℝ}, (∀ t, 0 < deriv a t) →
      Injective (Prod.map id a : S × ℝ → S × ℝ) :=
    fun ha => injective_id.prodMap (strictMono_of_deriv_pos ha).injective
  have himage : ∀ {a : ℝ → ℝ} (_ : Differentiable ℝ a) (_ : ∀ t, 0 < deriv a t) {p q : ℝ},
      p ≤ q → a '' Icc p q = Icc (a p) (a q) := fun ha ha' _ _ h =>
    image_Icc_eq ha.continuous (strictMono_of_deriv_pos ha').monotone h
  let T₁ := T.graph.map (hsmooth hf) (hinj hfd)
    (injective_mfderiv_changeHeight (hf.differentiable (by simp)) fun t => (hfd t).ne')
  let T₂ := T'.graph.map (hsmooth hg) (hinj hgd)
    (injective_mfderiv_changeHeight (hg.differentiable (by simp)) fun t => (hgd t).ne')
  set Mh := (M.map (Prod.map id half) :
    RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)) with hMh
  set Mu := (M'.map (Prod.map id up) :
    RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)) with hMu
  have hMhz : ∀ z ∈ Mh.points, η / 2 < z.2 ∧ z.2 < (1 - η) / 2 := by
    intro z hz
    rw [hMh, RibbonPicture.points_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    show η / 2 < w.2 / 2 ∧ w.2 / 2 < (1 - η) / 2
    exact ⟨by linarith [(hM w hw).1], by linarith [(hM w hw).2]⟩
  have hMuz : ∀ z ∈ Mu.points, (1 + η') / 2 < z.2 ∧ z.2 < 1 - η' / 2 := by
    intro z hz
    rw [hMu, RibbonPicture.points_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    show (1 + η') / 2 < (w.2 + 1) / 2 ∧ (w.2 + 1) / 2 < 1 - η' / 2
    exact ⟨by linarith [(hM' w hw).1], by linarith [(hM' w hw).2]⟩
  -- the pictures of the moved diagrams and of the halved ones
  have hT₁ : RibbonPicture.ofGraph T₁ = ((X.column (CouponColour V) (Icc 0 (η / 2))).union
      (Y.column (CouponColour V) (Icc ((1 - η) / 2) (3 / 4)))).union Mh := by
    rw [EmbeddedRibbonGraph.ofGraph_map]
    show T.picture.map (Prod.map id f) = _
    rw [hT, RibbonPicture.map_union, RibbonPicture.map_union,
      SkeinObject.column_map X (hf.differentiable (by simp)) hfd,
      SkeinObject.column_map Y (hf.differentiable (by simp)) hfd,
      himage (hf.differentiable (by simp)) hfd hη.le,
      himage (hf.differentiable (by simp)) hfd (by linarith : 1 - η ≤ 1),
      map_congr isOpen_Iio (fun z hz => (hM z hz).2) hMdir (fun t ht => hflow t (le_of_lt ht)),
      hflow 0 (by linarith), hflow η (by linarith), hflow (1 - η) le_rfl, hf1, zero_div]
  have hT₂ : RibbonPicture.ofGraph T₂ =
      ((Y.column (CouponColour V) (Icc (1 / 4) ((1 + η') / 2))).union
      (Z.column (CouponColour V) (Icc (1 - η' / 2) 1))).union Mu := by
    rw [EmbeddedRibbonGraph.ofGraph_map]
    show T'.picture.map (Prod.map id g) = _
    rw [hT', RibbonPicture.map_union, RibbonPicture.map_union,
      SkeinObject.column_map Y (hg.differentiable (by simp)) hgd,
      SkeinObject.column_map Z (hg.differentiable (by simp)) hgd,
      himage (hg.differentiable (by simp)) hgd hη'.le,
      himage (hg.differentiable (by simp)) hgd (by linarith : 1 - η' ≤ 1),
      map_congr isOpen_Ioi (fun z hz => (hM' z hz).1) hMdir' (fun t ht => hgup t (le_of_lt ht)),
      hg0, hgup η' le_rfl, hgup (1 - η') (by linarith), hgup 1 (by linarith), add_comm η' 1,
      show (1 - η' + 1) / 2 = 1 - η' / 2 by ring, show ((1 : ℝ) + 1) / 2 = 1 by norm_num]
  have hlow : T.picture.map (Prod.map id half) = ((X.column (CouponColour V) (Icc 0 (η / 2))).union
      (Y.column (CouponColour V) (Icc ((1 - η) / 2) (1 / 2)))).union Mh := by
    rw [hT, RibbonPicture.map_union, RibbonPicture.map_union,
      SkeinObject.column_map X hh fun t => by rw [hhd]; norm_num,
      SkeinObject.column_map Y hh fun t => by rw [hhd]; norm_num,
      himage hh (fun t => by rw [hhd]; norm_num) hη.le,
      himage hh (fun t => by rw [hhd]; norm_num) (by linarith : 1 - η ≤ 1)]
    simp [half]
    rfl
  have hupp : T'.picture.map (Prod.map id up) =
      ((Y.column (CouponColour V) (Icc (1 / 2) ((1 + η') / 2))).union
        (Z.column (CouponColour V) (Icc (1 - η' / 2) 1))).union Mu := by
    rw [hT', RibbonPicture.map_union, RibbonPicture.map_union,
      SkeinObject.column_map Y hu fun t => by rw [hud]; norm_num,
      SkeinObject.column_map Z hu fun t => by rw [hud]; norm_num,
      himage hu (fun t => by rw [hud]; norm_num) hη'.le,
      himage hu (fun t => by rw [hud]; norm_num) (by linarith : 1 - η' ≤ 1)]
    simp only [up]
    rw [zero_add, add_comm η' 1, show (1 - η' + 1) / 2 = 1 - η' / 2 by ring,
      show ((1 : ℝ) + 1) / 2 = 1 by norm_num]
  -- the set along which the two are glued
  set U : Set (S × ℝ) := {z | z.2 ∈ Ioi (1 / 2 : ℝ)} with hUdef
  classical
  let P : Finset (S × ℝ) := Finset.univ.image fun i => ((Y.point i).proj, (1 / 2 : ℝ))
  have hP : ∀ z : S × ℝ, (∃ i, z.1 = (Y.point i).proj) → z.2 = 1 / 2 → z ∈ (P : Set (S × ℝ)) := by
    rintro ⟨x, h⟩ ⟨i, rfl : x = _⟩ (rfl : h = 1 / 2)
    simp [P]
  have hP' : ∀ z ∈ (P : Set (S × ℝ)), z.2 = 1 / 2 := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    rfl
  have hge : ∀ {A : Set (S × ℝ)} {z : S × ℝ}, z ∈ closure (A ∩ U) → 1 / 2 ≤ z.2 := fun hz =>
    closure_minimal (fun w hw => le_of_lt (show 1 / 2 < (w : S × ℝ).2 from hw.2))
      (isClosed_le continuous_const continuous_snd) hz
  have hcoupon : ∀ {G : EmbeddedRibbonGraph V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)}
      {A B : SkeinObject V I S} {J K : Set ℝ}
      {N : RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ)},
      RibbonPicture.ofGraph G = ((A.column (CouponColour V) J).union
        (B.column (CouponColour V) K)).union N →
      ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c p ∈ N.points := by
    intro G A B J K N h c p hp
    have hc : ((fun q : Icc (0 : ℝ × ℝ) 1 => G.coupon c q), G.label c) ∈
        (RibbonPicture.ofGraph G).coupons := ⟨c, rfl⟩
    rw [h] at hc
    exact .inr (mem_iUnion₂.2 ⟨_, hc.resolve_left (fun h => h.elim id id), ⟨p, hp⟩, rfl⟩)
  have hfree₁ : ∀ i b k, T₁.endpoint (i, b) = Sum.inr k →
      (T₁.edge i ((b : ℕ) : ℝ)).proj.2 = 0 ∨ (T₁.edge i ((b : ℕ) : ℝ)).proj.2 = 3 / 4 := by
    intro i b k hk
    show f (T.graph.edge i _).proj.2 = 0 ∨ f (T.graph.edge i _).proj.2 = 3 / 4
    rcases T.free_end i b k hk with h | h <;> rw [h]
    · exact .inl (by rw [hflow 0 (by linarith), zero_div])
    · exact .inr hf1
  have hfree₂ : ∀ i b k, T₂.endpoint (i, b) = Sum.inr k →
      (T₂.edge i ((b : ℕ) : ℝ)).proj.2 = 1 / 4 ∨ (T₂.edge i ((b : ℕ) : ℝ)).proj.2 = 1 := by
    intro i b k hk
    show g (T'.graph.edge i _).proj.2 = 1 / 4 ∨ g (T'.graph.edge i _).proj.2 = 1
    rcases T'.free_end i b k hk with h | h <;> rw [h]
    · exact .inl hg0
    · exact .inr (by rw [hgup 1 (by linarith)]; norm_num)
  set W : Set (S × ℝ) := {z | z.2 ∈ Ioo ((1 - η) / 2) ((1 + η') / 2)}
  have hcol0 : ∀ (A : SkeinObject V I S) {J : Set ℝ}, J = ∅ →
      A.column (CouponColour V) J = (∅, ∅) := fun A J hJ => by
    subst hJ
    refine Prod.ext (eq_empty_iff_forall_notMem.2 ?_) rfl
    rintro _ ⟨i, h, hh, -⟩
    exact hh
  have hag : (RibbonPicture.ofGraph T₁).restrict W = (RibbonPicture.ofGraph T₂).restrict W := by
    have hd₁ : Disjoint Mh.points W :=
      disjoint_left.2 fun z hz hw => (lt_asymm hw.1) (hMhz z hz).2
    have hd₂ : Disjoint Mu.points W :=
      disjoint_left.2 fun z hz hw => (lt_asymm hw.2) (hMuz z hz).1
    rw [hT₁, hT₂]
    simp only [RibbonPicture.restrict_union, W, SkeinObject.restrict_column]
    rw [RibbonPicture.restrict_eq_empty hd₁, RibbonPicture.restrict_eq_empty hd₂,
      hcol0 X (by ext t; simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_empty_iff_false,
        iff_false]; intro h; linarith),
      hcol0 Z (by ext t; simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_empty_iff_false,
        iff_false]; intro h; linarith),
      inter_eq_right.2 (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith))),
      inter_eq_right.2 (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) le_rfl))]
    refine Prod.ext ?_ ?_ <;> simp [RibbonPicture.union, RibbonPicture.ribbons,
      RibbonPicture.coupons]
  obtain ⟨G, hG, hGfree⟩ := RibbonPicture.exists_glue_graph T₁ T₂ (U := U)
    (isOpen_lt continuous_const continuous_snd) P
    (disjoint_left.2 fun z hz hU => (hP' z hz).not_gt (hU : (1 / 2 : ℝ) < z.2))
    (fun z hz => (hge hz.1).eq_or_lt.elim (fun h => by
        rcases mem_of_mem_points_union (hT₁ ▸ (.inl hz.2 : z ∈ (RibbonPicture.ofGraph T₁).points))
          with ⟨-, hJ⟩ | ⟨hi, -⟩ | hz'
        · linarith [hJ.2]
        · exact .inr (hP z hi h.symm)
        · linarith [(hMhz z hz').2]) fun h => .inl h)
    (fun z hz => (hge hz.1).eq_or_lt.elim (fun h => by
        rcases mem_of_mem_points_union (hT₂ ▸ (.inl hz.2 : z ∈ (RibbonPicture.ofGraph T₂).points))
          with ⟨hi, -⟩ | ⟨-, hK⟩ | hz'
        · exact .inr (hP z hi h.symm)
        · linarith [hK.1]
        · linarith [(hMuz z hz').1]) fun h => .inl h)
    (fun c => .inr fun p hp hm => by
      have := (hMhz _ (hcoupon hT₁ c p hp)).2
      rcases hm with hm | hm
      · linarith [show (1 / 2 : ℝ) < (T₁.coupon c p).2 from hm]
      · linarith [hP' _ hm])
    (fun c => .inl fun p hp => show (1 / 2 : ℝ) < (T₂.coupon c p).2 by
      linarith [(hMuz _ (hcoupon hT₂ c p hp)).1])
    (fun i b k hk hm => by rcases hfree₁ i b k hk with h | h <;> linarith [hP' _ hm])
    (fun i b k hk hm => by rcases hfree₂ i b k hk with h | h <;> linarith [hP' _ hm])
    (fun x hx => ⟨W, isOpen_Ioo.preimage continuous_snd,
      (by rw [show x.2 = 1 / 2 from hP' x hx]; constructor <;> linarith :
        x.2 ∈ Ioo ((1 - η) / 2) ((1 + η') / 2)),
      fun d hd =>
        ⟨fun h => ((Set.ext_iff.1 (congrArg Prod.fst hag) d).1 ⟨h, hd⟩).1,
          fun h => ((Set.ext_iff.1 (congrArg Prod.fst hag) d).2 ⟨h, hd⟩).1⟩⟩)
    (R := {z | z.2 ≠ 0 ∧ z.2 ≠ 1})
    (fun i b k hk hm => by
      rcases hfree₁ i b k hk with h | h
      · exact hm.1.1 h
      · exact hm.2 (show (1 / 2 : ℝ) < _ by rw [h]; norm_num))
    (fun i b k hk hm => by
      rcases hfree₂ i b k hk with h | h
      · rcases hm.2 with hm | hm
        · linarith [show (1 / 2 : ℝ) < (T₂.edge i ((b : ℕ) : ℝ)).proj.2 from hm]
        · linarith [hP' _ hm]
      · exact hm.1.2 h)
  -- the common form of the two pictures
  have hshuffle : ∀ A B C B' D F : RibbonPicture V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ),
      ((A.union B).union C).union ((B'.union D).union F) =
        ((A.union D).union (B.union B')).union (C.union F) := fun A B C B' D F => by
    refine Prod.ext ?_ ?_ <;> simp only [RibbonPicture.union, RibbonPicture.ribbons,
      RibbonPicture.coupons] <;> ac_rfl
  have hpic : RibbonPicture.ofGraph G = ((( X.column (CouponColour V) (Icc 0 (η / 2))).union
      (Z.column (CouponColour V) (Icc (1 - η' / 2) 1))).union
        (Y.column (CouponColour V) (Icc ((1 - η) / 2) ((1 + η') / 2)))).union (Mh.union Mu) := by
    have hc : Uᶜ = {z : S × ℝ | z.2 ∈ Iic (1 / 2 : ℝ)} := by
      ext z
      exact (not_lt : ¬(1 / 2 : ℝ) < z.2 ↔ z.2 ≤ 1 / 2)
    rw [hG, hT₁, hT₂, hc]
    simp only [RibbonPicture.restrict_union, hUdef, SkeinObject.restrict_column]
    rw [RibbonPicture.restrict_eq_self (P := Mh) (U := {z : S × ℝ | z.2 ∈ Iic (1 / 2 : ℝ)})
        fun z hz => show z.2 ≤ (1 / 2 : ℝ) by linarith [(hMhz z hz).2],
      RibbonPicture.restrict_eq_self (P := Mu) (U := {z : S × ℝ | z.2 ∈ Ioi (1 / 2 : ℝ)})
        fun z hz => show (1 / 2 : ℝ) < z.2 by linarith [(hMuz z hz).1],
      inter_eq_left.2 (Icc_subset_Iic_iff (by linarith) |>.2 (by linarith) :
        Icc (0 : ℝ) (η / 2) ⊆ Iic (1 / 2)),
      inter_eq_left.2 (Icc_subset_Ioi_iff (by linarith) |>.2 (by linarith) :
        Icc (1 - η' / 2) (1 : ℝ) ⊆ Ioi (1 / 2)),
      hshuffle, SkeinObject.column_union]
    congr 3
    ext t
    simp only [mem_union, mem_inter_iff, mem_Icc, mem_Iic, mem_Ioi]
    constructor
    · rintro (⟨⟨h₁, -⟩, h₂⟩ | ⟨⟨-, h₁⟩, h₂⟩) <;> constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      rcases le_or_gt t (1 / 2) with h | h
      exacts [.inl ⟨⟨h₁, by linarith⟩, h⟩, .inr ⟨⟨by linarith, h₂⟩, h⟩]
  have hη₀ : min η η' / 2 ≤ η / 2 ∧ min η η' / 2 ≤ η' / 2 ∧ 0 < min η η' / 2 :=
    ⟨by linarith [min_le_left η η'], by linarith [min_le_right η η'],
      half_pos (lt_min hη hη')⟩
  refine ⟨⟨G, fun i b k hk => ?_, min η η' / 2, hη₀.2.2, by linarith [hη₀.1], ?_⟩, ?_⟩
  · by_contra hn
    exact hGfree i b k hk (not_or.1 hn)
  · rw [hpic, show {z : S × ℝ | z.2 ∉ Ioo (min η η' / 2) (1 - min η η' / 2)} =
      {z | z.2 ∈ (Ioo (min η η' / 2) (1 - min η η' / 2))ᶜ} from rfl]
    have hd : Disjoint (Mh.union Mu).points
        {z : S × ℝ | z.2 ∈ (Ioo (min η η' / 2) (1 - min η η' / 2))ᶜ} := by
      refine disjoint_left.2 fun z hz hn => hn ?_
      rw [RibbonPicture.points_union] at hz
      rcases hz with hz | hz
      · exact ⟨by linarith [(hMhz z hz).1], by linarith [(hMhz z hz).2]⟩
      · exact ⟨by linarith [(hMuz z hz).1], by linarith [(hMuz z hz).2]⟩
    rw [RibbonPicture.restrict_union, RibbonPicture.restrict_eq_empty hd,
      RibbonPicture.restrict_union, RibbonPicture.restrict_union, SkeinObject.restrict_column,
      SkeinObject.restrict_column, SkeinObject.restrict_column,
      hcol0 Y (by
        ext t
        simp only [mem_inter_iff, mem_Icc, mem_compl_iff, mem_Ioo, mem_empty_iff_false, iff_false]
        exact fun h => h.2 ⟨by linarith, by linarith⟩)]
    have e₁ : Icc 0 (η / 2) ∩ (Ioo (min η η' / 2) (1 - min η η' / 2))ᶜ =
        Icc 0 (min η η' / 2) := by
      ext t
      simp only [mem_inter_iff, mem_Icc, mem_compl_iff, mem_Ioo, not_and_or, not_lt]
      constructor
      · rintro ⟨h, h' | h'⟩ <;> constructor <;> linarith
      · rintro ⟨h, h'⟩
        exact ⟨⟨h, by linarith⟩, .inl h'⟩
    have e₂ : Icc (1 - η' / 2) 1 ∩ (Ioo (min η η' / 2) (1 - min η η' / 2))ᶜ =
        Icc (1 - min η η' / 2) 1 := by
      ext t
      simp only [mem_inter_iff, mem_Icc, mem_compl_iff, mem_Ioo, not_and_or, not_lt]
      constructor
      · rintro ⟨h, h' | h'⟩ <;> constructor <;> linarith
      · rintro ⟨h, h'⟩
        exact ⟨⟨by linarith, h'⟩, .inr h⟩
    rw [e₁, e₂]
    refine Prod.ext ?_ ?_ <;> simp [RibbonPicture.union, RibbonPicture.ribbons,
      RibbonPicture.coupons]
  · show RibbonPicture.ofGraph G = (T.picture.map (Prod.map id half)).union
      (T'.picture.map (Prod.map id up))
    rw [hpic, hlow, hupp, hshuffle, SkeinObject.column_union, Icc_union_Icc_eq_Icc (by linarith)
      (by linarith)]

end SkeinDiagram

end Canon

end
