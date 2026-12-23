/-
Making a homeomorphism a product near an end without moving it near a given closed set.
-/
import Canon.Lemmas.BordismPresentation.Model.CollarStraighten

/-!
# Absorbing an end relative to a closed set

A homeomorphism carries an end of a collar to an end of a collar by the last member of a path of
homeomorphisms of the end, and respects the collars over an open set of the end on which the path
is constant.  It can be changed to be, near the end, the product of the collar coordinate with the
first member of the path, and nothing changes near a closed set that meets the end only over that
open set.  The change is made in an arbitrarily thin part of the collars, so that the closed set
is not moved along them.

## Main results

* `BordismPresentation.ModularFunctor.exists_homeomorph_eq_collar`.
-/

open Set Function Topology Filter Manifold
open scoped unitInterval

noncomputable section

namespace BordismPresentation.ModularFunctor

open BordismPresentation.Model

/-- The half line scaled by a positive factor. -/
def scaleHalfLine {δ : ℝ} (hδ : 0 < δ) : (EuclideanHalfSpace 1) ≃ₜ (EuclideanHalfSpace 1) where
  toFun p := halfLineMk (δ * halfLineCoord p)
  invFun p := halfLineMk (halfLineCoord p / δ)
  left_inv p := by
    simp [halfLineCoord_mk_of_nonneg (mul_nonneg hδ.le (halfLineCoord_nonneg p)), hδ.ne',
      halfLineMk_coord]
  right_inv p := by
    simp only
    rw [halfLineCoord_mk_of_nonneg (div_nonneg (halfLineCoord_nonneg p) hδ.le),
      mul_div_cancel₀ _ hδ.ne', halfLineMk_coord]
  continuous_toFun := continuous_halfLineMk.comp (continuous_const.mul continuous_halfLineCoord)
  continuous_invFun := continuous_halfLineMk.comp (continuous_halfLineCoord.div_const _)

variable {X Y F F' : Type*}

/-- The self-map of `Y` which moves the point `d (t, y)` to `d (t, Φ t y)` and fixes the points
outside the collar `d`. -/
def collarTwist (d : EuclideanHalfSpace 1 × F → Y) (Φ : ℝ → F → F) (y : Y) : Y := by
  classical
  exact if h : y ∈ range d then d (h.choose.1, Φ (halfLineCoord h.choose.1) h.choose.2) else y

/-- The twist along a collar on the points of the collar. -/
theorem collarTwist_apply {d : EuclideanHalfSpace 1 × F → Y} (hd : Injective d) (Φ : ℝ → F → F)
    (p : EuclideanHalfSpace 1 × F) :
    collarTwist d Φ (d p) = d (p.1, Φ (halfLineCoord p.1) p.2) := by
  have h : d p ∈ range d := mem_range_self p
  rw [collarTwist, dif_pos h, show h.choose = p from hd h.choose_spec]

/-- The twist fixes the points outside the collar. -/
theorem collarTwist_of_notMem {d : EuclideanHalfSpace 1 × F → Y} (Φ : ℝ → F → F) {y : Y}
    (hy : y ∉ range d) :
    collarTwist d Φ y = y := by
  rw [collarTwist, dif_neg hy]

/-- A twist which stops at some depth is continuous. -/
theorem continuous_collarTwist [TopologicalSpace Y] [T2Space Y] [TopologicalSpace F]
    [CompactSpace F] {d : EuclideanHalfSpace 1 × F → Y} (hd : IsOpenEmbedding d) {Φ : ℝ → F → F}
    (hΦ : Continuous fun q : ℝ × F => Φ q.1 q.2) {η : ℝ}
    (hid : ∀ t ≥ η, ∀ y, Φ t y = y) : Continuous (collarTwist d Φ) := by
  have hA : IsCompact (d '' ((halfLineMk '' Icc 0 (max η 0)) ×ˢ (univ : Set F))) :=
    ((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image hd.continuous
  have hO : IsOpen (d '' {p | halfLineCoord p.1 < max η 0}) :=
    hd.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hcover : (univ : Set Y) = d '' ((halfLineMk '' Icc 0 (max η 0)) ×ˢ univ) ∪
      (d '' {p | halfLineCoord p.1 < max η 0})ᶜ := by
    refine (eq_univ_of_forall fun y => ?_).symm
    by_cases h : y ∈ d '' {p | halfLineCoord p.1 < max η 0}
    · obtain ⟨p, hp, rfl⟩ := h
      exact Or.inl ⟨p, ⟨⟨halfLineCoord p.1, ⟨halfLineCoord_nonneg _, le_of_lt hp⟩,
        halfLineMk_coord _⟩, trivial⟩, rfl⟩
    · exact Or.inr h
  rw [← continuousOn_univ, hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA.isClosed hO.isClosed_compl
  · have h : Continuous fun p : EuclideanHalfSpace 1 × F => d (p.1, Φ (halfLineCoord p.1) p.2) :=
      hd.continuous.comp (continuous_fst.prodMk
        (hΦ.comp ((continuous_halfLineCoord.comp continuous_fst).prodMk continuous_snd)))
    rintro _ ⟨p, -, rfl⟩
    refine ContinuousAt.continuousWithinAt ((hd.continuousAt_iff).1 ?_)
    exact h.continuousAt.congr (Eventually.of_forall fun q =>
        (collarTwist_apply hd.injective Φ q).symm)
  · refine continuous_id.continuousOn.congr fun y hy => ?_
    by_cases h : y ∈ range d
    · obtain ⟨p, rfl⟩ := h
      rw [collarTwist_apply hd.injective, hid _ ((le_max_left η 0).trans
        (not_lt.1 fun hlt => hy ⟨p, hlt, rfl⟩)), id]
    · exact collarTwist_of_notMem _ h

/-- A twist by bijections is a bijection. -/
theorem bijective_collarTwist {d : EuclideanHalfSpace 1 × F → Y} (hd : Injective d) {Φ : ℝ → F → F}
    (hΦ : ∀ t, Bijective (Φ t)) : Bijective (collarTwist d Φ) := by
  refine bijective_iff_has_inverse.2
    ⟨collarTwist d fun t => (Equiv.ofBijective _ (hΦ t)).symm, fun y => ?_, fun y => ?_⟩
  · by_cases h : y ∈ range d
    · obtain ⟨p, rfl⟩ := h
      rw [collarTwist_apply hd, collarTwist_apply hd]
      exact congrArg (fun z => d (p.1, z)) ((Equiv.ofBijective _ (hΦ _)).symm_apply_apply p.2)
    · rw [collarTwist_of_notMem _ h, collarTwist_of_notMem _ h]
  · by_cases h : y ∈ range d
    · obtain ⟨p, rfl⟩ := h
      rw [collarTwist_apply hd, collarTwist_apply hd]
      exact congrArg (fun z => d (p.1, z)) ((Equiv.ofBijective _ (hΦ _)).apply_symm_apply p.2)
    · rw [collarTwist_of_notMem _ h, collarTwist_of_notMem _ h]

variable [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace F]
  [CompactSpace F] [TopologicalSpace F']

omit [T2Space Y] [TopologicalSpace Y] [TopologicalSpace F'] [T2Space X] in
/-- A closed set which meets an end only over an open set does so in a thin collar. -/
theorem exists_depth_le {c : EuclideanHalfSpace 1 × F → X} (hc : Continuous c) {K : Set X}
    (hK : IsClosed K)
    {U : Set F} (hU : IsOpen U) (hKU : ∀ x, c (halfLineMk 0, x) ∈ K → x ∈ U) :
    ∃ δ > (0 : ℝ), ∀ p : EuclideanHalfSpace 1 × F, halfLineCoord p.1 ≤ δ → c p ∈ K → p.2 ∈ U := by
  set A : Set (EuclideanHalfSpace 1 × F) := c ⁻¹' K ∩ (halfLineMk '' Icc 0 1) ×ˢ Uᶜ
  have hA : IsCompact A :=
    ((isCompact_Icc.image continuous_halfLineMk).prod hU.isClosed_compl.isCompact).inter_left
      (hK.preimage hc)
  rcases A.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun p hp hpK => by_contra fun hpU => ?_⟩
    exact h.le ⟨hpK, ⟨⟨halfLineCoord p.1, ⟨halfLineCoord_nonneg _, hp⟩, halfLineMk_coord _⟩, hpU⟩⟩
  · obtain ⟨p₀, hp₀, hmin⟩ := hA.exists_isMinOn h
      (continuous_halfLineCoord.comp continuous_fst).continuousOn
    have hpos : 0 < halfLineCoord p₀.1 := by
      refine lt_of_le_of_ne (halfLineCoord_nonneg _) fun h0 => hp₀.2.2 (hKU _ ?_)
      rw [h0, halfLineMk_coord]
      exact hp₀.1
    refine ⟨min 1 (halfLineCoord p₀.1 / 2), by positivity, fun p hp hpK => by_contra fun hpU => ?_⟩
    have hm : halfLineCoord p₀.1 ≤ halfLineCoord p.1 := hmin
      (show p ∈ A from ⟨hpK, ⟨⟨halfLineCoord p.1, ⟨halfLineCoord_nonneg _,
        hp.trans (min_le_left _ _)⟩, halfLineMk_coord _⟩, hpU⟩⟩)
    linarith [min_le_right 1 (halfLineCoord p₀.1 / 2)]

variable [CompactSpace F'] [T2Space F']

/-- **Absorbing an end.**  The homeomorphism `g` carries the end of `c` to that of `d` by the end
`H 1` of a path of homeomorphisms, and respects the collars over the open set `U`, where the path
is constant.  Then a homeomorphism is, near the end, the product with the start `H 0` of the
path, and is `g` near the closed set `K`, which meets the end only over `U`. -/
theorem exists_homeomorph_eq_collar [CompactSpace X] {c : EuclideanHalfSpace 1 × F → X}
    {d : EuclideanHalfSpace 1 × F' → Y}
    (hc : IsOpenEmbedding c) (hd : IsOpenEmbedding d) (g : X ≃ₜ Y) (H : C(I × F, F'))
    (hH : ∀ s, Bijective fun x => H (s, x))
    (hg0 : ∀ x, g (c (halfLineMk 0, x)) = d (halfLineMk 0, H (1, x)))
    {K : Set X} (hK : IsClosed K) {U : Set F} (hU : IsOpen U)
    (hKU : ∀ x, c (halfLineMk 0, x) ∈ K → x ∈ U) (hfix : ∀ s, ∀ x ∈ U, H (s, x) = H (1, x))
    {δ : ℝ} (hδ : 0 < δ)
    (hagree : ∀ p : EuclideanHalfSpace 1 × F, halfLineCoord p.1 < δ → p.2 ∈ U → g (c p) = d
        (p.1, H (1, p.2))) :
    ∃ g' : X ≃ₜ Y,
      (∃ ε > (0 : ℝ), ∀ p : EuclideanHalfSpace 1 × F, halfLineCoord p.1 < ε → g' (c p) = d
          (p.1, H (0, p.2))) ∧
        ∀ k ∈ K, g' =ᶠ[𝓝 k] g := by
  -- the end of the path as a homeomorphism
  let h : F ≃ₜ F' := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hH 1))
    (H.continuous.comp (continuous_const.prodMk continuous_id))
  have hh : ∀ x, h x = H (1, x) := fun _ => rfl
  obtain ⟨δA, hδA, hA⟩ := exists_depth_le hc.continuous hK hU hKU
  obtain ⟨δB, hδB, hB⟩ := exists_depth_le hd.continuous (g.isClosed_image.2 hK)
    (h.isOpen_image.2 hU) (fun y ⟨k, hk, he⟩ => by
      obtain ⟨x, rfl⟩ := h.surjective y
      rw [hh] at he
      rw [← hg0] at he
      exact mem_image_of_mem h (hKU x (g.injective he ▸ hk)))
  -- the width
  set w : ℝ := min (min δA δB) (δ / 2) with hw
  have hw0 : 0 < w := lt_min (lt_min hδA hδB) (half_pos hδ)
  have hwA : w ≤ δA := (min_le_left _ _).trans (min_le_left _ _)
  have hwB : w ≤ δB := (min_le_left _ _).trans (min_le_right _ _)
  have hwδ : w < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  let c₁ : EuclideanHalfSpace 1 × F → X := c ∘ (scaleHalfLine hw0).prodCongr (Homeomorph.refl F)
  let d₁ : EuclideanHalfSpace 1 × F → Y := d ∘ (scaleHalfLine hw0).prodCongr h
  have hc₁ : IsOpenEmbedding c₁ := hc.comp (Homeomorph.isOpenEmbedding _)
  have hd₁ : IsOpenEmbedding d₁ := hd.comp (Homeomorph.isOpenEmbedding _)
  have hc₁' : ∀ p : EuclideanHalfSpace 1 × F, c₁ p = c (halfLineMk (w * halfLineCoord p.1), p.2) :=
      fun _ => rfl
  have hd₁' : ∀ p : EuclideanHalfSpace 1 × F, d₁ p = d (halfLineMk (w * halfLineCoord p.1), H
      (1, p.2)) :=
    fun _ => rfl
  have h0 : ∀ x, g (c₁ (halfLineMk 0, x)) = d₁ (halfLineMk 0, x) := fun x => by
    rw [hc₁', hd₁', halfLineCoord_mk_of_nonneg le_rfl, mul_zero, hg0]
  let g₁ : X → Y := absorbMap c₁ d₁ g (1 / 2)
  have hg₁c : Continuous g₁ := (continuous_absorbMap hc₁ hd₁ g.continuous h0
    (r := fun _ : I => 1 / 2) continuous_const fun _ => by norm_num).comp
      ((continuous_const (y := (1 : I))).prodMk continuous_id)
  have h0' : ∀ x, g.symm (d₁ (halfLineMk 0, x)) = c₁ (halfLineMk 0, x) := fun x =>
    g.symm_apply_eq.2 (h0 x).symm
  have hg₁b : Bijective g₁ := bijective_iff_has_inverse.2
    ⟨absorbMap d₁ c₁ g.symm (1 / 2),
      absorbMap_leftInverse hc₁.injective hd₁.injective g.toEquiv h0 (by norm_num) (by norm_num),
      absorbMap_leftInverse hd₁.injective hc₁.injective g.toEquiv.symm h0' (by norm_num)
        (by norm_num)⟩
  -- the twist by the path
  let β : ℝ → I := fun t => projIcc 0 1 zero_le_one (4 * t / w - 1)
  let Φ : ℝ → F' → F' := fun t y => H (β t, h.symm y)
  have hβ : Continuous β := continuous_projIcc.comp (by fun_prop)
  have hΦc : Continuous fun q : ℝ × F' => Φ q.1 q.2 :=
    H.continuous.comp ((hβ.comp continuous_fst).prodMk (h.symm.continuous.comp continuous_snd))
  have hΦ1 : ∀ t ≥ w / 2, ∀ y, Φ t y = y := fun t ht y => by
    have : β t = 1 := projIcc_of_right_le _ (by
      rw [le_sub_iff_add_le, le_div_iff₀ hw0]; linarith)
    show H (β t, h.symm y) = y
    rw [this, ← hh, h.apply_symm_apply]
  have hΦ0 : ∀ t ≤ w / 4, ∀ x, Φ t (H (1, x)) = H (0, x) := fun t ht x => by
    have : β t = 0 := projIcc_of_le_left _ (by
      rw [sub_nonpos, div_le_iff₀ hw0]; linarith)
    show H (β t, h.symm (H (1, x))) = _
    rw [this, ← hh, h.symm_apply_apply]
  have hΦb : ∀ t, Bijective (Φ t) := fun t => (hH (β t)).comp h.symm.bijective
  refine ⟨Continuous.homeoOfEquivCompactToT2
    (f := (Equiv.ofBijective g₁ hg₁b).trans (Equiv.ofBijective _
      (bijective_collarTwist hd.injective hΦb)))
    ((continuous_collarTwist hd hΦc hΦ1).comp hg₁c), ⟨w / 4, by positivity, fun p hp => ?_⟩,
    fun k hk => ?_⟩
  · show collarTwist d Φ (g₁ (c p)) = _
    have hp' : c p = c₁ (halfLineMk (halfLineCoord p.1 / w), p.2) := by
      rw [hc₁', halfLineCoord_mk_of_nonneg (div_nonneg (halfLineCoord_nonneg _) hw0.le),
        mul_div_cancel₀ _ hw0.ne', halfLineMk_coord]
    rw [show g₁ (c p) = d (p.1, H (1, p.2)) from by
      rw [hp']
      show absorbMap c₁ d₁ g (1 / 2) _ = _
      rw [absorbMap_apply_of_le hc₁.injective hd₁.injective h0 (by norm_num) _ (by
        rw [halfLineCoord_mk_of_nonneg (div_nonneg (halfLineCoord_nonneg _) hw0.le),
          div_le_iff₀ hw0]
        linarith), hd₁', halfLineCoord_mk_of_nonneg (div_nonneg (halfLineCoord_nonneg _) hw0.le),
        mul_div_cancel₀ _ hw0.ne', halfLineMk_coord],
      collarTwist_apply hd.injective, hΦ0 _ hp.le]
  · show ∀ᶠ z in 𝓝 k, collarTwist d Φ (g₁ z) = g z
    by_cases hcase : k ∈ c '' {p | halfLineCoord p.1 < δ ∧ p.2 ∈ U}
    · -- in the collar over `U`
      have hopen : IsOpen (c '' {p : EuclideanHalfSpace 1 × F | halfLineCoord p.1 < δ ∧ p.2 ∈ U}) :=
        hc.isOpenMap _ ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
          continuous_const).inter (hU.preimage continuous_snd))
      filter_upwards [hopen.mem_nhds hcase] with z hz
      obtain ⟨p, ⟨hpδ, hpU⟩, rfl⟩ := hz
      have hp0 := halfLineCoord_nonneg p.1
      set u := halfLineCoord p.1 / w with hu
      have hu0 : 0 ≤ u := div_nonneg hp0 hw0.le
      have hwu : w * u = halfLineCoord p.1 := mul_div_cancel₀ _ hw0.ne'
      have hp' : c p = c₁ (halfLineMk u, p.2) := by
        rw [hc₁', halfLineCoord_mk_of_nonneg hu0, hwu, halfLineMk_coord]
      have e : g₁ (c p) = d (p.1, H (1, p.2)) := by
        rw [hp']
        show absorbMap c₁ d₁ g (1 / 2) _ = _
        rcases le_or_gt u (1 / 2) with hle | hgt
        · rw [absorbMap_apply_of_le hc₁.injective hd₁.injective h0 (by norm_num) _
            (by rwa [halfLineCoord_mk_of_nonneg hu0]), hd₁', halfLineCoord_mk_of_nonneg hu0, hwu,
            halfLineMk_coord]
        · rw [absorbMap_apply_of_notMem d₁ g fun ⟨q, hq, hqp⟩ => by
            rw [hc₁.injective hqp] at hq
            simp only [mem_ofPred_eq, halfLineCoord_mk_of_nonneg hu0] at hq
            linarith]
          rw [collarMap_apply hc₁.injective, halfLineCoord_mk_of_nonneg hu0, hc₁',
            halfLineCoord_mk_of_nonneg (pullCoord_nonneg hu0)]
          have hv : w * pullCoord (1 / 2) u < δ := by
            unfold pullCoord
            split_ifs with h1
            · have hle : max ((u - 1 / 2) / (1 - 1 / 2)) 0 ≤ 1 :=
                max_le ((div_le_one (by norm_num)).2 (by linarith)) zero_le_one
              linarith [mul_le_of_le_one_right hw0.le hle]
            · rwa [hwu]
          rw [hagree (halfLineMk (w * pullCoord (1 / 2) u), p.2)
              (by rwa [halfLineCoord_mk_of_nonneg
                (mul_nonneg hw0.le (pullCoord_nonneg hu0))]) hpU]
          have e' : d (halfLineMk (w * pullCoord (1 / 2) u), H (1, p.2)) =
              d₁ (halfLineMk (pullCoord (1 / 2) u), p.2) := by
            rw [hd₁', halfLineCoord_mk_of_nonneg (pullCoord_nonneg hu0)]
          rw [e', collarMap_apply hd₁.injective,
            halfLineCoord_mk_of_nonneg (pullCoord_nonneg hu0),
            pushCoord_pullCoord (by norm_num) hgt.le, hd₁', halfLineCoord_mk_of_nonneg hu0, hwu,
            halfLineMk_coord]
      rw [e, collarTwist_apply hd.injective, hagree p hpδ hpU]
      congr 2
      show H (β _, h.symm (H (1, p.2))) = _
      rw [← hh, h.symm_apply_apply, hfix _ _ hpU, hh]
    · -- away from the thin collars
      have hkc : k ∉ c '' ((halfLineMk '' Icc 0 w) ×ˢ (univ : Set F)) := by
        rintro ⟨⟨q, x⟩, ⟨⟨t, ht, rfl⟩, -⟩, rfl⟩
        have ht' : halfLineCoord (halfLineMk t) = t := halfLineCoord_mk_of_nonneg ht.1
        refine hcase ⟨_, ⟨?_, hA (halfLineMk t, x) ?_ hk⟩, rfl⟩
        · show halfLineCoord (halfLineMk t) < δ
          rw [ht']; linarith [ht.2]
        · show halfLineCoord (halfLineMk t) ≤ δA
          rw [ht']; linarith [ht.2]
      have hkd : g k ∉ d '' ((halfLineMk '' Icc 0 w) ×ˢ (univ : Set F')) := by
        rintro ⟨⟨q, y⟩, ⟨⟨t, ht, rfl⟩, -⟩, hq⟩
        have ht' : halfLineCoord (halfLineMk t) = t := halfLineCoord_mk_of_nonneg ht.1
        obtain ⟨x, hxU, hx⟩ := hB (halfLineMk t, y)
          (show halfLineCoord (halfLineMk t) ≤ δB by rw [ht']; linarith [ht.2])
          ⟨k, hk, hq.symm⟩
        simp only at hx
        have hlt : halfLineCoord (halfLineMk t) < δ := by rw [ht']; linarith [ht.2]
        refine hcase ⟨(halfLineMk t, x), ⟨hlt, hxU⟩, g.injective ?_⟩
        rw [hagree _ hlt hxU, ← hh, hx, hq]
      have hcl : IsClosed (c '' ((halfLineMk '' Icc 0 w) ×ˢ (univ : Set F))) :=
        (((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
          hc.continuous).isClosed
      have hdl : IsClosed (d '' ((halfLineMk '' Icc 0 w) ×ˢ (univ : Set F'))) :=
        (((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
          hd.continuous).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds hkc,
        (g.continuous.tendsto k).eventually (hdl.isOpen_compl.mem_nhds hkd)] with z hzc hzd
      have hpull : collarMap c₁ (pullCoord (1 / 2)) z = z := by
        by_cases hz : z ∈ range c₁
        · obtain ⟨p, rfl⟩ := hz
          have h1 : 1 < halfLineCoord p.1 := by
            by_contra! hle
            refine hzc ⟨_, ⟨⟨w * halfLineCoord p.1, ⟨mul_nonneg hw0.le (halfLineCoord_nonneg _),
              mul_le_of_le_one_right hw0.le hle⟩, rfl⟩, mem_univ _⟩, (hc₁' p).symm⟩
          rw [collarMap_apply hc₁.injective, pullCoord, if_neg h1.not_ge, halfLineMk_coord]
        · exact collarMap_of_notMem _ hz
      have hpush : collarMap d₁ (pushCoord (1 / 2)) (g z) = g z := by
        by_cases hz : g z ∈ range d₁
        · obtain ⟨p, hp⟩ := hz
          have h1 : 1 < halfLineCoord p.1 := by
            by_contra! hle
            refine hzd ⟨(halfLineMk (w * halfLineCoord p.1), H (1, p.2)),
              ⟨⟨_, ⟨mul_nonneg hw0.le (halfLineCoord_nonneg _),
              mul_le_of_le_one_right hw0.le hle⟩, rfl⟩, mem_univ _⟩, ((hd₁' p).symm.trans hp)⟩
          rw [← hp, collarMap_apply hd₁.injective, pushCoord, max_eq_right (by linarith),
            mul_zero, add_zero, halfLineMk_coord]
        · exact collarMap_of_notMem _ hz
      have e : g₁ z = g z := by
        show absorbMap c₁ d₁ g (1 / 2) z = _
        rw [absorbMap_apply_of_notMem d₁ g fun ⟨q, hq, hqz⟩ => hzc (by
          have hq' : halfLineCoord q.1 < 1 / 2 := hq
          exact ⟨_, ⟨⟨w * halfLineCoord q.1, ⟨mul_nonneg hw0.le (halfLineCoord_nonneg _),
            mul_le_of_le_one_right hw0.le (by linarith)⟩, rfl⟩, mem_univ _⟩,
            ((hc₁' q).symm.trans hqz)⟩), hpull, hpush]
      rw [e]
      by_cases hz : g z ∈ range d
      · obtain ⟨p, hp⟩ := hz
        have h1 : w < halfLineCoord p.1 := by
          by_contra! hle
          exact hzd ⟨p, ⟨⟨halfLineCoord p.1, ⟨halfLineCoord_nonneg _, hle⟩, halfLineMk_coord _⟩,
            mem_univ _⟩, hp⟩
        rw [← hp, collarTwist_apply hd.injective, hΦ1 _ (by linarith)]
      · exact collarTwist_of_notMem _ hz

end BordismPresentation.ModularFunctor

end
