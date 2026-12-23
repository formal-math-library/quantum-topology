import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepRescale
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StackedClass
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightArcs

/-!
# Two cubes of a column squeezed into one

A closed graph that draws a diagram in the cube, a second one in the cube three units higher and
straight rows below, between and above them shows, with the heights of the column squeezed to
those of one cube, a drawing of the composite.

## Main results

* `Canon.Skein.isDrawing_squeeze_stacked`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonTangle (HasEnds)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The map that squeezes the heights of the two cubes and of the rows between them into one
cube. -/
def stackSqueeze : E3 → E3 := axisAffine ![1, 1 / 3, 1] !₂[0, -(1 / 2), 0]

/-- The vertical translation by `h`. -/
def heightShift (h : ℝ) : E3 → E3 := axisAffine (fun _ => 1) !₂[0, h, 0]

@[simp] lemma stackSqueeze_apply_zero (z : E3) : stackSqueeze z 0 = z 0 := by
  simp [stackSqueeze]

@[simp] lemma stackSqueeze_apply_one (z : E3) : stackSqueeze z 1 = z 1 / 3 - 1 / 2 := by
  simp [stackSqueeze]; ring

@[simp] lemma stackSqueeze_apply_two (z : E3) : stackSqueeze z 2 = z 2 := by
  simp [stackSqueeze]

lemma contDiff_axisAffine (c : Fin 3 → ℝ) (d : E3) : ContDiff ℝ ∞ (axisAffine c d) :=
  (axisScale c).contDiff.add contDiff_const

lemma contDiff_stackSqueeze : ContDiff ℝ ∞ stackSqueeze := contDiff_axisAffine _ _

lemma heightShift_preimage_columnBox (h a b : ℝ) :
    heightShift h ⁻¹' columnBox a b = columnBox (a - h) (b - h) := by
  ext z
  simp [heightShift, columnBox]
  intros
  exact le_sub_iff_add_le.symm

lemma stackSqueeze_preimage_columnBox (a b : ℝ) :
    stackSqueeze ⁻¹' columnBox a b = columnBox (3 * a + 3 / 2) (3 * b + 3 / 2) := by
  ext z
  simp [columnBox]
  intros
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The cube is a column. -/
lemma closedBox_eq_columnBox : (closedBox : Set E3) = columnBox (-1) 1 := by
  ext z
  refine ⟨fun h => ⟨h 0, h 2, abs_le.1 (h 1)⟩, fun h k => ?_⟩
  fin_cases k
  exacts [h.1, abs_le.2 h.2.2, h.2.1]

/-- A picture moved up and down again is the picture. -/
lemma map_heightShift_heightShift (P : SpacePicture κ Coupon) (h : ℝ) :
    ((P.map (heightShift h) : SpacePicture κ Coupon).map (heightShift (-h)) :
      SpacePicture κ Coupon) = P := by
  have hd : ∀ h : ℝ, MDifferentiable (𝓡 3) (𝓡 3) (heightShift h) := fun h =>
    (contDiff_axisAffine _ _).contMDiff.mdifferentiable (by simp)
  rw [RibbonPicture.map_map P (hd h) (hd (-h)),
    show heightShift (-h) ∘ heightShift h = id from funext fun z => by
      ext k; fin_cases k <;> simp [heightShift]]
  refine Prod.ext ?_ ?_ <;> simp [RibbonPicture.map, RibbonPicture.ribbons,
    RibbonPicture.coupons, tangentMap_id, RibbonPoint.framed, RibbonPoint.direction,
    RibbonPoint.colour]

/-- A straight row stays one under an increasing affine change of the heights. -/
lemma IsStraightRow.map_vertical {P : SpacePicture κ Coupon} {s : List (TangleEnd κ)}
    {x : Fin s.length → ℝ} {a b : ℝ} (hP : IsStraightRow P s x a b) {k : ℝ} (hk : 0 < k) (h : ℝ) :
    IsStraightRow (P.map (axisAffine ![1, k, 1] !₂[0, h, 0])) s x (k * a + h) (k * b + h) := by
  set f := axisAffine ![1, k, 1] !₂[0, h, 0]
  have hpre : f ⁻¹' columnBox (k * a + h) (k * b + h) = columnBox a b := by
    ext z
    simp [f, columnBox, hk]
  refine ⟨hP.strictMono, hP.abs_lt, ?_, fun j y hy => ?_, ?_⟩
  · rw [RibbonPicture.restrict_map, hpre]
    show _ '' _ = ∅
    rw [hP.coupons, image_empty]
  · obtain ⟨d, hd, e⟩ := hP.covered j ((y - h) / k)
      ⟨by rw [le_div_iff₀ hk]; linarith [hy.1], by rw [div_le_iff₀ hk]; linarith [hy.2]⟩
    refine ⟨_, mem_image_of_mem _ hd, ?_⟩
    show f d.framed.proj = _
    rw [show d.framed.proj = _ from e]
    ext i
    fin_cases i <;> simp [f]
    field_simp
    ring
  · rintro _ ⟨d, hd, rfl⟩ hm
    change f d.framed.proj ∈ columnBox _ _ at hm
    rw [← mem_preimage, hpre] at hm
    obtain ⟨j, h0, h2, ⟨hl0, hl⟩, ⟨hc, hs⟩, hd0, hd2⟩ := hP.straight d hd hm
    have hco : ∀ (i : Fin 3) (v : TangentBundle (𝓡 3) E3),
        coord i (tangentMap (𝓡 3) (𝓡 3) f v) = ![1, k, 1] i * coord i v := fun i v =>
      (congrArg (coord i) (tangentMap_axisAffine _ _ v.proj v.2)).trans (axisScale_apply _ v.2 i)
    refine ⟨j, ?_, ?_, ⟨?_, ?_⟩, ⟨hc, ?_⟩, ?_, ?_⟩
    · show f d.framed.proj 0 = _
      simp [f, h0]
    · show f d.framed.proj 2 = _
      simp [f, h2]
    · exact (hco _ _).trans (by simpa using hl0)
    · simp only [RibbonPoint.framed, RibbonPoint.direction] at hl ⊢
      simp only [hco]
      simp
      nlinarith
    · revert hs
      simp only [RibbonPoint.direction, hco]
      cases (s.get j).2 <;> simp <;> intro hs <;> nlinarith
    · exact (hco _ _).trans (by simpa using hd0)
    · exact (hco _ _).trans (by simpa using hd2)

/-- A straight row stays one under a vertical translation. -/
lemma IsStraightRow.map_heightShift {P : SpacePicture κ Coupon} {s : List (TangleEnd κ)}
    {x : Fin s.length → ℝ} {a b : ℝ} (hP : IsStraightRow P s x a b) (h : ℝ) :
    IsStraightRow (P.map (heightShift h)) s x (a + h) (b + h) := by
  have e : (fun _ => 1 : Fin 3 → ℝ) = ![1, 1, 1] := funext fun i => by fin_cases i <;> rfl
  have := hP.map_vertical one_pos h
  rw [one_mul, one_mul] at this
  rwa [heightShift, e]

/-- Pictures of arcs that are parts of the picture of one graph join to one. -/
lemma RibbonPicture.IsOfArcs.union_of_subset {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) E3}
    {A B : SpacePicture κ Coupon} (hA : A.IsOfArcs) (hB : B.IsOfArcs)
    (hAT : A.ribbons ⊆ (RibbonPicture.ofGraph T).ribbons)
    (hBT : B.ribbons ⊆ (RibbonPicture.ofGraph T).ribbons) : (A.union B).IsOfArcs := by
  obtain ⟨n, β, c, -, hβ, hr⟩ := RibbonPicture.isOfArcs_ofGraph T
  refine hA.union_of_framed_eq hB fun d hd d' hd' e => ?_
  obtain ⟨i, v, hv, q, -, rfl⟩ := mem_iUnion.1 (hr.subset (hAT hd))
  obtain ⟨i', v', hv', q', -, rfl⟩ := mem_iUnion.1 (hr.subset (hBT hd'))
  exact hβ i i' v hv v' hv' e

/-- Whether a picture is one of arcs depends only on its ribbons. -/
lemma RibbonPicture.IsOfArcs.of_ribbons_eq {A B : SpacePicture κ Coupon} (hA : A.IsOfArcs)
    (h : A.ribbons = B.ribbons) : B.IsOfArcs := by
  obtain ⟨n, b, c, h1, h2, h3⟩ := hA
  exact ⟨n, b, c, h1, h2, h.symm.trans h3⟩

/-- **Two stacked cubes.** A closed graph that draws `d₁` in the cube and `d₂` in the cube three
units higher, with straight rows below, between and above them, draws the composite after the
squeeze of heights. -/
theorem isDrawing_squeeze_stacked {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) E3}
    {s t u : List (TangleEnd κ)} {d₁ : SlicedTangle κ Coupon s t} {d₂ : SlicedTangle κ Coupon t u}
    {x : Fin s.length → ℝ} {y : Fin t.length → ℝ} {z : Fin u.length → ℝ}
    (hlow : IsStraightRow (RibbonPicture.ofGraph T.1) s x (-2) (-1))
    (hmid : IsStraightRow (RibbonPicture.ofGraph T.1) t y 1 2)
    (htop : IsStraightRow (RibbonPicture.ofGraph T.1) u z 4 5)
    (h₁ : IsDrawing ((RibbonPicture.ofGraph T.1).restrict closedBox) d₁)
    (h₂ : IsDrawing (((RibbonPicture.ofGraph T.1).restrict (columnBox 2 4)).map (heightShift (-3)))
      d₂) :
    IsDrawing ((((RibbonPicture.ofGraph T.1).map stackSqueeze :
      SpacePicture κ Coupon)).restrict closedBox) (d₁.comp d₂) := by
  set P := RibbonPicture.ofGraph T.1
  set U := columnBox (-(3 / 2)) (9 / 2)
  have hinj : ∀ h : ℝ, Function.Injective (heightShift h) := fun h v w e => PiLp.ext fun i => by
    simpa [heightShift] using congrArg (fun p : E3 => p i) e
  -- a point of the column lies in a cube or in a row
  have hcases : ∀ v ∈ U, v ∈ closedBox ∨ v ∈ columnBox 2 4 ∨ v ∈ columnBox (-2) (-1) ∨
      v ∈ columnBox 1 2 ∨ v ∈ columnBox 4 5 := fun v ⟨v0, v2, v1⟩ => by
    rw [closedBox_eq_columnBox]
    rcases le_total (v 1) (-1) with h | h
    · exact .inr (.inr (.inl ⟨v0, v2, by linarith [v1.1], h⟩))
    rcases le_total (v 1) 1 with h' | h'
    · exact .inl ⟨v0, v2, h, h'⟩
    rcases le_total (v 1) 2 with h'' | h''
    · exact .inr (.inr (.inr (.inl ⟨v0, v2, h', h''⟩)))
    rcases le_total (v 1) 4 with h''' | h'''
    · exact .inr (.inl ⟨v0, v2, h'', h'''⟩)
    · exact .inr (.inr (.inr (.inr ⟨v0, v2, h''', by linarith [v1.2]⟩)))
  have hbox₂ : ∀ v ∈ (P.restrict (columnBox 2 4)).points,
      |v 0| < 1 ∧ |v 1 - 3| ≤ 1 ∧ |v 2| < 1 := fun v hv => by
    have hm := h₂.1 (heightShift (-3) v) (by
      rw [RibbonPicture.points_map]; exact mem_image_of_mem _ hv)
    simpa [heightShift, sub_eq_add_neg] using hm
  -- coupons that meet the column lie in one of the cubes
  have hcoup : ∀ q ∈ P.coupons, (∃ p, q.1 p ∈ U) → ∀ p,
      |q.1 p 0| < 1 ∧ (|q.1 p 1| ≤ 1 ∨ |q.1 p 1 - 3| ≤ 1) ∧ |q.1 p 2| < 1 := by
    rintro q hq ⟨p₀, hp₀⟩ p
    rcases hcases _ hp₀ with h | h | h | h | h
    · obtain ⟨a, b, c⟩ := h₁.1 _ (.inr (mem_iUnion₂.2 ⟨q, ⟨hq, p₀, h⟩, p, rfl⟩))
      exact ⟨a, .inl b, c⟩
    · obtain ⟨a, b, c⟩ := hbox₂ _ (.inr (mem_iUnion₂.2 ⟨q, ⟨hq, p₀, h⟩, p, rfl⟩))
      exact ⟨a, .inr b, c⟩
    exacts [(hlow.coupons.subset ⟨hq, p₀, h⟩).elim, (hmid.coupons.subset ⟨hq, p₀, h⟩).elim,
      (htop.coupons.subset ⟨hq, p₀, h⟩).elim]
  have hcoupU : ∀ q ∈ (P.restrict U).coupons, ∀ p, q.1 p ∈ U := fun q hq p => by
    obtain ⟨a, b, c⟩ := hcoup q hq.1 hq.2 p
    refine ⟨a.le, c.le, ?_⟩
    rcases b with b | b <;> constructor <;> linarith [(abs_le.1 b).1, (abs_le.1 b).2]
  have hbox : ∀ v ∈ (P.restrict U).points, |v 0| < 1 ∧ |v 2| < 1 := by
    rintro v (⟨d, ⟨hd, hU⟩, rfl⟩ | hv)
    · rcases hcases _ hU with h | h | h | h | h
      · exact ⟨(h₁.1 _ (.inl ⟨d, ⟨hd, h⟩, rfl⟩)).1, (h₁.1 _ (.inl ⟨d, ⟨hd, h⟩, rfl⟩)).2.2⟩
      · exact ⟨(hbox₂ _ (.inl ⟨d, ⟨hd, h⟩, rfl⟩)).1, (hbox₂ _ (.inl ⟨d, ⟨hd, h⟩, rfl⟩)).2.2⟩
      · obtain ⟨j, h0, h2, -⟩ := hlow.straight d hd h
        exact ⟨by rw [h0]; exact hlow.abs_lt j, by rw [h2]; norm_num⟩
      · obtain ⟨j, h0, h2, -⟩ := hmid.straight d hd h
        exact ⟨by rw [h0]; exact hmid.abs_lt j, by rw [h2]; norm_num⟩
      · obtain ⟨j, h0, h2, -⟩ := htop.straight d hd h
        exact ⟨by rw [h0]; exact htop.abs_lt j, by rw [h2]; norm_num⟩
    · obtain ⟨q, hq, p, rfl⟩ := mem_iUnion₂.1 hv
      exact ⟨(hcoup q hq.1 hq.2 p).1, (hcoup q hq.1 hq.2 p).2.2⟩
  -- the word
  have hcut : ∀ {a b : ℝ}, -(3 / 2) ≤ a → b ≤ 9 / 2 →
      (P.restrict U).restrict {v | v 1 ∈ Icc a b} = P.restrict (columnBox a b) := by
    intro a b ha hb
    refine Prod.ext (Set.ext fun e => ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩,
      fun h => ⟨⟨h.1, columnBox_subset ha hb h.2⟩, h.2.2.2⟩⟩) (Set.ext fun c => ⟨?_, ?_⟩)
    · rintro ⟨hc, p, hp⟩
      exact ⟨hc.1, p, (hcoupU c hc p).1, (hcoupU c hc p).2.1, hp⟩
    · rintro ⟨hc, p, hp⟩
      exact ⟨⟨hc, p, columnBox_subset ha hb hp⟩, p, hp.2.2⟩
  have hword₁ : IsWordPicture (P.restrict U) d₁.slices s (-(3 / 2)) (3 / 2) := by
    rw [← isWordPicture_restrict_iff le_rfl le_rfl, hcut le_rfl (by norm_num)]
    have := isWordPicture_prolonged (P := P) (η := 1 / 2) (δ := 1) (by norm_num) (by norm_num)
      h₁ (by norm_num; exact hlow) (by norm_num; exact hmid)
    convert this using 3 <;> norm_num
  have hword₂ : IsWordPicture (P.restrict U) d₂.slices t (3 / 2) (9 / 2) := by
    rw [← isWordPicture_restrict_iff le_rfl le_rfl, hcut (by norm_num) le_rfl]
    have hd : IsDrawing ((P.map (heightShift (-3)) : SpacePicture κ Coupon).restrict
        {v | ∀ k, |v k| ≤ 1}) d₂ := by
      show IsDrawing (RibbonPicture.restrict _ closedBox) d₂
      rw [RibbonPicture.restrict_map, closedBox_eq_columnBox, heightShift_preimage_columnBox]
      convert h₂ using 4 <;> norm_num
    have hs : IsStraightRow (P.map (heightShift (-3))) t y (-(1 + 1)) (-1) := by
      convert hmid.map_heightShift (-3) using 1 <;> norm_num
    have hu : IsStraightRow (P.map (heightShift (-3))) u z 1 (1 + 1) := by
      convert htop.map_heightShift (-3) using 1 <;> norm_num
    have h' := isWordPicture_prolonged (η := 1 / 2) (δ := 1) (by norm_num) (by norm_num) hd hs hu
    rw [RibbonPicture.restrict_map, heightShift_preimage_columnBox] at h'
    have h'' := h'.map_axisAffine (c := fun _ => 1) (fun _ => one_pos) !₂[0, 3, 0]
    change IsWordPicture (RibbonPicture.map (heightShift 3) _) _ _ _ _ at h''
    rw [show heightShift 3 = heightShift (- -3) by rw [neg_neg],
      map_heightShift_heightShift] at h''
    convert h'' using 1 <;> norm_num
  have hends : HasEnds (P.restrict U) {v ∈ (P.restrict U).ribbonSet | v 1 = 3 / 2} t :=
    hmid.hasEnds ⟨by norm_num, by norm_num⟩ fun v hv =>
      ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by rw [hv]; norm_num⟩⟩
  have hword : IsWordPicture (P.restrict U) (d₁.comp d₂).slices s (-(3 / 2)) (9 / 2) :=
    hword₁.append d₁.isPath hword₂ d₂.isPath (by norm_num) (by norm_num) hends
  -- the arcs
  have harcs : (P.restrict U).IsOfArcs := by
    have hA₂ : (P.restrict (columnBox 2 4)).IsOfArcs := by
      have := h₂.2.2.map (f := heightShift (- -3)) (contDiff_axisAffine _ _).contMDiff (hinj _)
      rwa [map_heightShift_heightShift] at this
    -- cut off what lies beyond the column
    have hpart : ∀ {a b : ℝ}, a < b →
        ∀ {l : List (TangleEnd κ)} {w : Fin l.length → ℝ} {a' b' : ℝ}, a' ≤ a → b ≤ b' →
        IsStraightRow P l w a' b' → (P.restrict (columnBox a b)).IsOfArcs :=
      fun {a b} hab {l w a' b'} ha hb hr =>
        (hr.mono ha hb).isOfArcs hab
    have h5 := (((h₁.2.2.union_of_subset hA₂ (fun d hd => hd.1) fun d hd => hd.1).union_of_subset
      (hpart (a := -(3 / 2)) (b := -1) (by norm_num) (by norm_num) le_rfl hlow)
      (union_subset (fun d hd => hd.1) fun d hd => hd.1) fun d hd => hd.1).union_of_subset
      (hpart (a := 1) (b := 2) (by norm_num) le_rfl le_rfl hmid)
      (union_subset (union_subset (fun d hd => hd.1) fun d hd => hd.1) fun d hd => hd.1)
        fun d hd => hd.1).union_of_subset
      (hpart (a := 4) (b := 9 / 2) (by norm_num) le_rfl (by norm_num) htop)
      (union_subset (union_subset (union_subset (fun d hd => hd.1) fun d hd => hd.1)
        fun d hd => hd.1) fun d hd => hd.1) fun d hd => hd.1
    refine h5.of_ribbons_eq (Set.ext fun d => ⟨?_, fun hd => ?_⟩)
    · rintro ((((h | h) | h) | h) | h) <;> refine ⟨h.1, ?_⟩
      · rw [closedBox_eq_columnBox] at h
        exact columnBox_subset (by norm_num) (by norm_num) h.2
      all_goals exact columnBox_subset (by norm_num) (by norm_num) h.2
    · have hU := hd.2
      rcases le_total (d.framed.proj 1) (-1) with h | h
      · exact .inl (.inl (.inr ⟨hd.1, hU.1, hU.2.1, hU.2.2.1, h⟩))
      rcases le_total (d.framed.proj 1) 1 with h' | h'
      · exact .inl (.inl (.inl (.inl ⟨hd.1,
          closedBox_eq_columnBox ▸ ⟨hU.1, hU.2.1, h, h'⟩⟩)))
      rcases le_total (d.framed.proj 1) 2 with h'' | h''
      · exact .inl (.inr ⟨hd.1, hU.1, hU.2.1, h', h''⟩)
      rcases le_total (d.framed.proj 1) 4 with h''' | h'''
      · exact .inl (.inl (.inl (.inr ⟨hd.1, hU.1, hU.2.1, h'', h'''⟩)))
      · exact .inr ⟨hd.1, hU.1, hU.2.1, h''', hU.2.2.2⟩
  -- squeeze
  have hc : ∀ i, 0 < (![1, 1 / 3, 1] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have hdraw := isDrawing_map_axisAffine hc !₂[0, -(1 / 2), 0] (D := d₁.comp d₂)
    (a := -(3 / 2)) (b := 9 / 2) (by norm_num) (by norm_num)
    (fun v hv _ => by simpa using hbox v hv)
    (fun q hq p p' _ => (hcoupU q hq p').2.2) hword
    (by rw [hcut le_rfl le_rfl]; exact harcs)
  convert hdraw using 1
  change (P.map stackSqueeze : SpacePicture κ Coupon).restrict closedBox =
    ((P.restrict U).map stackSqueeze : SpacePicture κ Coupon).restrict {v | v 1 ∈ Icc (-1 : ℝ) 1}
  rw [RibbonPicture.restrict_map, RibbonPicture.restrict_map, closedBox_eq_columnBox,
    stackSqueeze_preimage_columnBox]
  have hpre : stackSqueeze ⁻¹' {v | v 1 ∈ Icc (-1 : ℝ) 1} =
      {v : E3 | v 1 ∈ Icc (-(3 / 2) : ℝ) (9 / 2)} := by
    ext v
    simp
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre, hcut le_rfl le_rfl]
  norm_num

end Canon.Skein

end
