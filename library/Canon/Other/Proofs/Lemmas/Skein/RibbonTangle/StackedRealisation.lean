import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.FramedRealisation

/-!
# Realisations of composites with a straight middle row

A composite of two sliced diagrams is shown in the cube by a tangle that runs straight and with
given framings below and above it, and straight, framed horizontally, in a slab round the middle
height, at given places of the ends between the two diagrams.

## Main results

* `Canon.Skein.exists_framed_realisation_comp`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonTangle (Tangle)
open RibbonLevel (lineRibbons lineFraming)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- **A composite is shown with a straight middle row**, framed horizontally, and with given
framings along the rows below and above it, with the cores and coupons of a span between the
outermost faces. -/
theorem exists_framed_realisation_comp {s l t : List (TangleEnd κ)}
    (d₁ : SlicedTangle κ Coupon s l) (d₂ : SlicedTangle κ Coupon l t)
    {δ : ℝ} (hδ : 0 < δ) {x : Fin s.length → ℝ} {y : Fin l.length → ℝ} {x' : Fin t.length → ℝ}
    (hx : StrictMono x) (hxm : ∀ i, |x i| < 1) (hy : StrictMono y) (hym : ∀ i, |y i| < 1)
    (hx' : StrictMono x') (hxm' : ∀ i, |x' i| < 1)
    (W : Fin s.length → ℝ → Space) (hW : ∀ j, ContDiff ℝ ∞ (W j)) (hW2 : ∀ j w, W j w 2 = 0)
    (hW0 : ∀ j, ∀ w ∈ Icc (-(1 + δ)) (-1), rowSign (s.get j) * W j w 0 < 0)
    (W' : Fin t.length → ℝ → Space) (hW' : ∀ j, ContDiff ℝ ∞ (W' j))
    (hW2' : ∀ j w, W' j w 2 = 0)
    (hW0' : ∀ j, ∀ w ∈ Icc 1 (1 + δ), rowSign (t.get j) * W' j w 0 < 0) :
    ∃ (G : Tangle κ Coupon) (μ : ℝ), 0 < μ ∧ μ < 1 ∧
      ShowsInCube id G (d₁.comp d₂) δ x x' (RibbonPicture.ofGraph G) ∧
      (∀ z ∈ (RibbonPicture.ofGraph G).points, |z 0| < 1 ∧ |z 1| ≤ 1 + δ ∧ |z 2| < 1) ∧
      (∀ i b k, G.endpoint (i, b) = Sum.inr k → |(G.edge i ((b : ℕ) : ℝ)).proj 1| = 1 + δ) ∧
      (∀ j, ∀ w ∈ Icc (-(1 + δ)) (-1), ∀ p ∈ (RibbonPicture.ofGraph G).ribbons,
        p.framed.proj = !₂[x j, w, 0] → p.framed.2 = W j w) ∧
      (∀ j, ∀ w ∈ Icc 1 (1 + δ), ∀ p ∈ (RibbonPicture.ofGraph G).ribbons,
        p.framed.proj = !₂[x' j, w, 0] → p.framed.2 = W' j w) ∧
      (RibbonPicture.ofGraph G).restrict {z | z 1 ∈ Icc (-μ) μ} =
        (lineRibbons l y (Icc (-μ) μ), ∅) ∧
      ∃ A : RibbonArrangement κ Coupon (𝓡 3) Space,
        RibbonLevel.IsSpan A s t x x' (-(1 + δ)) (1 + δ) ∧
        (RibbonPicture.ofGraph G).cores = A.picture.cores ∧
        (RibbonPicture.ofGraph G).coupons = A.picture.coupons := by
  obtain ⟨ε, hε, hε1, hsW, hsW'⟩ :=
    exists_margin hδ (fun j => (hW j).continuous) hW0 (fun j => (hW' j).continuous) hW0'
  set μ := (1 - ε) / 2 with hμdef
  have h₁ : -1 + ε < -μ := by linarith
  have h₂ : -μ < μ := by linarith
  have h₃ : μ < 1 - ε := by linarith
  obtain ⟨A, hA, hAw⟩ := RibbonLevel.exists_span_word d₁.slices d₁.isPath h₁ hx hy
    (fun i => abs_lt.1 (hxm i)) fun i => abs_lt.1 (hym i)
  obtain ⟨C, hC, hCw⟩ := RibbonLevel.exists_span_word d₂.slices d₂.isPath h₃ hy hx'
    (fun i => abs_lt.1 (hym i)) fun i => abs_lt.1 (hxm' i)
  obtain ⟨M, hM, hMp⟩ := RibbonLevel.exists_span_straight (Coupon := Coupon) l h₂ hy hym
  have hAM := hA.sum hM hy.injective h₁ h₂
  have hB := hAM.sum hC hy.injective (h₁.trans h₂) h₃
  obtain ⟨G, hbox, hfree, hlow, hhigh, hmid, harcs, A₀, hA₀, hA₀p⟩ :=
    RibbonLevel.exists_straight_tangle_of_span (c := 1 + δ) (k := 1) hx hxm hx' hxm' hB
      (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨hA', hM'⟩ := hA.restrict_picture_sum hM
  obtain ⟨hAM', hC'⟩ := hAM.restrict_picture_sum hC
  set Q := RibbonPicture.ofGraph G
  have hsub : ∀ {a b : ℝ}, -1 + ε ≤ a → b ≤ 1 - ε → Q.restrict {z | z 1 ∈ Icc a b} =
      ((A.sum M).sum C).picture.restrict {z | z 1 ∈ Icc a b} := fun {a b} ha hb => by
    have hs : {z : Space | z 1 ∈ Icc a b} ⊆ {z | z 1 ∈ Icc (-1 + ε) (1 - ε)} :=
      fun z hz => Icc_subset_Icc ha hb hz
    rw [← RibbonPicture.restrict_restrict _ hs, hmid, RibbonPicture.restrict_restrict _ hs]
  have hsub' : ∀ {a b : ℝ}, -1 + ε ≤ a → b ≤ μ → Q.restrict {z | z 1 ∈ Icc a b} =
      (A.sum M).picture.restrict {z | z 1 ∈ Icc a b} := fun {a b} ha hb => by
    have hs : {z : Space | z 1 ∈ Icc a b} ⊆ {z | z 1 ∈ Icc (-1 + ε) μ} :=
      fun z hz => Icc_subset_Icc ha hb hz
    rw [hsub ha (hb.trans h₃.le), ← RibbonPicture.restrict_restrict _ hs, hAM',
      RibbonPicture.restrict_restrict _ hs]
  have hQM : Q.restrict {z | z 1 ∈ Icc (-μ) μ} = (lineRibbons l y (Icc (-μ) μ), ∅) := by
    rw [hsub' h₁.le le_rfl, hM', RibbonPicture.restrict_eq_self
      (U := {z : Space | z 1 ∈ Icc (-μ) μ}) fun z hz => (hM.points_mem hz).2.1, hMp]
  have hrow : IsStraightRow Q l y (-μ) μ := by
    refine isStraightRow_of_lines (F := fun _ v => v) hy hym (fun p hp => ⟨fun h => ?_, ?_⟩)
      (congrArg RibbonPicture.coupons hQM) fun j w _ => ?_
    · exact ⟨p, (congrArg RibbonPicture.ribbons hQM).subset ⟨h, hp⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ((congrArg RibbonPicture.ribbons hQM).symm.subset hq).1
    · rcases h : (l.get j) with ⟨c, _ | _⟩ <;> simp [lineFraming, rowSign]
  have hends : ∀ w ∈ Icc (-μ) μ, RibbonTangle.HasEnds Q {z ∈ Q.ribbonSet | z 1 = w} l := by
    intro w hw
    have := hrow.hasEnds hw (U := {z : Space | |z 0| ≤ 1 ∧ |z 2| ≤ 1}) fun z _ => Iff.rfl
    rwa [RibbonPicture.restrict_eq_self (U := {z : Space | |z 0| ≤ 1 ∧ |z 2| ≤ 1})
      fun z hz => ⟨(hbox z hz).1.le, (hbox z hz).2.2.le⟩] at this
  have hw₁ : IsWordPicture Q d₁.slices s (-1 + ε) (-μ) := by
    rw [← isWordPicture_restrict_iff le_rfl le_rfl, hsub' le_rfl h₂.le, hA',
      isWordPicture_restrict_iff le_rfl le_rfl]
    exact hAw
  have hw₂ : IsWordPicture Q d₂.slices l μ (1 - ε) := by
    rw [← isWordPicture_restrict_iff le_rfl le_rfl, hsub (h₁.trans h₂).le le_rfl, hC',
      isWordPicture_restrict_iff le_rfl le_rfl]
    exact hCw
  have hv : IsWordPicture Q [] l (-μ) μ := by
    show IsVertical _ _ _ _
    have hc := hrow.isVertical (le_refl (-μ)) (le_refl μ)
    rwa [show Q.restrict (columnBox (-μ) μ) = Q.restrict {z | z 1 ∈ Icc (-μ) μ} from
      Prod.ext (Set.ext fun p => and_congr_right fun hp => ⟨fun h => h.2.2, fun h =>
          ⟨(hbox _ (.inl ⟨p, hp, rfl⟩)).1.le, (hbox _ (.inl ⟨p, hp, rfl⟩)).2.2.le, h⟩⟩)
        (Set.ext fun q => and_congr_right fun hq => exists_congr fun w => ⟨fun h => h.2.2, fun h =>
          have h' := hbox _ (.inr (mem_iUnion₂.2 ⟨q, hq, w, rfl⟩))
          ⟨h'.1.le, h'.2.2.le, h⟩⟩)] at hc
  have hword : IsWordPicture Q (d₁.comp d₂).slices s (-1 + ε) (1 - ε) := by
    have h := (hw₁.append d₁.isPath hv (show SlicedTangle.IsPath l [] l from rfl) h₁ h₂
      (hends _ ⟨le_rfl, h₂.le⟩)).append (by simpa using d₁.isPath) hw₂ d₂.isPath (h₁.trans h₂) h₃
      (hends _ ⟨h₂.le, le_rfl⟩)
    simpa [SlicedTangle.comp] using h
  obtain ⟨G', hs, hbox', hfree', hWr, hWr', hkeep, hc, hcp⟩ := exists_reframed_tangle (d₁.comp d₂)
      hδ hx
    hxm hx' hxm' W hW hW2 W' hW' hW2' hε hε1 hsW hsW' hbox hfree hlow hhigh hword harcs
  refine ⟨G', μ, by linarith, by linarith, hs, hbox', hfree', hWr, hWr', ?_,
    A₀, hA₀, hA₀p ▸ hc, hA₀p ▸ hcp⟩
  have hs' : {z : Space | z 1 ∈ Icc (-μ) μ} ⊆ {z | z 1 ∈ Icc (-1 + ε) (1 - ε)} :=
    fun z hz => Icc_subset_Icc h₁.le h₃.le hz
  rw [← RibbonPicture.restrict_restrict _ hs', hkeep, RibbonPicture.restrict_restrict _ hs', hQM]

end Canon.Skein

end
