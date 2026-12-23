import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossShrunk
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongChordBox
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongMagnified
import Canon.TangleGeneral.Higher.Proofs.Birth.LegDescent

/-!
# The contraction along the axis after a new leg is shrunk and contracted across

A part of a flattened and shrunk family of a new leg, contracted to scale `0` across the axis and
cut down, is on its axis the reached family magnified across, with the shrunk profile.  So its
fold lies within the width of the inflection of the leg, and where it descends the inflection is
in its squeezed span.  With the rows in the intervals narrowed about the centres the numbers of
the leg then give the cuts of the contraction along the axis about the inflection, and the chords
keep the boxes.

## Main results

* `TangleGeneral.Higher.exists_magnified_shifted`: the magnified axis.
* `TangleGeneral.Higher.IsShrunkAcross.inflection_mem_span`: **the centre.**
* `TangleGeneral.Higher.IsShrunkAcross.hasAlongMargins`: the margins.
* `TangleGeneral.Higher.IsShrunkAcross.alongCuts`,
  `TangleGeneral.Higher.IsShrunkAcross.chordKeepsBox`: **the cuts and the chords.**
-/

open CategoryTheory Opposite Set Filter HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral (spanInflection)
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- Where a profile with an inflection descends between points at which it rises, the inflection
is between them. -/
theorem IsInflectedProfile.mem_Ioo_of_descends {μ : ℝ → ℝ} {x₀ a c Y : ℝ}
    (h : IsInflectedProfile μ x₀) (ha : 0 < deriv μ a) (hc : 0 < deriv μ c) (hY : Y ∈ Icc a c)
    (hd : deriv μ Y < 0) : x₀ ∈ Ioo a c := by
  refine ⟨not_le.1 fun e ↦ ?_, not_le.1 fun e ↦ ?_⟩
  · exact ((h.strictMonoOn_deriv.monotoneOn (mem_Ici.2 e) (mem_Ici.2 (e.trans hY.1)) hY.1).trans
      hd.le).not_gt ha
  · have := h.mirror.1.strictMonoOn_deriv.monotoneOn (mem_Ici.2 (neg_le_neg e))
      (mem_Ici.2 (neg_le_neg (hY.2.trans e))) (neg_le_neg hY.2)
    rw [h.mirror.2, h.mirror.2, neg_neg, neg_neg] at this
    linarith

variable {k n : ℕ} {p : Fin (n + 1)}

section Magnified

variable {l : ℕ} {K K₁ : Fin (k + (n + 1)) → ℕ}
  {σ τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {ν : PBordSimplex 0 (n + 1) (k + (n + 1)) K₁ l} {J₀ : ∀ i, IntSimplex (K i) l}
  {T : (Fin (l + 1) → ℝ) → ℝ}

/-- **A flattened family contracted across is magnified on its axis**, with the moved profile. -/
theorem exists_magnified_shifted (hn : 1 ≤ n) (hc : HasMemberCharts σ p) {C : FoldStar σ}
    {e : ℝ × (Fin (l + 1) → ℝ) → ℝ} {Λ : (Fin (l + 1) → ℝ) → ℝ} (hR : IsShiftRoom C e Λ)
    (hΛ : ∀ s : ExtSimplex l, 0 ≤ Λ s.1)
    (hτ : ∀ (s : ExtSimplex l) y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M ↔ (y, s) ∈ boxFamily τ.I ∧
      ((0 : Fin 0 → ℝ), unflattenMove (axisDir k n) (Fin.last (k + n)) (C.shiftedLevel e) Λ
        (y, s.1), s) ∈ σ.M)
    (hspan : ∀ s, Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s) ⊆
      Icc ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
        ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s))
    (hν : ν.M = acrossSet p τ.M T J₀ ∩ Prod.snd ⁻¹' boxFamily ν.I) (s : ExtSimplex l) :
    ∃ dom φ F sh D ψ G sg, IsBirthChart (l := 0) p (memberOverPoint ν.M s) dom φ F sh ∧
      IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg ∧
      IsMagnifiedOn p (foldSet ν s) (1 + Λ s.1) φ F ψ G ∧
      ∀ X ∈ foldSet ν s, F (Pi.single p X, pointParam) = C.shiftedProfile e (Λ s.1) s X := by
  obtain ⟨D, ψ, G, sg, g⟩ := hc s
  obtain ⟨dom₁, φ₁, F₁, sh₁, g₁, hm₁, hF₁⟩ := g.exists_magnified_flattened
    (b := C.shiftedProfile e (Λ s.1) s) hn (hΛ s)
    (hR.contDiff_shiftedLevel.comp (contDiff_id.prodMk contDiff_const))
    (hR.contDiff_shiftedProfile _ s) (hR.third s _ ⟨hΛ s, le_rfl⟩) (hτ s) fun X hX ↦ by
      obtain ⟨a, ha, -, he⟩ := C.exists_foldPoint_shifted hn hc e Λ (hspan s hX)
      exact ⟨a, ha, he⟩
  obtain ⟨dom, φ, F, sh, gν, hm, hF⟩ := g₁.exists_magnified_across hn hm₁ hν
  refine ⟨dom, φ, F, sh, D, ψ, G, sg, gν, g, fun X hX ↦ hm X ((mem_foldSet_iff hn gν).1 hX),
    fun X hX ↦ ?_⟩
  obtain ⟨-, e⟩ := hF X ((mem_foldSet_iff hn gν).1 hX)
  exact e.trans (hF₁ X)

end Magnified

section Leg

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)
  (flat : SmoothMargins (Z : SSet) ℝ)
  (hflat : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, IsUpperSet {Λ | flat.Allows z s Λ})
  (α : TwistAction k (n + 1) V)

/-- The shrunk profile at the full magnification has the inflection of the leg. -/
theorem isInflectedProfile_legShift {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    IsInflectedProfile ((hfold z).some.shiftedProfile
      (legShift r hfold hn hcharts hdown flat hflat z)
      (legMagnification r hfold hn hcharts hdown flat hflat z s.1) s)
      ((legInflection r hfold hn hcharts hdown).value z s) := by
  have hΛ : ∀ w, 0 < legMagnification r hfold hn hcharts hdown flat hflat z w :=
    (legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).2
  have e := (inflection_spec r hfold hn hcharts hdown z s).1
  have hi := (isShrinkRoom_legWidth r hfold hn hcharts hdown z).isInflectedProfile_shrunkProfile
    s.1 (t := 1) (right_mem_Icc.2 zero_le_one)
  rw [← e] at hi
  unfold legShift
  rw [FoldStar.shiftedProfile_shrinkShift, div_self (hΛ s.1).ne']
  exact hi

/-- **A part of the shrunk family**: `τ` is the part in boxes within the squeezed ones, with each
interval of the rows within the one narrowed about the centre. -/
structure IsShrunkPart {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (τ : PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (d.unop i).len) L.unop.len) : Prop where
  /-- `τ` is the part of the shrunk family in its boxes. -/
  part : ∀ x, x ∈ τ.M ↔ x ∈ (shrinkImage r hfold hn hcharts hdown flat hflat α (fun _ ↦ 1) z).M ∧
    x.2 ∈ boxFamily τ.I
  /-- Its intervals of the two last directions are within the squeezed ones. -/
  ends : ∀ i, axisDir k n ≤ i → ∀ s, (reachedEnd r hfold z i).a 0 s ≤ (τ.I i).a 0 s ∧
    (τ.I i).b (Fin.last _) s ≤ (reachedEnd r hfold z i).b (Fin.last _) s
  /-- Those of the rows are within the narrowed ones. -/
  rows : ∀ i, i < axisDir k n → ∀ j s,
    let J := narrowIntervals p (reachedFamily r z).I
      (isSmooth_legCentre r hfold hn hcharts hdown z) (isSmooth_legRate r hfold hn hcharts z)
      (fun s ↦ (legRate_spec r hfold hn hcharts z s).1.1) i
    J.a j s ≤ (τ.I i).a j s ∧ (τ.I i).b j s ≤ J.b j s

/-- **A part of the shrunk family contracted across**: `ν` is such a part `τ` at the scale `0` in
the boxes `J₀`, cut down, with the rows and the window within those of `τ`. -/
structure IsShrunkAcross {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (τ ν : PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (d.unop i).len) L.unop.len)
    (J₀ : ∀ i, IntSimplex (d.unop i).len L.unop.len) (T : (Fin (L.unop.len + 1) → ℝ) → ℝ) :
    Prop extends IsShrunkPart r hfold hn hcharts hdown flat hflat α z τ where
  /-- `ν` is `τ` at the scale `0`, cut down. -/
  scaled : ν.M = acrossSet p τ.M T J₀ ∩ Prod.snd ⁻¹' boxFamily ν.I
  /-- The scale is `0`. -/
  scale_eq : ∀ s : ExtSimplex L.unop.len, T s.1 = 0
  /-- Its rows are within those of `τ`. -/
  within_rows : ∀ i, i < axisDir k n → ∀ j s,
    (τ.I i).a j s ≤ (ν.I i).a j s ∧ (ν.I i).b j s ≤ (τ.I i).b j s
  /-- So is its window. -/
  within_window : ∀ s, (τ.I (Fin.last (k + n))).a 0 s ≤ (ν.I (Fin.last (k + n))).a 0 s ∧
    (ν.I (Fin.last (k + n))).b (Fin.last _) s ≤ (τ.I (Fin.last (k + n))).b (Fin.last _) s

variable {r hfold hn hcharts hdown flat hflat α}
  {L : SimplexCategoryᵒᵖ} {z : (Z : SSet).obj L}
  {τ ν : PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (d.unop i).len) L.unop.len}
  {J₀ : ∀ i, IntSimplex (d.unop i).len L.unop.len} {T : (Fin (L.unop.len + 1) → ℝ) → ℝ}
  (h : IsShrunkAcross r hfold hn hcharts hdown flat hflat α z τ ν J₀ T) (s : ExtSimplex L.unop.len)
include h

/-- **Its axis is magnified**, with the shrunk profile. -/
theorem IsShrunkAcross.exists_chart :
    ∃ dom φ F sh D ψ G sg, IsBirthChart (l := 0) p (memberOverPoint ν.M s) dom φ F sh ∧
      IsBirthChart (l := 0) p (memberOverPoint (reachedFamily r z).M s) D ψ G sg ∧
      IsMagnifiedOn p (foldSet ν s)
        (1 + legMagnification r hfold hn hcharts hdown flat hflat z s.1) φ F ψ G ∧
      ∀ Y ∈ foldSet ν s, F (Pi.single p Y, pointParam) = (hfold z).some.shiftedProfile
        (legShift r hfold hn hcharts hdown flat hflat z)
        (legMagnification r hfold hn hcharts hdown flat hflat z s.1) s Y := by
  refine exists_magnified_shifted hn (hcharts z)
    (isShiftRoom_legShift r hfold hn hcharts hdown flat hflat z)
    (fun t ↦ ((legMagnification_contDiff_pos r hfold hn hcharts hdown flat hflat z).2 t.1).le)
    (unflattenMove_mem_iff_of_shrinkImage r hfold hn hcharts hdown flat hflat α z h.part
      (boxFamily_subset_reachedEnd r hfold hn hcharts hdown z h.ends fun i hi j t ↦
        ⟨j, h.rows i hi j t⟩))
    (fun t x hx ↦ ⟨(h.ends _ le_rfl t).1.trans hx.1.le, hx.2.le.trans (h.ends _ le_rfl t).2⟩)
    h.scaled s

/-- The values on its fold are in the squeezed window. -/
theorem IsShrunkAcross.shifted_mem_window {Y : ℝ} (hY : Y ∈ foldSet ν s) :
    (hfold z).some.shiftedProfile (legShift r hfold hn hcharts hdown flat hflat z)
        (legMagnification r hfold hn hcharts hdown flat hflat z s.1) s Y ∈
      Ioo ((reachedEnd r hfold z (Fin.last (k + n))).a 0 s)
        ((reachedEnd r hfold z (Fin.last (k + n))).b (Fin.last _) s) := by
  obtain ⟨dom, φ, F, sh, -, -, -, -, g, -, -, hF⟩ := h.exists_chart s
  obtain ⟨hy, hye⟩ := (mem_foldPoints_iff hn g).1 (foldPoint_mem (z := (Y, s)) hY)
  obtain ⟨h₁, h₂⟩ := ν.subset_box _ (foldPoint_mem (z := (Y, s)) hY).1 (Fin.last (k + n))
  dsimp only at h₁ h₂
  rw [← hye, g.last_eq _ hy, hF Y hY] at h₁ h₂
  exact ⟨((h.ends _ (Fin.le_last _) s).1.trans (h.within_window s).1).trans_lt h₁,
    h₂.trans_le ((h.within_window s).2.trans (h.ends _ (Fin.le_last _) s).2)⟩

/-- **Its fold is within the width of the inflection.** -/
theorem IsShrunkAcross.abs_sub_inflection_lt {Y : ℝ} (hY : Y ∈ foldSet ν s) :
    |Y - (legInflection r hfold hn hcharts hdown).value z s| <
      (legWidth r hfold hn hcharts hdown).value z s :=
  abs_sub_inflection_lt_legShift r hfold hn hcharts hdown flat hflat z s
    (h.shifted_mem_window s hY)

variable (C : FoldStar ν) (hcν : HasMemberCharts ν p)

include hcν in
/-- **Where it descends the inflection is in its squeezed span.** -/
theorem IsShrunkAcross.inflection_mem_span
    (hd : ∃ Y ∈ foldSet ν s, deriv (fun W ↦ foldValue ν (W, s)) Y < 0) :
    (legInflection r hfold hn hcharts hdown).value z s ∈
      Ioo ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
        ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s) := by
  obtain ⟨dom, φ, F, sh, -, -, -, -, g, -, -, hF⟩ := h.exists_chart s
  obtain ⟨Y, hY, hdY⟩ := C.exists_straight_descends hn hcν hd
  obtain ⟨e₀, e₁⟩ := foldIntervals_one_span C.toProfile C.isSmooth hn s
  obtain ⟨h₀, h₁, h₂⟩ := C.toProfile.points_lt s
  -- on the fold the slopes are those of the shrunk profile
  have hfd : ∀ W ∈ Icc (C.toProfile.spanStart s) (C.toProfile.spanEnd s), W ∈ foldSet ν s :=
    fun W hW ↦ C.mem_foldSet_iff_profile.2 (profile_span C.toProfile hW).1
  have hopen : IsOpen (foldSet ν s) :=
    (hcν.isOpen_foldSet hn).preimage (Continuous.prodMk_left s)
  have hslope : ∀ W ∈ foldSet ν s, deriv (fun U ↦ foldValue ν (U, s)) W =
      deriv ((hfold z).some.shiftedProfile (legShift r hfold hn hcharts hdown flat hflat z)
        (legMagnification r hfold hn hcharts hdown flat hflat z s.1) s) W := fun W hW ↦
    ((foldValue_eventuallyEq g hW hn).trans
      ((hopen.eventually_mem hW).mono hF)).deriv_eq
  have hY' := hfd Y ⟨h₀.le.trans hY.1, hY.2.trans h₂.le⟩
  have hinfl := isInflectedProfile_legShift r hfold hn hcharts hdown flat hflat z s
  have hA := hfd (C.toProfile.straightStart s) ⟨h₀.le, h₁.le.trans h₂.le⟩
  have hB := hfd (C.toProfile.straightEnd s) ⟨h₀.le.trans h₁.le, h₂.le⟩
  have := hinfl.mem_Ioo_of_descends
    (by rw [← hslope _ hA, (C.foldValue_eventuallyEq hn hcν hA).deriv_eq]
        exact (profile_le_of_le_straightStart (C.mem_foldSet_iff_profile.1 hA) le_rfl).2)
    (by rw [← hslope _ hB, (C.foldValue_eventuallyEq hn hcν hB).deriv_eq]
        exact (le_profile_of_straightEnd_le (C.mem_foldSet_iff_profile.1 hB) le_rfl).2)
    hY (hslope _ hY' ▸ hdY)
  rw [e₀, e₁]
  exact ⟨h₀.trans this.1, this.2.trans h₂⟩

omit s in
/-- The squeezed rows are within the narrowed ones, and the squeezed window within the reached
one. -/
theorem IsShrunkAcross.bounds (s : ExtSimplex L.unop.len) :
    let J := foldIntervals C.toProfile C.isSmooth fun _ ↦ 1
    (((reachedFamily r z).I (Fin.last (k + n))).a 0 s ≤ (J (Fin.last (k + n))).a 0 s ∧
      (J (Fin.last (k + n))).b (Fin.last _) s ≤
        ((reachedFamily r z).I (Fin.last (k + n))).b (Fin.last _) s) ∧
    (∀ i, IsNarrowRow k n p i → ∀ j,
      let c := legCentre r hfold hn hcharts hdown z s i
      let R := (legRate r hfold hn hcharts).value z s
      c + R * (((reachedFamily r z).I i).a j s - c) ≤ (J i).a j s ∧
        (J i).b j s ≤ c + R * (((reachedFamily r z).I i).b j s - c)) ∧
    ∀ i, i < axisDir k n → ¬ IsNarrowRow k n p i → ∀ j,
      ((reachedFamily r z).I i).a j s ≤ (J i).a j s ∧
        (J i).b j s ≤ ((reachedFamily r z).I i).b j s := by
  intro J
  have hrow : ∀ i, i < axisDir k n → ∀ j,
      let N := narrowIntervals p (reachedFamily r z).I
        (isSmooth_legCentre r hfold hn hcharts hdown z) (isSmooth_legRate r hfold hn hcharts z)
        (fun s ↦ (legRate_spec r hfold hn hcharts z s).1.1) i
      N.a j s ≤ (J i).a j s ∧ (J i).b j s ≤ N.b j s := fun i hi j ↦ by
    simp only [J, foldIntervals_of_ne _ _ _ hi.ne (hi.trans_le (Fin.le_last _)).ne]
    exact ⟨(h.rows i hi j s).1.trans (h.within_rows i hi j s).1,
      (h.within_rows i hi j s).2.trans (h.rows i hi j s).2⟩
  refine ⟨?_, fun i hi j ↦ ?_, fun i hi hn' j ↦ ?_⟩
  · obtain ⟨c, e₁, -⟩ := C.exists_level_squeezed hn (fun _ ↦ 1) 0 s
    obtain ⟨c', -, e₂⟩ := C.exists_level_squeezed hn (fun _ ↦ 1) (Fin.last _) s
    exact last_window_subset r hfold hn z
      ⟨((h.ends _ (Fin.le_last _) s).1.trans (h.within_window s).1).trans
          (((ν.I _).a_mono 0 c (Fin.zero_le _) s).trans e₁),
        (e₂.trans ((ν.I _).b_mono c' _ (Fin.le_last _) s)).trans
          ((h.within_window s).2.trans (h.ends _ (Fin.le_last _) s).2)⟩
  · obtain ⟨m₁, m₂⟩ := hrow i (lt_of_le_of_ne (le_axisDir hi.ne.2) hi.ne.1) j
    have e := narrowIntervals_of_mem p (reachedFamily r z).I
      (isSmooth_legCentre r hfold hn hcharts hdown z) (isSmooth_legRate r hfold hn hcharts z)
      (fun s ↦ (legRate_spec r hfold hn hcharts z s).1.1) hi j s
    exact ⟨e.1.symm.trans_le m₁, m₂.trans_eq e.2⟩
  · simpa only [narrowIntervals_of_not_mem _ _ _ _ _ hn'] using hrow i hi j

omit s in
/-- The squeezed span lies within the width of the inflection. -/
private theorem IsShrunkAcross.span_subset_width (s : ExtSimplex L.unop.len) :
    Ioo ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).a 0 s)
        ((foldIntervals C.toProfile C.isSmooth (fun _ ↦ 1) (axisDir k n)).b (Fin.last _) s) ⊆
      foldSet ν s ∩ Icc ((legInflection r hfold hn hcharts hdown).value z s -
          (legWidth r hfold hn hcharts hdown).value z s)
        ((legInflection r hfold hn hcharts hdown).value z s +
          (legWidth r hfold hn hcharts hdown).value z s) := fun Y hY ↦ by
  have hf := C.mem_foldSet
    (foldSet_of_mem_squeezed C.toProfile C.isSmooth hn (Ioo_subset_Icc_self hY)).1
  obtain ⟨e₁, e₂⟩ := abs_lt.1 (h.abs_sub_inflection_lt s hf)
  exact ⟨hf, ⟨by linarith, by linarith⟩⟩

variable (hd : ∀ s, ∃ Y ∈ foldSet ν s, deriv (fun W ↦ foldValue ν (W, s)) Y < 0)

include hcν hd in
/-- **The numbers of the leg give the margins** about the inflection. -/
theorem IsShrunkAcross.hasAlongMargins :
    HasAlongMargins p ν (foldIntervals C.toProfile C.isSmooth fun _ ↦ 1)
      (pointValue ((legInflection r hfold hn hcharts hdown).value z)) s := by
  have hmem := fun s ↦ h.inflection_mem_span s C hcν (hd s)
  have hspan := fun s ↦ h.span_subset_width C s
  obtain ⟨h₁, h₂, h₃⟩ := h.bounds C s
  obtain ⟨dom, φ, F, sh, D, ψ, G, sg, g, g₀, hm, hF⟩ := h.exists_chart s
  refine hasAlongMargins_legWidth r hfold hn hcharts flat hflat hdown z (pointValue_val _ s)
    ⟨dom, φ, F, sh, D, ψ, G, sg, g, g₀, fun Y hY ↦ hm Y (hspan s hY).1, fun Y hY ↦ ?_⟩
    h₁ (by simpa only [pointValue_val] using hmem s)
    (fun Y hY ↦ by simpa only [pointValue_val] using (hspan s hY).2) h₂ h₃
  obtain ⟨e₁, e₂⟩ := h.shifted_mem_window s (hspan s hY).1
  have e := hF Y (hspan s hY).1
  obtain ⟨w₁, w₂⟩ := last_window_subset r hfold hn z (s := s) ⟨le_rfl, le_rfl⟩
  rw [← e] at e₁ e₂
  exact ⟨w₁.trans e₁.le, e₂.le.trans w₂⟩

omit s in
include hcν hd in
/-- **The numbers of the leg give the cuts of the contraction along the axis** about the
inflection. -/
theorem IsShrunkAcross.alongCuts {T' : (Fin (L.unop.len + 1) → ℝ) → ℝ} (hT : ContDiff ℝ ∞ T')
    (hT' : ∀ s : ExtSimplex L.unop.len, T' s.1 ∈ Icc (0 : ℝ) 1) :
    AlongCuts p ν (foldIntervals C.toProfile C.isSmooth fun _ ↦ 1)
      (pointValue ((legInflection r hfold hn hcharts hdown).value z)) T' :=
  alongCuts_of_hasAlongMargins hn (contDiff_legInflection r hfold hn hcharts hdown z) hT hT'
    (fun s ↦ by simpa only [pointValue_val] using h.inflection_mem_span s C hcν (hd s))
    (fun i hi j s Y a ha _ hwin hj ↦ C.exists_interval_squeezed hn _ hi j s Y a ha hwin hj)
    fun s ↦ h.hasAlongMargins s C hcν hd

omit s in
/-- **The chords keep the boxes** about the inflection, where there is room. -/
theorem IsShrunkAcross.chordKeepsBox {T' : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (hT' : ∀ s : ExtSimplex L.unop.len, T' s.1 ∈ Icc (0 : ℝ) 1)
    (hroom : IsAlongRoom p ν (foldIntervals C.toProfile C.isSmooth fun _ ↦ 1)
      (pointValue ((legInflection r hfold hn hcharts hdown).value z))) :
    ChordKeepsBox ν (foldIntervals C.toProfile C.isSmooth fun _ ↦ 1)
      (pointValue ((legInflection r hfold hn hcharts hdown).value z)) T' := by
  have hspan := fun s ↦ h.span_subset_width C s
  refine chordKeepsBox_legNumbers r hfold hn hcharts z hroom hT' (fun s ↦ ?_)
    (W := (legWidth r hfold hn hcharts hdown).value z) (fun s ↦ ?_)
    (fun s Y hY ↦ by simpa only [pointValue_val] using (hspan s hY).2)
    (fun s i hi j ↦ ?_) fun s ↦ (h.bounds C s).2.2
  · obtain ⟨dom, φ, F, sh, D, ψ, G, sg, g, g₀, hm, -⟩ := h.exists_chart s
    exact ⟨dom, φ, F, sh, D, ψ, G, sg, _, g, g₀, fun Y hY ↦ hm Y (hspan s hY).1⟩
  · obtain ⟨hW, hP, hQ, hslope⟩ :=
      (legWidthMargins r hfold hn hcharts hdown).allows_choice z s
    obtain ⟨-, -, hP', hQ'⟩ := span_eq r hfold hn z s
    rw [IsAxisWidth]
    simp only [pointValue_val]
    exact ⟨hW, hP'.trans hP, hQ.trans hQ', hslope⟩
  · simpa only [pointValue_val, legCentre] using (h.bounds C s).2.1 i hi j

end Leg

end TangleGeneral.Higher
