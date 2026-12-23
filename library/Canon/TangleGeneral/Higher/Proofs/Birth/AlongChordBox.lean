import Canon.TangleGeneral.Higher.Proofs.Birth.AlongMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongStar

/-!
# Chords of a leg keep the boxes

Over a width about the centre where the axis varies less than a bound, the chords of the axis stay
within the bound of the point at the centre, as the axis does.  So when the span is in such a
width and the boxes hold intervals of that radius about this point, the chords are in the boxes
exactly where the axes are.  The numbers of a leg give this in rows narrowed about the centre.

## Main results

* `TangleGeneral.Higher.chordKeepsBox_of_width`: **the chords over a width.**
* `TangleGeneral.Higher.chordKeepsBox_legNumbers`: **from the numbers of a leg.**
-/

open CategoryTheory Opposite Set Filter HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' K₀ : Fin (k + (n + 1)) → ℕ}

/-- **Over a width the chords keep the boxes**: the horizontal coordinates of the axis are those
of a family with a width about the centres which holds the spans, and the boxes hold the bound
about its points at the centres. -/
theorem chordKeepsBox_of_width {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
    {σ₀ : PBordSimplex 0 (n + 1) (k + (n + 1)) K₀ l} {J : ∀ i, IntSimplex (K' i) l}
    {ζ T : (Fin (l + 1) → ℝ) → ℝ} (hn : 1 ≤ n) (hroom : IsAlongRoom p σ J ζ)
    (hT : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1) (hc₀ : HasMemberCharts σ₀ p)
    {P Q b : ExtSimplex l → ℝ} (hspan₀ : ∀ s, Icc (P s) (Q s) ⊆ foldSet σ₀ s)
    {W : ExtSimplex l → ℝ} (hwidth : ∀ s, IsAxisWidth σ₀ P Q (fun t ↦ ζ t.1) b s (W s))
    (hnear : ∀ s, Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) ⊆
      Icc (ζ s.1 - W s) (ζ s.1 + W s))
    (hhor : ∀ s, ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
      horizontal k n (foldPoint σ (X, s)) = horizontal k n (foldPoint σ₀ (X, s)))
    (hfit : ∀ s : ExtSimplex l, ∀ r, r ≠ axisDir k n → r ≠ Fin.last (k + n) →
      Icc (foldPoint σ₀ (ζ s.1, s) r - b s) (foldPoint σ₀ (ζ s.1, s) r + b s) ⊆
        Ioo ((J r).a 0 s) ((J r).b (Fin.last _) s)) :
    ChordKeepsBox σ J ζ T := fun s X hX ↦ by
  obtain ⟨D, ψ, G, sg, g, hax, -⟩ := hroom.exists_chart s
  have hh := hroom.holdsAxis hax (hT s) hX
  obtain ⟨hW, hP, hQ, hslope⟩ := hwidth s
  have hdiff₀ : ∀ Y ∈ Icc (ζ s.1 - W s) (ζ s.1 + W s),
      DifferentiableAt ℝ (fun Z ↦ horizontal k n (foldPoint σ₀ (Z, s))) Y := fun Y hY ↦
    differentiableAt_pi.2 fun r ↦ (hc₀.differentiableAt_foldPoint hn (z := (Y, s))
      (hspan₀ s ⟨hP.le.trans hY.1, hY.2.trans hQ.le⟩) r.castSucc).1
  have hslope₀ : ∀ Y ∈ Icc (ζ s.1 - W s) (ζ s.1 + W s), ∀ r : Fin (k + n),
      |deriv (fun Z ↦ horizontal k n (foldPoint σ₀ (Z, s)) r) Y| * W s ≤ b s :=
    fun Y hY r ↦ (hslope Y hY r.castSucc r.castSucc_lt_last.ne).le
  -- chords of either scale of the axis are near its point at the centre
  have hnear₀ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : Fin (k + n),
      |axisChord (fun Z ↦ horizontal k n (foldPoint σ (Z, s))) (ζ s.1) t X r -
        foldPoint σ₀ (ζ s.1, s) r.castSucc| ≤ b s := fun t ht r ↦ by
    have hcc : ζ s.1 ∈ Icc (ζ s.1 - W s) (ζ s.1 + W s) := ⟨by linarith, by linarith⟩
    rw [axisChord_congr (b := fun Z ↦ horizontal k n (foldPoint σ₀ (Z, s)))
        (eventually_of_mem (isOpen_Ioo.mem_nhds (hroom.centre s)) fun Y hY ↦ hhor s Y hY)
        (hhor s _ ((convex_Ioo _ _).add_smul_sub_mem (hroom.centre s) hX ht)),
      axisChord_apply (hdiff₀ _ hcc)]
    exact abs_axisChord_sub_le (a := fun Z ↦ horizontal k n (foldPoint σ₀ (Z, s)) r) hW
      (fun Y hY ↦ differentiableAt_pi.1 (hdiff₀ Y hY) r) (fun Y hY ↦ hslope₀ Y hY r) ht
      (hnear s hX)
  -- so off the axis and the last time both are in the boxes
  have hmid : ∀ i, i ≠ axisDir k n → i ≠ Fin.last (k + n) →
      chordPoint σ ζ T (X, s) i ∈ Ioo ((J i).a 0 s) ((J i).b (Fin.last _) s) ∧
        foldPoint σ (X, s) i ∈ Ioo ((J i).a 0 s) ((J i).b (Fin.last _) s) := fun i hi hl ↦ by
    obtain ⟨r, rfl⟩ : ∃ r : Fin (k + n), r.castSucc = i := Fin.exists_castSucc_eq.2 hl
    have h₁ := hnear₀ 1 (right_mem_Icc.2 zero_le_one) r
    rw [axisChord_one] at h₁
    refine ⟨hfit s _ hi hl (mem_Icc_iff_abs_le.1 ((abs_sub_comm _ _).trans_le ?_)),
      hfit s _ hi hl (mem_Icc_iff_abs_le.1 ((abs_sub_comm _ _).trans_le h₁))⟩
    simpa [chordPoint] using hnear₀ (T s.1) (hT s) r
  have haxis : chordPoint σ ζ T (X, s) (axisDir k n) = X := by
    rw [← g.alongPoint_single_eq_chordPoint hn hh]
    exact (g.alongPoint_axisDir hn (q := (Pi.single p X, pointParam)) (by simpa using hh)).trans
      (by simp)
  have hlast : chordPoint σ ζ T (X, s) (Fin.last (k + n)) =
      foldPoint σ (X, s) (Fin.last (k + n)) := by
    simp [chordPoint]
  constructor <;> intro hb i <;> refine mem_Ioo.1 ?_ <;> dsimp only
  · rcases eq_or_ne i (axisDir k n) with rfl | hi
    · rw [(foldPoint_axisDir hn g hh.1).2]
      exact hX
    rcases eq_or_ne i (Fin.last (k + n)) with rfl | hl
    · rw [← hlast]
      exact mem_Ioo.2 (hb _)
    exact (hmid i hi hl).2
  · rcases eq_or_ne i (axisDir k n) with rfl | hi
    · rw [haxis]
      exact hX
    rcases eq_or_ne i (Fin.last (k + n)) with rfl | hl
    · rw [hlast]
      exact mem_Ioo.2 (hb _)
    exact (hmid i hi hl).1

/-- **Charts magnified across have the horizontal coordinates of the axis.** -/
theorem horizontal_foldPoint_eq_of_isMagnifiedOn (hn : 1 ≤ n)
    {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {σ₀ : PBordSimplex 0 (n + 1) (k + (n + 1)) K₀ l}
    {s : ExtSimplex l} {S : Set ℝ} {c : ℝ}
    {dom D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (h : IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh)
    (g : IsBirthChart (l := 0) p (memberOverPoint σ₀.M s) D ψ G sg)
    (hm : IsMagnifiedOn p S c φ F ψ G) {Y : ℝ} (hY : Y ∈ S) (hσ : Y ∈ foldSet σ s)
    (hσ₀ : Y ∈ foldSet σ₀ s) :
    horizontal k n (foldPoint σ (Y, s)) = horizontal k n (foldPoint σ₀ (Y, s)) := by
  rw [(foldPoint_axisDir hn h ((mem_foldSet_iff hn h).1 hσ)).1,
    (foldPoint_axisDir hn g ((mem_foldSet_iff hn g).1 hσ₀)).1]
  exact (hm Y hY).1

/-- A closed interval within the narrowed gap is inside intervals ending outside the narrowed
one. -/
private theorem subset_narrowed {c R g e a b b₀ a₁ : ℝ} (hR : 0 < R) (he : e < R * g)
    (ho₀ : b₀ + g < c) (ho₁ : c + g < a₁) (ha : a ≤ c + R * (b₀ - c))
    (hb : c + R * (a₁ - c) ≤ b) : Icc (c - e) (c + e) ⊆ Ioo a b := fun x hx ↦ by
  have := mul_lt_mul_of_pos_left (show g < c - b₀ by linarith) hR
  have := mul_lt_mul_of_pos_left (show g < a₁ - c by linarith) hR
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- A closed interval within the gap is inside intervals ending outside it. -/
private theorem subset_outer {c g e a b b₀ a₁ : ℝ} (he : e ≤ g) (ho₀ : b₀ + g < c)
    (ho₁ : c + g < a₁) (ha : a ≤ b₀) (hb : a₁ ≤ b) : Icc (c - e) (c + e) ⊆ Ioo a b := fun x hx ↦
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
  (hfoldStar : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)

/-- The intervals about the centres hold the variation left to the axis. -/
private theorem legVariation_fit {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) {Y : ℝ}
    (hY : Y ∈ Icc ((spanStart r hfoldStar hn).value z s) ((spanEnd r hfoldStar hn).value z s))
    {i : Fin (k + (n + 1))} (hl : i ≠ Fin.last (k + n)) {a b : ℝ}
    (hab : (IsNarrowRow k n p i →
        a ≤ foldPoint (reachedFamily r z).toPBordSimplex (Y, s) i +
          (legRate r hfoldStar hn hcharts).value z s * (((reachedFamily r z).I i).b 0 s -
            foldPoint (reachedFamily r z).toPBordSimplex (Y, s) i) ∧
        foldPoint (reachedFamily r z).toPBordSimplex (Y, s) i +
          (legRate r hfoldStar hn hcharts).value z s * (((reachedFamily r z).I i).a (Fin.last _) s -
            foldPoint (reachedFamily r z).toPBordSimplex (Y, s) i) ≤ b) ∧
      (¬ IsNarrowRow k n p i →
        a ≤ ((reachedFamily r z).I i).b 0 s ∧ ((reachedFamily r z).I i).a (Fin.last _) s ≤ b)) :
    Icc (foldPoint (reachedFamily r z).toPBordSimplex (Y, s) i -
        (legVariation r hfoldStar hn hcharts).value z s)
      (foldPoint (reachedFamily r z).toPBordSimplex (Y, s) i +
        (legVariation r hfoldStar hn hcharts).value z s) ⊆ Ioo a b := by
  obtain ⟨hR, hδ, he, heδ, heg, -⟩ := legRate_spec r hfoldStar hn hcharts z s
  have hgap : IsRowGap (reachedFamily r z).toPBordSimplex ((spanStart r hfoldStar hn).value z)
      ((spanEnd r hfoldStar hn).value z) s ((rowGapValue r hfoldStar hn hcharts).value z s) :=
    (gapMargins r hfoldStar hn hcharts).allows_choice z s
  obtain ⟨o₁, o₂⟩ := hgap.outer (span_subset_foldSet r hfoldStar hn z s) hY hl
  by_cases hN : IsNarrowRow k n p i
  · exact subset_narrowed hR.1 (by linarith) o₁ o₂ (hab.1 hN).1 (hab.1 hN).2
  · exact subset_outer (by linarith [hgap.1]) o₁ o₂ (hab.2 hN).1 (hab.2 hN).2

/-- **The numbers of a leg keep the chords with the axes**: in families whose axes over the spans
have the horizontal coordinates of the reached ones, in intervals over a width about the centres,
with the rows inside those narrowed about the points there at the rate and the others before the
axis inside the reached ones. -/
theorem chordKeepsBox_legNumbers {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    {K₁ : Fin (k + (n + 1)) → ℕ} {ν : PBordSimplex 0 (n + 1) (k + (n + 1)) K₁ L.unop.len}
    {J : ∀ i, IntSimplex (d.unop i).len L.unop.len} {ζ T : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (hroom : IsAlongRoom p ν J ζ) (hT : ∀ s : ExtSimplex L.unop.len, T s.1 ∈ Icc (0 : ℝ) 1)
    (hmag : ∀ s, ∃ dom φ F sh D ψ G sg c,
      IsBirthChart (l := 0) p (memberOverPoint ν.M s) dom φ F sh ∧
      IsBirthChart (l := 0) p (memberOverPoint (reachedFamily r z).M s) D ψ G sg ∧
      IsMagnifiedOn p (Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
        c φ F ψ G)
    {W : ExtSimplex L.unop.len → ℝ}
    (hwidth : ∀ s, IsAxisWidth (reachedFamily r z).toPBordSimplex
      ((spanStart r hfoldStar hn).value z) ((spanEnd r hfoldStar hn).value z) (fun t ↦ ζ t.1)
      ((legVariation r hfoldStar hn hcharts).value z) s (W s))
    (hnear : ∀ s, Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) ⊆
      Icc (ζ s.1 - W s) (ζ s.1 + W s))
    (hrow : ∀ s : ExtSimplex L.unop.len, ∀ i, IsNarrowRow k n p i → ∀ j,
      let c := foldPoint (reachedFamily r z).toPBordSimplex (ζ s.1, s) i
      let R := (legRate r hfoldStar hn hcharts).value z s
      c + R * (((reachedFamily r z).I i).a j s - c) ≤ (J i).a j s ∧
        (J i).b j s ≤ c + R * (((reachedFamily r z).I i).b j s - c))
    (hother : ∀ s : ExtSimplex L.unop.len, ∀ i, i < axisDir k n → ¬ IsNarrowRow k n p i → ∀ j,
      ((reachedFamily r z).I i).a j s ≤ (J i).a j s ∧
        (J i).b j s ≤ ((reachedFamily r z).I i).b j s) :
    ChordKeepsBox ν J ζ T := by
  have hspan := fun s ↦ span_subset_foldSet r hfoldStar hn z s
  have hwide : ∀ s, Icc (ζ s.1 - W s) (ζ s.1 + W s) ⊆
      Icc ((spanStart r hfoldStar hn).value z s) ((spanEnd r hfoldStar hn).value z s) :=
    fun s ↦ Icc_subset_Icc (hwidth s).2.1.le (hwidth s).2.2.1.le
  refine chordKeepsBox_of_width hn hroom hT (hcharts z) hspan hwidth hnear (fun s Y hY ↦ ?_)
    fun s i hi hl ↦ ?_
  · obtain ⟨dom, φ, F, sh, D, ψ, G, sg, c, h, g, hm⟩ := hmag s
    obtain ⟨D', ψ', G', sg', g', hax, -⟩ := hroom.exists_chart s
    exact horizontal_foldPoint_eq_of_isMagnifiedOn hn h g hm hY
      ((mem_foldSet_iff hn g').2 (hax Y hY)) (hspan s (hwide s (hnear s hY)))
  · have hlt : i < axisDir k n := lt_of_le_of_ne (le_axisDir hl) hi
    exact legVariation_fit r hfoldStar hn hcharts z s
      (hwide s (show ζ s.1 ∈ _ from ⟨by linarith [(hwidth s).1], by linarith [(hwidth s).1]⟩)) hl
      ⟨fun hN ↦ ⟨((J i).lt 0 s).le.trans (hrow s i hN 0).2,
          (hrow s i hN (Fin.last _)).1.trans ((J i).lt (Fin.last _) s).le⟩,
        fun hN ↦ ⟨((J i).lt 0 s).le.trans (hother s i hlt hN 0).2,
          (hother s i hlt hN (Fin.last _)).1.trans ((J i).lt (Fin.last _) s).le⟩⟩

end TangleGeneral.Higher
