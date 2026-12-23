/-
Tests of the vertical framing of a link in a thickened surface.
-/
import Canon.Skein.VerticalFraming
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.CircleBandPair
import Canon.Lemmas.Skein.FlatBand
import Canon.Lemmas.Skein.TwicePuncturedDisc.Loops
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Tests of the vertical framing

* The framed link is the set of points at vertical distance at most `r` from the link
  (`coe_eq_of_isVerticalFramingOf`); it contains the link and has the same projection to the
  surface.
* A link with a vertical framing is a finite union of disjoint smooth simple closed curves which
  are nowhere vertical (`exists_immersed_of_isVerticalFramingOf`), and such a link, with heights
  separated where projections meet, has one (`exists_isVerticalFramingOf`).
* Two vertical framings of one link are isotopic (`isotopicB_of_isVerticalFramingOf`).
* Examples: round circles at any height, the vertical annulus over a simple closed curve, a
  figure-eight knot, whose projection has a double point.  The framing parallel to the surface of
  a system of annuli of the surface is isotopic to the vertical framing of their cores, without
  being one.
* Failures: a framed link inside a level of the thickened surface; the vertical annulus over a
  circle for the circle at another height, or for two circles at once.
-/

namespace Skein.VerticalFramingSanity

open scoped Manifold ContDiff
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

omit [TopologicalSpace F] in
/-- The set swept out by vertical bands of one length `r > 0`: the points on a vertical line
through a point of the curves, at distance at most `r` from it. -/
theorem bandSet_verticalBand_eq {n : ℕ} (γ : Fin n → ℝ → F) (h : Fin n → ℝ → ℝ) {r : ℝ}
    (hr : 0 < r) :
    bandSet (fun i => verticalBand (γ i) (h i) r) =
      {p | ∃ q ∈ ⋃ i, range fun t => (γ i t, h i t), q.1 = p.1 ∧ |p.2 - q.2| ≤ r} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨i, s, t, ht, hp⟩
    simp only [verticalBand_apply, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨(γ i s, h i s), mem_iUnion.2 ⟨i, s, rfl⟩, rfl, ?_⟩
    simp only [add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le ht
  · rintro ⟨q, hq, hx, hy⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hq
    simp only at hx hy
    refine ⟨i, s, (y - h i s) / r, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hr]
      exact (div_le_one hr).2 hy
    · simp only [verticalBand_apply, Prod.mk.injEq]
      refine ⟨hx, ?_⟩
      field_simp
      ring

/-- A framed link which is a link `K` with its vertical framing is the set of the points on a
vertical line through a point of `K`, at distance at most `r` from it, for some `r > 0`. -/
theorem coe_eq_of_isVerticalFramingOf {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {K : Set (F × ℝ)} (hL : L.IsVerticalFramingOf K) :
    ∃ r : ℝ, 0 < r ∧ (L : Set (F × ℝ)) = {p | ∃ q ∈ K, q.1 = p.1 ∧ |p.2 - q.2| ≤ r} := by
  obtain ⟨n, γ, h, r, hr, -, hc, rfl⟩ := hL
  exact ⟨r, hr, hc.trans (bandSet_verticalBand_eq γ h hr)⟩

/-- The link lies in the framed link which is this link with its vertical framing. -/
theorem subset_of_isVerticalFramingOf {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {K : Set (F × ℝ)} (hL : L.IsVerticalFramingOf K) : K ⊆ (L : Set (F × ℝ)) := by
  obtain ⟨r, hr, hc⟩ := coe_eq_of_isVerticalFramingOf hL
  intro q hq
  rw [hc]
  exact ⟨q, hq, rfl, by simpa using hr.le⟩

/-- A link and the framed link which is this link with its vertical framing have the same
projection to the surface: the framing adds nothing in the directions of the surface. -/
theorem image_fst_eq_of_isVerticalFramingOf {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {K : Set (F × ℝ)} (hL : L.IsVerticalFramingOf K) :
    Prod.fst '' (L : Set (F × ℝ)) = Prod.fst '' K := by
  refine Subset.antisymm ?_ (image_mono (subset_of_isVerticalFramingOf hL))
  obtain ⟨r, -, hc⟩ := coe_eq_of_isVerticalFramingOf hL
  rintro x ⟨p, hp, rfl⟩
  rw [hc] at hp
  obtain ⟨q, hq, hx, -⟩ := hp
  exact ⟨q, hq, hx⟩

/-- The empty link with its vertical framing is the empty framed link. -/
theorem isVerticalFramingOf_empty [IsManifold I ∞ F] [T2Space F] :
    (∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)).IsVerticalFramingOf ∅ := by
  refine ⟨0, fun i => i.elim0, fun i => i.elim0, 1, one_pos, ?_, ?_, ?_⟩
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  · ext x
    simp only [FramedLink.coe_empty, mem_empty_iff_false, false_iff]
    rintro ⟨i, -⟩
    exact i.elim0
  · simp

/-- Only the empty framed link is the empty link with its vertical framing. -/
theorem eq_empty_of_isVerticalFramingOf_empty [IsManifold I ∞ F] [T2Space F]
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : L.IsVerticalFramingOf ∅) : L = ∅ := by
  obtain ⟨r, -, hc⟩ := coe_eq_of_isVerticalFramingOf hL
  refine FramedLink.ext ?_
  rw [hc, FramedLink.coe_empty]
  ext p
  simp

/-- Shortening the vertical segments of a vertical framing is an isotopy of bands: the framed
link swept out by vertical bands of length `r` over some curves is joined by an isotopy of bands
to the set of points at vertical distance at most `r' ≤ r` from the curves. -/
theorem bandIsotopic_of_le {n : ℕ} {γ : Fin n → ℝ → F} {h : Fin n → ℝ → ℝ} {r r' : ℝ}
    (hr' : 0 < r') (hrr : r' ≤ r)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun i => verticalBand (γ i) (h i) r))
    {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = bandSet (fun i => verticalBand (γ i) (h i) r))
    (hL' : (L' : Set (F × ℝ)) =
      {p | ∃ q ∈ ⋃ i, range fun t => (γ i t, h i t), q.1 = p.1 ∧ |p.2 - q.2| ≤ r'}) :
    L.BandIsotopic L' := by
  have hr : 0 < r := hr'.trans_le hrr
  have hthin : thinBand (r' / r) (fun i => verticalBand (γ i) (h i) r) =
      fun i => verticalBand (γ i) (h i) r' := by
    funext i p
    rw [show p = (p.1, p.2) from rfl, thinBand_apply]
    simp only [verticalBand_apply, Prod.mk.injEq, true_and]
    field_simp
  refine FramedLink.bandIsotopic_thinBand hb (div_pos hr' hr) ((div_le_one hr).2 hrr) hL ?_
  rw [hthin, hL', bandSet_verticalBand_eq γ h hr']

/-- **The vertical framing is unique up to isotopy.**  Two framed links which are one link `K`
with its vertical framing are isotopic: they differ by the length of the vertical segments. -/
theorem isotopicB_of_isVerticalFramingOf {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {K : Set (F × ℝ)} (hL : L.IsVerticalFramingOf K) (hL' : L'.IsVerticalFramingOf K) :
    L.IsotopicB L' := by
  obtain ⟨n, γ, h, r, hr, hb, hc, hK⟩ := hL
  obtain ⟨n', γ', h', r', hr', hb', hc', hK'⟩ := hL'
  rcases le_total r' r with hle | hle
  · refine (bandIsotopic_of_le hr' hle hb hc ?_).isotopic
    rw [hc', bandSet_verticalBand_eq γ' h' hr', ← hK', hK]
  · refine Relation.EqvGen.symm _ _ (bandIsotopic_of_le hr hle hb' hc' ?_).isotopic
    rw [hc, bandSet_verticalBand_eq γ h hr, ← hK, hK']

/-- **A link with a vertical framing is nowhere vertical.**  If some framed link is the subset
`K` with its vertical framing, then `K` is a finite union of smooth closed curves
`t ↦ (γ i t, h i t)` of period `1`, pairwise disjoint and without double points, whose
projections `γ i` to the surface are immersions. -/
theorem exists_immersed_of_isVerticalFramingOf {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {K : Set (F × ℝ)} (hL : L.IsVerticalFramingOf K) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → F) (h : Fin n → ℝ → ℝ),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) ∧ (∀ i, ContDiff ℝ ∞ (h i)) ∧
      (∀ i, Function.Periodic (γ i) 1) ∧ (∀ i, Function.Periodic (h i) 1) ∧
      (∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0) ∧
      (∀ i j t t', (γ i t, h i t) = (γ j t', h j t') → i = j ∧ ∃ k : ℤ, t' = t + k) ∧
      K = ⋃ i, range fun t => (γ i t, h i t) := by
  obtain ⟨n, γ, h, r, hr, ⟨h1, h2, h3, h4, -⟩, -, hK⟩ := hL
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (t, (0 : ℝ)) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  have hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i) := fun i =>
    (contMDiff_fst.comp (h1 i)).comp hι
  have hh : ∀ i, ContDiff ℝ ∞ (h i) := fun i => by
    have e : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (Prod.snd ∘ verticalBand (γ i) (h i) r ∘ fun t : ℝ => (t, (0 : ℝ))) :=
      (contMDiff_snd.comp (h1 i)).comp hι
    have e' : (Prod.snd ∘ verticalBand (γ i) (h i) r ∘ fun t : ℝ => (t, (0 : ℝ))) = h i := by
      funext t
      simp
    rw [e'] at e
    exact contMDiff_iff_contDiff.1 e
  refine ⟨n, γ, h, hγ, hh, fun i t => ?_, fun i t => ?_, fun i t hzero => ?_,
    fun i j t t' he => ?_, hK⟩
  · exact congrArg Prod.fst (h2 i t 0)
  · simpa using congrArg Prod.snd (h2 i t 0)
  · have hinj := h3 i t 0 h0
    rw [mfderiv_verticalBand r ((hγ i).mdifferentiableAt (by simp))
      ((hh i).differentiable (by simp) _), hzero] at hinj
    have hv : ((1 : ℝ), -deriv (h i) t / r) = ((0 : ℝ), (0 : ℝ)) := by
      refine hinj ?_
      refine Prod.ext ?_ ?_
      · rfl
      · show deriv (h i) t * 1 + r * (-deriv (h i) t / r) = deriv (h i) t * 0 + r * 0
        field_simp
        ring
    exact one_ne_zero (congrArg Prod.fst hv)
  · obtain ⟨hij, -, hk⟩ := h4 i j t 0 t' 0 h0 h0 (by
      simp only [verticalBand_apply, mul_zero, add_zero]
      exact he)
    exact ⟨hij, hk⟩

/-- **Nowhere vertical links have a vertical framing.**  Let `t ↦ (γ i t, h i t)` be finitely
many smooth closed curves of period `1` in the interior of `F × ℝ` whose projections `γ i` to
the surface are immersions, and suppose that whenever two parameters give the same point of the
surface, either they are parameters of one curve differing by an integer or the heights there
differ by more than `2 * r`.  Then some framed link is the union of these curves with its
vertical framing. -/
theorem exists_isVerticalFramingOf [IsManifold I ∞ F] [T2Space F] {n : ℕ} {γ : Fin n → ℝ → F}
    {h : Fin n → ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (hγp : ∀ i, Function.Periodic (γ i) 1) (hhp : ∀ i, Function.Periodic (h i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hsep : ∀ i j t t', γ i t = γ j t' →
      (i = j ∧ ∃ k : ℤ, t' = t + k) ∨ r + r < |h i t - h j t'|)
    (hint : ∀ i t, I.IsInteriorPoint (γ i t)) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      L.IsVerticalFramingOf (⋃ i, range fun t => (γ i t, h i t)) := by
  have hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun i => verticalBand (γ i) (h i) r) :=
    isBandFamily_verticalBand (r := fun _ => r) (fun _ => hr) hγ hh hγp hhp himm hsep hint
  exact ⟨FramedLink.ofSet _ (bandSet fun i => verticalBand (γ i) (h i) r), n, γ, h, r, hr, hb,
    FramedLink.coe_ofSet_bandSet hb, rfl⟩

/-- **A framed link inside a level is not a vertical framing.**  A nonempty framed link all of
whose points have the same height is not a link with its vertical framing, for any link: a
vertical framing contains vertical segments. -/
theorem not_isVerticalFramingOf_of_level {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {c : ℝ}
    (hne : (L : Set (F × ℝ)).Nonempty) (hc : ∀ p ∈ (L : Set (F × ℝ)), p.2 = c)
    (K : Set (F × ℝ)) : ¬ L.IsVerticalFramingOf K := by
  rintro ⟨n, γ, h, r, hr, -, hL, -⟩
  obtain ⟨p, hp⟩ := hne
  rw [hL] at hp
  obtain ⟨i, s, -, -, -⟩ := hp
  have h1 : verticalBand (γ i) (h i) r (s, 1) ∈ (L : Set (F × ℝ)) := by
    rw [hL]
    exact ⟨i, s, 1, by simp, rfl⟩
  have h2 : verticalBand (γ i) (h i) r (s, -1) ∈ (L : Set (F × ℝ)) := by
    rw [hL]
    exact ⟨i, s, -1, by simp, rfl⟩
  have e1 := hc _ h1
  have e2 := hc _ h2
  simp only [verticalBand_apply] at e1 e2
  linarith

/-- **The framing parallel to the surface is isotopic to the vertical framing.**  Let `τ` be a
family of pairwise disjoint embedded annuli of the surface `F`, and `L` the framed link made of
these annuli at height `0`, the link of their cores with the framing parallel to the surface.
Then `L` is isotopic to the link of the cores `t ↦ τ i (t, 0)`, at height `0`, with its vertical
framing. -/
theorem exists_isVerticalFramingOf_isotopicB_flat [IsManifold I ∞ F] [T2Space F] {n : ℕ}
    {τ : Fin n → ℝ × ℝ → F}
    (hτ : IsBandFamily I τ) {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = bandSet τ ×ˢ {0}) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      L'.IsVerticalFramingOf ((⋃ i, range fun t : ℝ => τ i (t, 0)) ×ˢ {0}) ∧
        L.IsotopicB L' := by
  have htilt : (fun i => tilt (τ i) (Real.pi / 2)) =
      fun i => verticalBand (fun t => τ i (t, 0)) (fun _ => 0) 1 := by
    funext i p
    simp [tilt, verticalBand]
  have hb := isBandFamily_tilt hτ (Real.pi / 2)
  have hc := FramedLink.coe_ofSet_bandSet hb
  refine ⟨FramedLink.ofSet _ (bandSet fun i => tilt (τ i) (Real.pi / 2)),
    ⟨n, fun i t => τ i (t, 0), fun _ _ => 0, 1, one_pos, htilt ▸ hb, htilt ▸ hc, ?_⟩,
    (FramedLink.bandIsotopic_flat_vertical hτ hL
      (hc.trans (bandSet_tilt_pi_div_two τ))).isotopic⟩
  ext ⟨x, y⟩
  simp only [mem_prod, mem_iUnion, mem_range, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i, t, rfl⟩, rfl⟩
    exact ⟨i, t, rfl, rfl⟩
  · rintro ⟨i, t, rfl, rfl⟩
    exact ⟨⟨i, t, rfl⟩, rfl⟩

end General

/-! ### Examples in the thickened plane and in the thickened twice-punctured disc -/

section Examples

open CircleBand

/-- **Round circles.**  The round cylinder of radius `1` between the heights `c - 1` and `c + 1`
is a framed link of the thickened plane, and it is the unit circle at height `c` with its
vertical framing. -/
theorem exists_isVerticalFramingOf_circle (c : ℝ) :
    ∃ L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ),
      (L : Set (ℂ × ℝ)) = {z : ℂ | ‖z‖ = 1} ×ˢ Icc (c - 1) (c + 1) ∧
        L.IsVerticalFramingOf ({z : ℂ | ‖z‖ = 1} ×ˢ {c}) := by
  have hb : IsBandFamily (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => verticalBand curve (fun _ => c) 1) :=
    isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => curve) (m := fun _ => c)
      (r := fun _ => 1) (fun _ => one_pos) (fun _ => contMDiff_iff_contDiff.2 contDiff_curve)
      (fun _ => periodic_curve) (fun _ t => mfderiv_curve_ne_zero t)
      (fun _ t t' h => curve_eq_imp h) (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ t => BoundarylessManifold.isInteriorPoint)
  have hs : bandSet (fun _ : Fin 1 => verticalBand curve (fun _ => c) 1) =
      {z : ℂ | ‖z‖ = 1} ×ˢ Icc (c - 1) (c + 1) := by
    rw [bandSet_verticalBand_const_const (fun _ : Fin 1 => curve) c one_pos, iUnion_const,
      range_curve]
  refine ⟨FramedLink.ofSet _ (bandSet fun _ : Fin 1 => verticalBand curve (fun _ => c) 1),
    (FramedLink.coe_ofSet_bandSet hb).trans hs, 1, fun _ => curve, fun _ _ => c, 1, one_pos, hb,
    FramedLink.coe_ofSet_bandSet hb, ?_⟩
  rw [iUnion_const, ← range_curve]
  ext ⟨z, y⟩
  simp only [mem_prod, mem_range, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl, rfl⟩
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨⟨t, rfl⟩, rfl⟩

/-- **The vertical annulus over a simple closed curve.**  Let `γ` be a smooth simple closed
curve of period `1` in the interior of the surface `F`.  The vertical annulus over `γ` between
the heights `-1` and `1`, the framed link by which this library records the curve in the
thickened surface, is the curve at height `0` with its vertical framing. -/
theorem isVerticalFramingOf_prod_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*}
    [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (γ t)) :
    (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (range γ ×ˢ Icc (-1 : ℝ) 1)).IsVerticalFramingOf
      (range γ ×ˢ {0}) := by
  obtain ⟨hb, hc⟩ := isBandFamily_verticalBand_standard hγ hγp himm hinj hint
  refine ⟨1, fun _ => γ, fun _ _ => 0, 1, one_pos, hb, hc, ?_⟩
  rw [iUnion_const]
  ext ⟨x, y⟩
  simp only [mem_prod, mem_range, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl, rfl⟩
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨⟨t, rfl⟩, rfl⟩

/-- **Vertically framed knots over the twice-punctured disc.**  When the band
`verticalBand γ h (1 / 4)` is an embedded annulus, the framed link which it sweeps
out is the knot `t ↦ (γ t, h t)` with its vertical framing. -/
theorem isVerticalFramingOf_verticalKnot
    {γ : ℝ → TopologicalSpace.Opens.interior twicePuncturedDisc} {h : ℝ → ℝ}
    (hb : IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand γ h (1 / 4))
    {L : FramedLink (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      (TopologicalSpace.Opens.interior twicePuncturedDisc × ℝ)}
    (hL : (L : Set (TopologicalSpace.Opens.interior twicePuncturedDisc × ℝ)) =
      bandSet fun _ : Fin 1 => verticalBand γ h (1 / 4)) :
    L.IsVerticalFramingOf (range fun t => (γ t, h t)) :=
  ⟨1, fun _ => γ, fun _ => h, 1 / 4, by norm_num, hb, hL, by rw [iUnion_const]⟩

/-- **A knot whose projection has a double point.**  The figure-eight knot over the
twice-punctured disc, at the height `cos 2πt` over the point of parameter `t` of the
figure-eight curve, has a vertical framing, swept out by the band
`TwicePuncturedDisc.eightLoop`; its projection passes twice through the centre of the disc, at
the parameters `0` and `1 / 2`. -/
theorem exists_isVerticalFramingOf_eightLoop :
    ∃ L : FramedLink (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
        (TopologicalSpace.Opens.interior twicePuncturedDisc × ℝ),
      (L : Set (TopologicalSpace.Opens.interior twicePuncturedDisc × ℝ)) =
          bandSet (fun _ : Fin 1 => TwicePuncturedDisc.eightLoop) ∧
        L.IsVerticalFramingOf (range fun t =>
          (TwicePuncturedDisc.eightCurve t, Real.cos (TwicePuncturedDisc.angle t))) ∧
        TwicePuncturedDisc.eightCurve 0 = TwicePuncturedDisc.eightCurve (1 / 2) := by
  have hb := TwicePuncturedDisc.isBandFamily_eightLoop
  have hc := FramedLink.coe_ofSet_bandSet hb
  refine ⟨_, hc, isVerticalFramingOf_verticalKnot hb hc, ?_⟩
  have e : (2 : ℝ) * Real.pi * 2⁻¹ = Real.pi := by ring
  simp [TwicePuncturedDisc.eightCurve, TwicePuncturedDisc.angle, e]

/-- **The flat annulus.**  The flat round annulus `1 / 2 ≤ ‖z‖ ≤ 3 / 2` at height `0` is a framed
link of the thickened plane: the unit circle with the framing parallel to the plane.  It is not
a link with its vertical framing, for any link, but it is isotopic to the unit circle at height
`0` with its vertical framing. -/
theorem exists_flat_not_isVerticalFramingOf :
    ∃ L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ),
      (L : Set (ℂ × ℝ)) = {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2} ×ˢ {0} ∧
        (∀ K, ¬ L.IsVerticalFramingOf K) ∧
        ∃ L' : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ),
          L'.IsVerticalFramingOf ({z : ℂ | ‖z‖ = 1} ×ˢ {0}) ∧ L.IsotopicB L' := by
  have hb := isBandFamily_tilt isBandFamily_flat 0
  have hc : ((FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (bandSet fun i : Fin 1 => tilt ((fun _ : Fin 1 => flat) i) 0) :
        FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)) : Set (ℂ × ℝ)) =
      bandSet (fun _ : Fin 1 => flat) ×ˢ {0} :=
    (FramedLink.coe_ofSet_bandSet hb).trans (bandSet_tilt_zero _)
  refine ⟨_, hc.trans (by rw [bandSet_flat]), fun K => ?_, ?_⟩
  · refine not_isVerticalFramingOf_of_level (c := 0) ?_ (fun p hp => ?_) K
    · rw [hc, bandSet_flat]
      exact ⟨((1 : ℂ), 0), by norm_num, rfl⟩
    · rw [hc] at hp
      exact hp.2
  · obtain ⟨L', h1, h2⟩ := exists_isVerticalFramingOf_isotopicB_flat isBandFamily_flat hc
    refine ⟨L', ?_, h2⟩
    have e : (⋃ _ : Fin 1, range fun t : ℝ => flat (t, 0)) = {z : ℂ | ‖z‖ = 1} := by
      rw [iUnion_const, ← range_curve]
      exact congrArg range (funext flat_zero)
    rwa [e] at h1

/-- **The core is the middle of the band.**  The round cylinder of radius `1` between the heights
`-1` and `1` is not the unit circle at height `1` with its vertical framing: the link is the
centre line of its bands, not an edge. -/
theorem not_isVerticalFramingOf_circle_shift {L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)}
    (hL : (L : Set (ℂ × ℝ)) = {z : ℂ | ‖z‖ = 1} ×ˢ Icc (-1 : ℝ) 1) :
    ¬ L.IsVerticalFramingOf ({z : ℂ | ‖z‖ = 1} ×ˢ {1}) := by
  intro h
  obtain ⟨r, hr, hc⟩ := coe_eq_of_isVerticalFramingOf h
  have hp : ((1 : ℂ), (-1 : ℝ)) ∈ (L : Set (ℂ × ℝ)) := by
    rw [hL]
    exact ⟨by simp, by simp⟩
  rw [hc] at hp
  obtain ⟨q, hq, -, hq2⟩ := hp
  have hq' : q.2 = 1 := hq.2
  rw [hq'] at hq2
  have hr2 : (2 : ℝ) ≤ r := by
    have : |(-1 : ℝ) - 1| = 2 := by norm_num
    simpa [this] using hq2
  have hp' : ((1 : ℂ), (3 : ℝ)) ∈ (L : Set (ℂ × ℝ)) := by
    rw [hc]
    refine ⟨((1 : ℂ), 1), ⟨by simp, rfl⟩, rfl, ?_⟩
    have : |(3 : ℝ) - 1| = 2 := by norm_num
    simpa [this] using hr2
  rw [hL] at hp'
  have := hp'.2.2
  norm_num at this

/-- **The bands are disjoint.**  The round cylinder of radius `1` between the heights `-1` and
`1` is not the two unit circles at the heights `-1 / 2` and `1 / 2` with their vertical framing:
the two bands would share the circle at height `0`. -/
theorem not_isVerticalFramingOf_two_circles {L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)}
    (hL : (L : Set (ℂ × ℝ)) = {z : ℂ | ‖z‖ = 1} ×ˢ Icc (-1 : ℝ) 1) :
    ¬ L.IsVerticalFramingOf ({z : ℂ | ‖z‖ = 1} ×ˢ {-1 / 2, 1 / 2}) := by
  intro h
  obtain ⟨r, hr, hc⟩ := coe_eq_of_isVerticalFramingOf h
  obtain ⟨n, γ, g, r', hr', ⟨-, -, -, h4, -⟩, hb, hK⟩ := h
  have hK1 : ((1 : ℂ), (1 / 2 : ℝ)) ∈ ({z : ℂ | ‖z‖ = 1} ×ˢ {-1 / 2, 1 / 2} : Set (ℂ × ℝ)) :=
    ⟨by simp, by simp⟩
  have hK2 : ((1 : ℂ), (-1 / 2 : ℝ)) ∈ ({z : ℂ | ‖z‖ = 1} ×ˢ {-1 / 2, 1 / 2} : Set (ℂ × ℝ)) :=
    ⟨by simp, by simp⟩
  -- the length of the bands is `1 / 2`
  have hle : r' ≤ 1 / 2 := by
    rw [hK] at hK1
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hK1
    have hp : verticalBand (γ i) (g i) r' (s, 1) ∈ (L : Set (ℂ × ℝ)) := by
      rw [hb]
      exact ⟨i, s, 1, by simp, rfl⟩
    rw [hL] at hp
    have h2 := hp.2.2
    have e := congrArg Prod.snd hs
    simp only [verticalBand_apply] at h2 e
    linarith
  have hge : 1 / 2 ≤ r' := by
    have hp : ((1 : ℂ), (1 : ℝ)) ∈ (L : Set (ℂ × ℝ)) := by
      rw [hL]
      exact ⟨by simp, by simp⟩
    rw [hb] at hp
    obtain ⟨i, s, t, ht, hst⟩ := hp
    have hq : (γ i s, g i s) ∈ ({z : ℂ | ‖z‖ = 1} ×ˢ {-1 / 2, 1 / 2} : Set (ℂ × ℝ)) := by
      rw [hK]
      exact mem_iUnion.2 ⟨i, s, rfl⟩
    have e := congrArg Prod.snd hst
    simp only [verticalBand_apply] at e
    have ht' := abs_le.1 ht
    rcases hq.2 with hg | hg
    · have hg' : g i s = -1 / 2 := hg
      nlinarith
    · have hg' : g i s = 1 / 2 := hg
      nlinarith
  have hr'' : r' = 1 / 2 := le_antisymm hle hge
  -- the two bands meet at height `0`
  rw [hK] at hK1 hK2
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 hK1
  obtain ⟨j, s', hs'⟩ := mem_iUnion.1 hK2
  have e1 := congrArg Prod.fst hs
  have e2 := congrArg Prod.snd hs
  have e1' := congrArg Prod.fst hs'
  have e2' := congrArg Prod.snd hs'
  simp only at e1 e2 e1' e2'
  have hmeet : verticalBand (γ i) (g i) r' (s, -1) = verticalBand (γ j) (g j) r' (s', 1) := by
    simp only [verticalBand_apply, Prod.mk.injEq]
    refine ⟨e1.trans e1'.symm, ?_⟩
    rw [e2, e2', hr'']
    norm_num
  have := (h4 i j s (-1) s' 1 (by simp) (by simp) hmeet).2.1
  norm_num at this

end Examples

end Skein.VerticalFramingSanity
