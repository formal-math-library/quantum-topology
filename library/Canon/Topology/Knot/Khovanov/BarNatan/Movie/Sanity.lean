import Canon.Lemmas.BarNatan.MovieReparam
import Canon.Lemmas.BarNatan.MovingPoint
import Canon.Topology.Knot.Khovanov.BarNatan.DiscCobordism.Sanity
import Canon.Topology.Knot.Khovanov.BarNatan.Movie
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for the surface of a movie

The surface `movieTrace` that a movie, a finite stack of frames, sweeps out in `Y × [0, 1]`:
the empty movie gives the cylinder over its picture, a further frame is played in the second
half of the time while the movie before it is squeezed into the first half, every movie starts
at its first picture, and a movie of two frames plays the cylinder, the first frame and the
second frame in the times `[0, 1/4]`, `[1/4, 1/2]` and `[1/2, 1]`. One movie after another gives
the surface of the one and then that of the other.

The rescaling is harmless up to `IsotopicIn`: the movie of one frame is isotopic to the frame
(`BarNatan.isotopicIn_movieTrace_nil_cons`), stacking a frame respects isotopy of the movie
before it, and so two frames are isotopic to one played after the other in the two halves of
the time. A point moving along the line is a movie in point: its surface shows `0` in the first
half, ends at `1`, differs from that of its frame and is isotopic to it.

If the frames are cobordisms between tangle diagrams, so is the surface of the movie, and that of
a single frame between link diagrams is isotopic to the frame. The movie in which a circle is
capped off shows a circle, then a point and then nothing.

`IsotopicIn` is an equivalence relation, leaves alone what lies off its region, slides a surface
anywhere in the whole space, turns the inner part of a bounded disc while it fixes everything
outside, does not move a point out of a region, and does not straighten a corner.
-/

namespace BarNatan

section MovieTrace

open Set

variable {V : Type*} [Quiver V] {Y : Type*} (A : V → Set Y)
  (S : ∀ {a b : V}, (a ⟶ b) → Set (Y × ℝ))

/-- The surface of the empty movie at `a` is the cylinder `A a × [0, 1]`: at every time of
`[0, 1]` its level is the picture `A a`, and it has no point at any other time. -/
theorem mem_movieTrace_nil_iff (a : V) (y : Y) (t : ℝ) :
    (y, t) ∈ movieTrace A S (Quiver.Path.nil : Quiver.Path a a) ↔
      y ∈ A a ∧ 0 ≤ t ∧ t ≤ 1 :=
  Iff.rfl

/-- A further frame `e` is played in the second half of the time and the movie before it in the
first half: the level at time `t` of the longer movie is the level at time `2 t` of the movie
before, together with the level at time `2 t - 1` of the frame. -/
theorem mem_movieTrace_cons_iff {a b c : V} (p : Quiver.Path a b) (e : b ⟶ c) (y : Y) (t : ℝ) :
    (y, t) ∈ movieTrace A S (p.cons e) ↔
      (y, 2 * t) ∈ movieTrace A S p ∨ (y, 2 * t - 1) ∈ S e := by
  change (y, t) ∈ (fun q : Y × ℝ => (q.1, q.2 / 2)) '' movieTrace A S p ∪
    (fun q : Y × ℝ => (q.1, (q.2 + 1) / 2)) '' S e ↔ _
  constructor
  · rintro (⟨⟨y', s⟩, h, heq⟩ | ⟨⟨y', s⟩, h, heq⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact Or.inl (by simpa [mul_div_cancel₀] using h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact Or.inr (by
        have : 2 * ((s + 1) / 2) - 1 = s := by ring
        simpa [this] using h)
  · rintro (h | h)
    · exact Or.inl ⟨(y, 2 * t), h, by simp⟩
    · exact Or.inr ⟨(y, 2 * t - 1), h, by simp⟩

/-- If every frame lies in the times `[0, 1]`, so does the surface of every movie. -/
theorem movieTrace_subset (hS : ∀ {a b : V} (e : a ⟶ b), S e ⊆ {q | 0 ≤ q.2 ∧ q.2 ≤ 1})
    {a b : V} (p : Quiver.Path a b) : movieTrace A S p ⊆ {q | 0 ≤ q.2 ∧ q.2 ≤ 1} := by
  induction p with
  | nil => exact fun q hq => hq.2
  | cons p e ih =>
    rintro ⟨y, t⟩ hq
    rcases (mem_movieTrace_cons_iff A S p e y t).1 hq with h | h
    · have := ih h
      simp only [mem_ofPred_eq] at this ⊢
      constructor <;> linarith [this.1, this.2]
    · have := hS e h
      simp only [mem_ofPred_eq] at this ⊢
      constructor <;> linarith [this.1, this.2]

/-- Every movie starts at its first picture: if the frames lie in the times `[0, 1]`, the level
at time `0` of the surface of a movie from `a` is `A a`. -/
theorem movieTrace_level_zero (hS : ∀ {a b : V} (e : a ⟶ b), S e ⊆ {q | 0 ≤ q.2 ∧ q.2 ≤ 1})
    {a b : V} (p : Quiver.Path a b) (y : Y) : (y, (0 : ℝ)) ∈ movieTrace A S p ↔ y ∈ A a := by
  induction p with
  | nil => simp [mem_movieTrace_nil_iff]
  | cons p e ih =>
    rw [mem_movieTrace_cons_iff, mul_zero, ih]
    refine ⟨fun h => h.elim id fun h => ?_, Or.inl⟩
    have := (hS e h).1
    norm_num at this

/-- Every movie with a last frame ends as its last frame does: if the frames lie in the times
`[0, 1]`, the level at time `1` of the surface of a movie is that of its last frame. -/
theorem movieTrace_cons_level_one
    (hS : ∀ {a b : V} (e : a ⟶ b), S e ⊆ {q | 0 ≤ q.2 ∧ q.2 ≤ 1}) {a b c : V}
    (p : Quiver.Path a b) (e : b ⟶ c) (y : Y) :
    (y, (1 : ℝ)) ∈ movieTrace A S (p.cons e) ↔ (y, (1 : ℝ)) ∈ S e := by
  rw [mem_movieTrace_cons_iff]
  norm_num
  intro h
  have := (movieTrace_subset A S hS p h).2
  norm_num at this

/-- A movie of two frames `e₁`, `e₂` plays the cylinder over the first picture in the times
`[0, 1/4]`, the frame `e₁` in `[1/4, 1/2]` and the frame `e₂` in `[1/2, 1]`. -/
theorem mem_movieTrace_two_iff {a b c : V} (e₁ : a ⟶ b) (e₂ : b ⟶ c) (y : Y) (t : ℝ) :
    (y, t) ∈ movieTrace A S ((Quiver.Path.nil.cons e₁).cons e₂) ↔
      (y ∈ A a ∧ 0 ≤ t ∧ t ≤ 1 / 4) ∨ (y, 4 * t - 1) ∈ S e₁ ∨ (y, 2 * t - 1) ∈ S e₂ := by
  rw [mem_movieTrace_cons_iff, mem_movieTrace_cons_iff, mem_movieTrace_nil_iff, or_assoc]
  have h1 : 2 * (2 * t) - 1 = 4 * t - 1 := by ring
  rw [h1]
  refine or_congr (and_congr_right fun _ => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩) Iff.rfl <;>
    linarith [h.1, h.2]

/-- The movie `p` followed by the movie `q` begins with `p`: what `q` leaves to its first picture,
the time up to `1 / 2 ^ n` if it has `n` frames, is given to the whole of `p`. -/
theorem mem_movieTrace_comp_iff_of_lt
    (hS : ∀ {a b : V} (e : a ⟶ b), S e ⊆ {q | 0 ≤ q.2 ∧ q.2 ≤ 1}) {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path b c) (y : Y) {t : ℝ} (ht : t < 1 / 2 ^ q.length) :
    (y, t) ∈ movieTrace A S (p.comp q) ↔ (y, 2 ^ q.length * t) ∈ movieTrace A S p := by
  induction q generalizing t with
  | nil => simp
  | cons q e ih =>
    have h1 : 2 * t < 1 / 2 ^ q.length := by
      rw [Quiver.Path.length_cons, pow_succ, lt_div_iff₀ (by positivity)] at ht
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have h2 : (1 : ℝ) / 2 ^ q.length ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
    rw [Quiver.Path.comp_cons, mem_movieTrace_cons_iff, ih h1, Quiver.Path.length_cons, pow_succ,
      mul_assoc]
    exact or_iff_left fun h => by linarith [(hS e h).1]

/-- The movie `p` followed by the movie `q` goes on as `q` does, once the first picture of `q` is
over. -/
theorem mem_movieTrace_comp_iff_of_gt
    (hS : ∀ {a b : V} (e : a ⟶ b), S e ⊆ {q | 0 ≤ q.2 ∧ q.2 ≤ 1}) {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path b c) (y : Y) {t : ℝ} (ht : 1 / 2 ^ q.length < t) :
    (y, t) ∈ movieTrace A S (p.comp q) ↔ (y, t) ∈ movieTrace A S q := by
  induction q generalizing t with
  | nil =>
    have h1 : 1 < t := by simpa using ht
    exact ⟨fun h => absurd (movieTrace_subset A S hS p h).2 h1.not_ge,
      fun h => absurd h.2.2 h1.not_ge⟩
  | cons q e ih =>
    have h1 : 1 / 2 ^ q.length < 2 * t := by
      rw [Quiver.Path.length_cons, pow_succ, div_lt_iff₀ (by positivity)] at ht
      rw [div_lt_iff₀ (by positivity)]
      linarith
    rw [Quiver.Path.comp_cons, mem_movieTrace_cons_iff, mem_movieTrace_cons_iff, ih h1]

end MovieTrace

section IsotopicIn

open Set
open scoped ContDiff

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U S S' S'' : Set (Y × ℝ)}

theorem isotopicIn_refl (U S : Set (Y × ℝ)) : IsotopicIn U S S :=
  ⟨Prod.snd, Prod.snd, contDiff_snd, contDiff_snd, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl,
    fun _ _ _ => rfl, image_id S⟩

theorem isotopicIn_symm (h : IsotopicIn U S S') : IsotopicIn U S' S := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, hfix, himg⟩ := h
  refine ⟨Ψ, Φ, hΨ, hΦ, fun s x => (hinv s x).symm, fun x => ?_, fun s x hx => ?_, ?_⟩
  · simpa only [h0] using (hinv 0 x).1
  · simpa only [hfix s x hx] using (hinv s x).1
  · rw [← himg, image_image]
    simp only [(hinv 1 _).1, image_id']

theorem isotopicIn_trans (h : IsotopicIn U S S') (h' : IsotopicIn U S' S'') :
    IsotopicIn U S S'' := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, hfix, himg⟩ := h
  obtain ⟨Φ', Ψ', hΦ', hΨ', hinv', h0', hfix', himg'⟩ := h'
  refine ⟨fun p => Φ' (p.1, Φ p), fun p => Ψ (p.1, Ψ' p), hΦ'.comp (contDiff_fst.prodMk hΦ),
    hΨ.comp (contDiff_fst.prodMk hΨ'), fun s x => ⟨?_, ?_⟩, fun x => ?_, fun s x hx => ?_, ?_⟩
  · simp only [(hinv' s _).1, (hinv s x).1]
  · simp only [(hinv s _).2, (hinv' s x).2]
  · simp only [h0, h0']
  · simp only [hfix s x hx, hfix' s x hx]
  · rw [← himg', ← himg, image_image]

/-- In the whole space a surface can be slid by any vector. -/
theorem isotopicIn_univ_translate (S : Set (Y × ℝ)) (v : Y × ℝ) :
    IsotopicIn univ S ((fun x => x + v) '' S) := by
  refine ⟨fun p => p.2 + p.1 • v, fun p => p.2 - p.1 • v,
    contDiff_snd.add (contDiff_fst.smul contDiff_const),
    contDiff_snd.sub (contDiff_fst.smul contDiff_const), fun s x => ⟨?_, ?_⟩, fun x => ?_,
    fun s x hx => (hx (mem_univ x)).elim, ?_⟩ <;> simp

/-- An isotopy with nowhere to move is trivial. -/
theorem isotopicIn_empty_iff : IsotopicIn (∅ : Set (Y × ℝ)) S S' ↔ S = S' := by
  refine ⟨?_, fun h => h ▸ isotopicIn_refl _ S⟩
  rintro ⟨Φ, Ψ, -, -, -, -, hfix, himg⟩
  rw [← himg]
  simp only [hfix 1 _ (notMem_empty _), image_id']

/-- An isotopy in `U` does not change a surface off `U`: boundary curves off `U` are kept. -/
theorem isotopicIn_diff_eq (h : IsotopicIn U S S') : S \ U = S' \ U := by
  obtain ⟨Φ, Ψ, -, -, hinv, -, hfix, himg⟩ := h
  ext x
  refine ⟨fun ⟨hx, hU⟩ => ⟨himg ▸ ⟨x, hx, hfix 1 x hU⟩, hU⟩, fun ⟨hx, hU⟩ => ⟨?_, hU⟩⟩
  rw [← himg] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  have : y = x := by
    rw [← (hinv 1 y).1, ← (hinv 1 x).1]
    simp only at hyx
    rw [hyx, hfix 1 x hU]
  exact this ▸ hy

/-- The angle of a turn of the plane that is `π / 2` on the disc of radius `1 / √2` and `0` outside
the unit disc. -/
noncomputable def bumpAngle (x : ℝ × ℝ) : ℝ :=
  Real.pi / 2 * Real.smoothTransition (2 * (1 - (x.1 ^ 2 + x.2 ^ 2)))

/-- The turn of the plane by `θ` times the bump angle. -/
noncomputable def bumpTurn (p : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (Real.cos (p.1 * bumpAngle p.2) * p.2.1 - Real.sin (p.1 * bumpAngle p.2) * p.2.2,
    Real.sin (p.1 * bumpAngle p.2) * p.2.1 + Real.cos (p.1 * bumpAngle p.2) * p.2.2)

theorem contDiff_bumpTurn : ContDiff ℝ ∞ bumpTurn := by
  have h : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => p.1 * bumpAngle p.2 := by
    unfold bumpAngle
    exact contDiff_fst.mul (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (by fun_prop)))
  unfold bumpTurn
  exact ((h.cos.mul (by fun_prop)).sub (h.sin.mul (by fun_prop))).prodMk
    ((h.sin.mul (by fun_prop)).add (h.cos.mul (by fun_prop)))

theorem bumpAngle_bumpTurn (s : ℝ) (x : ℝ × ℝ) : bumpAngle (bumpTurn (s, x)) = bumpAngle x := by
  have h : (bumpTurn (s, x)).1 ^ 2 + (bumpTurn (s, x)).2 ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
    simp only [bumpTurn]
    linear_combination (x.1 ^ 2 + x.2 ^ 2) * Real.sin_sq_add_cos_sq (s * bumpAngle x)
  rw [bumpAngle, h, bumpAngle]

theorem bumpTurn_neg (s : ℝ) (x : ℝ × ℝ) : bumpTurn (-s, bumpTurn (s, x)) = x := by
  have h := bumpAngle_bumpTurn s x
  simp only [bumpTurn] at h ⊢
  rw [h, neg_mul, Real.sin_neg, Real.cos_neg]
  refine Prod.ext ?_ ?_
  · linear_combination x.1 * Real.sin_sq_add_cos_sq (s * bumpAngle x)
  · linear_combination x.2 * Real.sin_sq_add_cos_sq (s * bumpAngle x)

/-- Within the open unit disc, fixing every point outside it, the horizontal segment of half length
`1 / 2` through the centre is carried onto the vertical one, so its end moves. -/
theorem isotopicIn_disc_segment :
    IsotopicIn {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 < 1} {x | x.2 = 0 ∧ |x.1| ≤ 1 / 2}
      {x | x.1 = 0 ∧ |x.2| ≤ 1 / 2} := by
  refine ⟨bumpTurn, fun p => bumpTurn (-p.1, p.2), contDiff_bumpTurn,
    contDiff_bumpTurn.comp (contDiff_fst.neg.prodMk contDiff_snd),
    fun s x => ⟨bumpTurn_neg s x, by simpa using bumpTurn_neg (-s) x⟩,
    fun x => by simp [bumpTurn], fun s x hx => ?_, ?_⟩
  · have hx' : 1 ≤ x.1 ^ 2 + x.2 ^ 2 := not_lt.1 hx
    have h0 : bumpAngle x = 0 := by
      rw [bumpAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    simp [bumpTurn, h0]
  · have key : ∀ u : ℝ, |u| ≤ 1 / 2 → bumpTurn (1, (u, 0)) = (0, u) := fun u hu => by
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.1 hu]
      have h1 : bumpAngle (u, 0) = Real.pi / 2 := by
        rw [bumpAngle, Real.smoothTransition.one_of_one_le (by norm_num; linarith), mul_one]
      simp [bumpTurn, h1]
    ext ⟨a, b⟩
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hv, hu⟩, huv⟩
      obtain rfl : v = 0 := hv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((key u hu).symm.trans huv)
      exact ⟨rfl, hu⟩
    · rintro ⟨ha, hb⟩
      obtain rfl : a = 0 := ha
      exact ⟨(b, 0), ⟨rfl, hb⟩, key b hb⟩

/-- An isotopy fixed off the disc moves no point out of it: the two points `(1/2, 0)` and `(2, 0)`
are isotopic in the plane but not in the disc. -/
theorem not_isotopicIn_disc_point :
    IsotopicIn univ {((1 / 2 : ℝ), (0 : ℝ))} {((2 : ℝ), (0 : ℝ))} ∧
      ¬ IsotopicIn {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 < 1} {((1 / 2 : ℝ), (0 : ℝ))} {(2, 0)} := by
  constructor
  · have := isotopicIn_univ_translate {((1 / 2 : ℝ), (0 : ℝ))} ((3 / 2 : ℝ), (0 : ℝ))
    rw [image_singleton, Prod.mk_add_mk] at this
    norm_num at this
    exact this
  · intro h
    have hmem : ((2 : ℝ), (0 : ℝ)) ∈ ({((2 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) \
        {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 < 1} := ⟨rfl, fun hlt => by norm_num at hlt⟩
    rw [← isotopicIn_diff_eq h] at hmem
    norm_num at hmem

/-- Isotopies are smooth: a line is not isotopic to a line with a corner, though a continuous
family of homeomorphisms carries one onto the other. -/
theorem not_isotopicIn_line_corner :
    ¬ IsotopicIn (Y := ℝ) univ {p : ℝ × ℝ | p.2 = 0} {p | p.2 = |p.1|} := by
  rintro ⟨Φ, Ψ, hΦ, hΨ, hinv, -, -, himg⟩
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | p.2 = |p.1|} := by simp
  rw [← himg] at hmem
  obtain ⟨⟨u₀, v₀⟩, hv₀, hu₀⟩ := hmem
  obtain rfl : v₀ = 0 := hv₀
  set c : ℝ → ℝ × ℝ := fun u => Φ (1, (u, 0)) with hc
  have hcd : DifferentiableAt ℝ c u₀ := by
    have : ContDiff ℝ ∞ c := hΦ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
    exact this.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero) u₀
  have habs : ∀ u, (c u).2 = |(c u).1| := fun u => by
    have : c u ∈ {p : ℝ × ℝ | p.2 = |p.1|} := himg ▸ ⟨(u, 0), rfl, rfl⟩
    exact this
  have ha0 : (c u₀).1 = 0 := congrArg Prod.fst hu₀
  have hfst : HasDerivAt (fun u => (c u).1) (deriv c u₀).1 u₀ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u₀ hcd.hasDerivAt
  have hsnd : HasDerivAt (fun u => (c u).2) (deriv c u₀).2 u₀ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u₀ hcd.hasDerivAt
  have hmin : IsLocalMin (fun u => (c u).2) u₀ := Filter.Eventually.of_forall fun u => by
    simp only [habs, ha0, abs_zero]
    exact abs_nonneg _
  have hsnd0 : (deriv c u₀).2 = 0 := IsLocalMin.hasDerivAt_eq_zero hmin hsnd
  have hfst0 : (deriv c u₀).1 = 0 := by
    rw [hsnd0] at hsnd
    have h1 := hsnd
    simp only [habs, hasDerivAt_iff_isLittleO, ha0, abs_zero, sub_zero, smul_zero] at h1
    have h2 : HasDerivAt (fun u => (c u).1) 0 u₀ := by
      rw [hasDerivAt_iff_isLittleO]
      simp only [ha0, sub_zero, smul_zero]
      exact Asymptotics.isLittleO_abs_left.1 h1
    exact hfst.unique h2
  have hcomp : HasDerivAt (fun u => (Ψ (1, c u)).1) 0 u₀ := by
    have hF : DifferentiableAt ℝ (fun x : ℝ × ℝ => (Ψ (1, x)).1) (c u₀) :=
      ((contDiff_fst.comp (hΨ.comp (contDiff_const.prodMk contDiff_id))).differentiable
        (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) (c u₀)
    have hc0 : HasDerivAt c 0 u₀ := by
      have := hcd.hasDerivAt
      rwa [show deriv c u₀ = 0 from Prod.ext hfst0 hsnd0] at this
    have := hF.hasFDerivAt.comp_hasDerivAt u₀ hc0
    rw [map_zero] at this
    exact this
  have hid : (fun u => (Ψ (1, c u)).1) = fun u => u :=
    funext fun u => by simp only [hc, (hinv 1 (u, 0)).1]
  rw [hid] at hcomp
  exact one_ne_zero ((hasDerivAt_id u₀).unique hcomp)

end IsotopicIn

section Rescaling

open Set
open scoped ContDiff

variable {V : Type*} [Quiver V] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (A : V → Set Y) (S : ∀ {a b : V}, (a ⟶ b) → Set (Y × ℝ))

/-- Squeezing an isotopy within `W × (0, 1)` into the first half of the time keeps anything in
the second half. -/
theorem isotopicIn_first_half {W : Set Y} {T T' R : Set (Y × ℝ)}
    (h : IsotopicIn (W ×ˢ Ioo 0 1) T T') (hR : R ⊆ {q | 0 ≤ q.2}) :
    IsotopicIn (W ×ˢ Ioo 0 1)
      ((fun p => (p.1, p.2 / 2)) '' T ∪ (fun p => (p.1, (p.2 + 1) / 2)) '' R)
      ((fun p => (p.1, p.2 / 2)) '' T' ∪ (fun p => (p.1, (p.2 + 1) / 2)) '' R) := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, hfix, himg⟩ := h
  refine ⟨fun x => ((Φ (x.1, (x.2.1, 2 * x.2.2))).1, (Φ (x.1, (x.2.1, 2 * x.2.2))).2 / 2),
    fun x => ((Ψ (x.1, (x.2.1, 2 * x.2.2))).1, (Ψ (x.1, (x.2.1, 2 * x.2.2))).2 / 2),
    ?_, ?_, fun s x => ⟨?_, ?_⟩, fun x => ?_, fun s x hx => ?_, ?_⟩
  · have := hΦ.comp (contDiff_fst.prodMk
      (contDiff_snd.fst.prodMk (contDiff_const (c := (2 : ℝ)).mul contDiff_snd.snd)))
    exact this.fst.prodMk (this.snd.div_const 2)
  · have := hΨ.comp (contDiff_fst.prodMk
      (contDiff_snd.fst.prodMk (contDiff_const (c := (2 : ℝ)).mul contDiff_snd.snd)))
    exact this.fst.prodMk (this.snd.div_const 2)
  · simp [mul_div_cancel₀, (hinv s (x.1, 2 * x.2)).1]
  · simp [mul_div_cancel₀, (hinv s (x.1, 2 * x.2)).2]
  · simp [h0]
  · have : (x.1, 2 * x.2) ∉ W ×ˢ Ioo (0 : ℝ) 1 := fun h =>
      hx ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
    simp [hfix s _ this]
  · rw [image_union, image_image, image_image, ← himg, image_image]
    congr 1
    · simp [mul_div_cancel₀]
    · refine image_congr fun q hq => ?_
      have : (q.1, 2 * ((q.2 + 1) / 2)) ∉ W ×ˢ Ioo (0 : ℝ) 1 := fun h => by
        have h0q : 0 ≤ q.2 := hR hq
        have := h.2.2
        linarith
      simp [hfix 1 _ this]

/-- Stacking a frame respects isotopy of the movie before it. -/
theorem isotopicIn_movieTrace_cons_congr {a b c : V} {W : Set Y} (p p' : Quiver.Path a b)
    (e : b ⟶ c) (he : S e ⊆ {q | 0 ≤ q.2})
    (h : IsotopicIn (W ×ˢ Ioo 0 1) (movieTrace A S p) (movieTrace A S p')) :
    IsotopicIn (W ×ˢ Ioo 0 1) (movieTrace A S (p.cons e)) (movieTrace A S (p'.cons e)) :=
  isotopicIn_first_half h he

/-- The two-frame movie is isotopic to its frames played one after the other in the halves of
the time: the cylinder put in front by the rule does not matter. -/
theorem isotopicIn_movieTrace_two {a b c : V} (e : a ⟶ b) (f : b ⟶ c) {δ : ℝ} (hδ : 0 < δ)
    (hS : ∀ y t, (y, t) ∈ S e → t ∈ Icc (0 : ℝ) 1) (hf : S f ⊆ {q | 0 ≤ q.2})
    (hbot : ∀ y, ∀ t ∈ Icc (0 : ℝ) δ, (y, t) ∈ S e ↔ y ∈ A a)
    (htop : ∀ y, ∀ t ∈ Icc (1 - δ) 1, (y, t) ∈ S e ↔ (y, (1 : ℝ)) ∈ S e)
    {W : Set Y} {χ : Y → ℝ} (hχ : ContDiff ℝ ∞ χ) (hW : ∀ y ∉ W, χ y = 0)
    (hwall : ∀ y, χ y ≠ 1 → ∀ t ∈ Icc (0 : ℝ) 1, (y, t) ∈ S e ↔ y ∈ A a) :
    IsotopicIn (W ×ˢ Ioo 0 1)
      ((fun p => (p.1, p.2 / 2)) '' S e ∪ (fun p => (p.1, (p.2 + 1) / 2)) '' S f)
      (movieTrace A S ((Quiver.Path.nil.cons e).cons f)) :=
  isotopicIn_first_half
    (isotopicIn_movieTrace_nil_cons A S e hδ hS hbot htop hχ hW hwall) hf

end Rescaling

section MovingPoint

open Set
open scoped ContDiff

/-- At the time `1/4` the moving point is still at `0`, and only there. -/
theorem mem_pointMovie_quarter_iff (y : ℝ) :
    (y, (1 / 4 : ℝ)) ∈ movieTrace pointPicture pointFrame pointMovie ↔ y = 0 := by
  rw [pointMovie, mem_movieTrace_cons_iff, mem_movieTrace_nil_iff]
  norm_num [pointPicture, pointFrame, pointAt]

/-- At the time `1` it is at `1`, and only there. -/
theorem mem_pointMovie_one_iff (y : ℝ) :
    (y, (1 : ℝ)) ∈ movieTrace pointPicture pointFrame pointMovie ↔ y = 1 := by
  rw [pointMovie, mem_movieTrace_cons_iff, mem_movieTrace_nil_iff]
  norm_num [pointPicture, pointFrame, pointAt, Real.smoothTransition.one_of_one_le]

/-- The movie is not the frame as a set, but it is isotopic to it with both ends held fixed. -/
theorem pointMovie_ne_and_isotopicIn :
    movieTrace pointPicture pointFrame pointMovie ≠
        pointFrame (CategoryTheory.homOfLE (Bool.false_le true)) ∧
      IsotopicIn ((univ : Set ℝ) ×ˢ Ioo 0 1)
        (pointFrame (CategoryTheory.homOfLE (Bool.false_le true)))
        (movieTrace pointPicture pointFrame pointMovie) := by
  refine ⟨fun h => ?_, isotopicIn_movieTrace_nil_cons pointPicture pointFrame _
    (δ := 1 / 3) (by norm_num) (fun y t ht => ht.2) (fun y t ht => ?_) (fun y t ht => ?_)
    (χ := fun _ => 1) contDiff_const (fun y hy => absurd (mem_univ y) hy)
    fun y hy => absurd rfl hy⟩
  · have hz : Real.smoothTransition (3 * (2 / 3) - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    have hm : ((1 : ℝ), (2 / 3 : ℝ)) ∈ pointFrame
        (CategoryTheory.homOfLE (Bool.false_le true)) := by
      refine ⟨?_, by norm_num, by norm_num⟩
      simp only [hz]
      norm_num [pointAt]
    rw [← h, pointMovie, mem_movieTrace_cons_iff, mem_movieTrace_nil_iff] at hm
    norm_num [pointPicture, pointFrame, pointAt] at hm
  · have hz : Real.smoothTransition (3 * t - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])
    simp [pointPicture, pointFrame, hz, ht.1, show t ≤ 1 by linarith [ht.2]]
  · have hz : Real.smoothTransition (3 * t - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [ht.1])
    have hz1 : Real.smoothTransition (3 - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp [pointFrame, hz, hz1, ht.2, show 0 ≤ t by linarith [ht.1]]

end MovingPoint

section Cobordism

open Set DiscCobordismSanity

variable {V : Type*} [Quiver V] {B : Set ℂ} (A : V → DiscTangle B)
  (S : ∀ {a b : V}, (a ⟶ b) → TangleCobordism B (A a) (A b))

/-- A movie whose frames are cobordisms between tangle diagrams sweeps out a cobordism from its
first diagram to its last. -/
theorem exists_carrier_eq_movieTrace {a b : V} (p : Quiver.Path a b) :
    ∃ C : TangleCobordism B (A a) (A b),
      C.carrier = movieTrace (fun a => (A a).1) (fun e => (S e).carrier) p := by
  induction p with
  | nil => exact ⟨cylinder (A a).2, rfl⟩
  | cons p e ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨stack C (S e), Set.ext fun x => Iff.symm ?_⟩
    rw [← Prod.mk.eta (p := x), mem_movieTrace_cons_iff, ← hC]
    rfl

/-- A cobordism between link diagrams is isotopic to the surface of the movie that has it as its
only frame, by an isotopy that fixes the boundary of the solid cylinder. -/
theorem isotopicIn_movieTrace_link (A : V → DiscTangle ∅)
    (S : ∀ {a b : V}, (a ⟶ b) → TangleCobordism ∅ (A a) (A b)) {a b : V} (e : a ⟶ b) :
    IsotopicIn ({x : ℂ × ℝ | ‖x.1‖ < 1} ×ˢ Ioo 0 1) (S e).carrier
      (movieTrace (fun a => (A a).1) (fun e => (S e).carrier) (Quiver.Path.nil.cons e)) := by
  obtain ⟨δ, hδ, h⟩ := mem_carrier_iff_of_collar (S e)
  -- the surface stays away from the side
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ p ∈ (S e).carrier, ‖p.1.1‖ ≤ r := by
    rcases (S e).carrier.eq_empty_or_nonempty with h0 | hne
    · exact ⟨0, le_rfl, one_pos, by simp [h0]⟩
    · obtain ⟨q, hq, hmax⟩ := (S e).isCompact.exists_isMaxOn hne
        (f := fun p : (ℂ × ℝ) × ℝ => ‖p.1.1‖) (by fun_prop)
      refine ⟨‖q.1.1‖, norm_nonneg _, (carrier_subset (S e) hq).1.lt_of_ne fun h1 => ?_, hmax⟩
      exact ((S e).side.subset ⟨hq, h1⟩).1
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hone : ∀ y : ℂ × ℝ, Real.smoothTransition ((1 - ‖y.1‖ ^ 2) / (1 - r ^ 2)) ≠ 1 →
      r < ‖y.1‖ := fun y hy => by
    by_contra hle
    refine hy (Real.smoothTransition.one_of_one_le ((one_le_div hr2).2 ?_))
    nlinarith [norm_nonneg y.1, not_lt.1 hle]
  have hA : ∀ y : ℂ × ℝ, y ∈ (A a).1 → (y, (0 : ℝ)) ∈ (S e).carrier := fun y hy =>
    ((h y 0).1 ⟨le_rfl, hδ.le⟩).2 hy
  refine isotopicIn_movieTrace_nil_cons (fun a => (A a).1) (fun e => (S e).carrier) e hδ
    (fun y t hy => (carrier_subset _ hy).2) (fun y t ht => (h y t).1 ht)
    (fun y t ht => ((h y t).2 ht).trans ((h y 1).2 ⟨by linarith, le_rfl⟩).symm)
    (χ := fun y => Real.smoothTransition ((1 - ‖y.1‖ ^ 2) / (1 - r ^ 2)))
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_fst.norm_sq ℝ)).div_const _)) (fun y hy => ?_)
    fun y hy t _ => ?_
  · refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hr2.le)
    have : 1 ≤ ‖y.1‖ := not_lt.1 hy
    nlinarith
  · have hlt := hone y hy
    exact ⟨fun h' => absurd (hr _ h') hlt.not_ge, fun h' => absurd (hr _ (hA y h')) hlt.not_ge⟩

/-- The tangle diagrams with ends `B`, with the cobordisms between them as arrows. -/
def Diagrams (B : Set ℂ) : Type := DiscTangle B

instance (B : Set ℂ) : Quiver (Diagrams B) := ⟨TangleCobordism B⟩

/-- The movie with one frame, in which a circle is capped off. -/
def capMovie : Quiver.Path (V := Diagrams ∅) unknotDiagram emptyDiagram :=
  Quiver.Path.nil.cons cap

/-- The movie shows the circle of radius `1 / 2` up to the time `5 / 8`, a point at the time `3 / 4`
and nothing afterwards. -/
theorem capMovie_levels :
    (∀ t ∈ Icc (0 : ℝ) (5 / 8), ∀ x, (x, t) ∈ movieTrace (V := Diagrams ∅) Subtype.val
        TangleCobordism.carrier capMovie ↔ ‖x.1‖ = 1 / 2 ∧ x.2 = 0) ∧
      (∀ x, (x, (3 / 4 : ℝ)) ∈ movieTrace (V := Diagrams ∅) Subtype.val
        TangleCobordism.carrier capMovie ↔ x = 0) ∧
      ∀ t > (3 / 4 : ℝ), ∀ x, (x, t) ∉ movieTrace (V := Diagrams ∅) Subtype.val
        TangleCobordism.carrier capMovie := by
  have key : ∀ (x : ℂ × ℝ) (t : ℝ), (x, t) ∈ movieTrace (V := Diagrams ∅) Subtype.val
      TangleCobordism.carrier capMovie ↔ ((‖x.1‖ = 1 / 2 ∧ x.2 = 0) ∧ 0 ≤ 2 * t ∧ 2 * t ≤ 1) ∨
        x.2 = 0 ∧ (0 ≤ 2 * t - 1 ∧ 2 * t - 1 ≤ 1) ∧
          ‖x.1‖ ^ 2 + capProfile (2 * t - 1) = 1 / 4 := fun x t =>
    mem_movieTrace_cons_iff (V := Diagrams ∅) Subtype.val TangleCobordism.carrier
      (Quiver.Path.nil (V := Diagrams ∅) (a := unknotDiagram)) cap x t
  refine ⟨fun t ht x => ?_, fun x => ?_, fun t ht x => ?_⟩
  · rw [key]
    constructor
    · rintro (h | ⟨h0, -, h⟩)
      · exact h.1
      · rw [capProfile_of_le (by linarith [ht.2])] at h
        exact ⟨by nlinarith [norm_nonneg x.1], h0⟩
    · rintro ⟨h, h0⟩
      rcases le_total t (1 / 2) with h2 | h2
      · exact .inl ⟨⟨h, h0⟩, by linarith [ht.1], by linarith⟩
      · refine .inr ⟨h0, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        rw [capProfile_of_le (by linarith [ht.2]), h]
        norm_num
  · rw [key, capProfile_of_ge (by norm_num)]
    constructor
    · rintro (⟨-, -, h⟩ | ⟨h0, -, h⟩)
      · norm_num at h
      · exact Prod.ext (norm_eq_zero.1 (by nlinarith [norm_nonneg x.1])) h0
    · rintro rfl
      norm_num
  · rw [key, capProfile_of_ge (by linarith)]
    rintro (⟨-, -, h⟩ | ⟨-, -, h⟩)
    · linarith
    · nlinarith [sq_nonneg ‖x.1‖]

end Cobordism

end BarNatan
