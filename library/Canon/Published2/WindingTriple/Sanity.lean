/-
Tests for winding regions and the triple diagrams of surgeries.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairComplex
import Canon.Lemmas.Links2.WindingTriple.Family
import Canon.Lemmas.Links2.WindingTriple.Positive
import Canon.Lemmas.Links2.WindingTriple.RoundCircle
import Canon.Lemmas.Links2.WindingTriple.Signature
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Published2.WindingTriple

/-!
# Tests for winding regions and the triple diagrams of surgeries

* On the torus the circles `y = π/2` and `x = 0` are a diagram of the three-sphere, `x = 0` is the
  meridian of an unknot and `y = 0` its longitude.  For every `n` there is the triple diagram of the
  surgery with `n` turns, and its signature is the sign of `n`.
* The image of the longitude under the `n`-fold Dehn twist along the winding region winds `n` times
  around the meridian.  A curve that winds `0` times is the longitude.  Every winding curve meets
  the meridian in one point and misses the other circles of its family.  It does not wind any other
  number of times.
* Exactly one of the two directions of its circles makes a winding region positive.  In the triple
  diagram of a surgery the longitude crosses the meridian with the sign `1`.
* In the winding region every point of a circle `α` has a closest point on the meridian.  The
  meridian is no longitude.
* When the circles of a diagram are disjoint, every winding curve is the first circle of a winding
  family.  On the torus with a second, round circle this gives a family with two circles.  In every
  winding family the circles other than the meridian meet their translates in two points.
* Of the two common points of two great circles of the sphere, with a basepoint in two of the four
  bigons, one has the top degree and the other has not.  There is at most one such generator.
-/

namespace Published2.WindingTripleSanity

open Set DehnTwist FloerAnalysis WindingTriple HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

section General

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {d : ℕ} {a b : Fin d → Circle → S}

/-- The twist along a band as a diffeomorphism. -/
private def twistDiffeo (β : AnnularBand 𝓘(ℝ, ℂ) S) (f : Profile) (n : ℤ) :
    Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) S S ∞ where
  toEquiv := (β.twist f n).toEquiv
  contMDiff_toFun := β.contMDiff_extend_annulusTwist f n
  contMDiff_invFun := by
    have h := β.contMDiff_extend_annulusTwist f (-n)
    rw [← Profile.annulusTwist_symm] at h
    exact h

/-- The twist stays in the band. -/
private theorem twist_mem_range_iff (β : AnnularBand 𝓘(ℝ, ℂ) S) (f : Profile) (n : ℤ) {x : S} :
    β.twist f n x ∈ range β ↔ x ∈ range β := by
  constructor
  · intro h
    by_contra hx
    exact hx (β.twist_apply_of_notMem f n hx ▸ h)
  · rintro ⟨p, rfl⟩
    exact ⟨_, (β.twist_apply f n p).symm⟩

/-- Link. The image of the longitude under the `n`-fold Dehn twist along the winding region winds
`n` times around the meridian. -/
theorem isWindingCurve_twist (R : WindingRegion a b) (f : Profile) (n : ℤ) :
    R.IsWindingCurve n (R.band.twist f n ∘ R.longitude) := by
  have e : ∀ t : Icc (0 : ℝ) 1, R.band.twist f n (R.band (R.angle, t)) =
      R.band (R.angle * Circle.exp (2 * π * n * f t), t) := fun t => by
    rw [AnnularBand.twist_apply]
    refine congrArg R.band (Prod.ext ?_ rfl)
    change R.angle * Circle.exp (2 * π * f t) ^ n = _
    rw [← Circle.exp_intCast_mul]
    ring_nf
  refine ⟨Manifold.IsSmoothEmbedding.diffeomorph_comp R.isSmoothEmbedding_longitude
    (twistDiffeo R.band f n), ?_, f, f.contDiff.continuous, f.monotone, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨v, rfl⟩, hx⟩
      have hv : R.longitude v ∉ range R.band := fun h => hx ((twist_mem_range_iff R.band f n).2 h)
      refine ⟨⟨v, (R.band.twist_apply_of_notMem f n hv).symm⟩, hx⟩
    · rintro ⟨⟨v, rfl⟩, hx⟩
      exact ⟨⟨v, R.band.twist_apply_of_notMem f n hx⟩, hx⟩
  · obtain ⟨u, hu, h⟩ := f.eq_zero
    exact h 0 hu.le
  · obtain ⟨u, hu, h⟩ := f.eq_one
    exact h 1 hu.le
  · ext x
    constructor
    · rintro ⟨⟨v, rfl⟩, hx⟩
      obtain ⟨⟨z, t⟩, ⟨hz, -⟩, h⟩ := R.longitude_inter_band.subset
        ⟨mem_range_self v, (twist_mem_range_iff R.band f n).1 hx⟩
      obtain rfl : z = R.angle := hz
      exact ⟨t, (e t).symm.trans (congrArg _ h)⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨v, hv⟩ := (R.longitude_inter_band.superset
        ⟨(R.angle, t), ⟨rfl, mem_univ _⟩, rfl⟩).1
      exact ⟨⟨v, by rw [Function.comp_apply, hv, e]⟩, mem_range_self _⟩

/-- Value. A curve that winds `0` times around the meridian is the longitude. -/
theorem range_eq_of_isWindingCurve_zero {R : WindingRegion a b} {c : Circle → S}
    (h : R.IsWindingCurve 0 c) : range c = range R.longitude := by
  obtain ⟨-, h1, f, -, -, -, -, h2⟩ := h
  have h3 : range c ∩ range R.band = range R.longitude ∩ range R.band := by
    rw [h2, R.longitude_inter_band]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(R.angle, t), ⟨rfl, mem_univ _⟩, by simp⟩
    · rintro ⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩
      obtain rfl : z = R.angle := hz
      exact ⟨t, by simp⟩
  rw [← inter_union_sdiff (range c) (range R.band), h1, h3, inter_union_sdiff]

/-- Property. Every winding curve meets the meridian in one point. -/
theorem ncard_inter_meridian {R : WindingRegion a b} {n : ℤ} {c : Circle → S}
    (h : R.IsWindingCurve n c) : (range c ∩ range (b R.meridian)).ncard = 1 := by
  obtain ⟨-, -, f, -, -, -, -, h2⟩ := h
  set t₀ : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ncard_eq_one.2 ⟨R.band (R.angle * Circle.exp (2 * π * n * f t₀), t₀), ?_⟩
  rw [← R.range_core]
  ext x
  constructor
  · rintro ⟨hx, z, rfl⟩
    obtain ⟨t, ht⟩ := h2.subset ⟨hx, mem_range_self (z, t₀)⟩
    have e := R.band.isEmbedding.injective ht
    obtain rfl : t = t₀ := congrArg Prod.snd e
    exact ht.symm
  · rintro rfl
    exact ⟨(h2.superset ⟨t₀, rfl⟩).1, _, rfl⟩

/-- Property. The number of turns is determined by the region and the curve. -/
theorem eq_of_isWindingCurve {R : WindingRegion a b} {n m : ℤ} {c : Circle → S}
    (h : R.IsWindingCurve n c) (h' : R.IsWindingCurve m c) : n = m :=
  h.unique h'

/-- Property. A winding curve misses the circles of `b` other than the meridian. -/
theorem disjoint_of_isWindingCurve {R : WindingRegion a b} {n : ℤ} {c : Circle → S}
    (h : R.IsWindingCurve n c) {j : Fin d} (hj : j ≠ R.meridian) :
    Disjoint (range c) (range (b j)) :=
  h.disjoint hj

/-- Property. In a winding family every circle other than the one for the meridian meets the circle
that it comes from in two points. -/
theorem ncard_inter_of_isWindingFamily {R : WindingRegion a b} {avoid : Set S} {n : ℤ}
    {c : Fin d → Circle → S} (h : R.IsWindingFamily avoid n c) {j : Fin d} (hj : j ≠ R.meridian) :
    (range (b j) ∩ range (c j)).ncard = 2 := by
  obtain ⟨⟨hb, hc⟩, -, p, q, hpq, hp, hq⟩ := (h.2 j hj).1
  have hne : p ≠ q := by
    rintro rfl
    rw [hp] at hq
    exact absurd hq (by decide)
  have e : range (b j) ∩ range (c j) =
      (fun r : Circle × Circle => b j r.1) '' {r | b j r.1 = c j r.2} := by
    ext x
    constructor
    · rintro ⟨⟨u, rfl⟩, v, hv⟩
      exact ⟨(u, v), hv.symm, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r.1, rfl⟩, r.2, Eq.symm hr⟩
  rw [e, Set.InjOn.ncard_image, hpq, ncard_pair hne]
  rintro r hr r' hr' h
  exact Prod.ext (hb.isEmbedding.injective h)
    (hc.isEmbedding.injective (Eq.trans (Eq.symm hr) (Eq.trans h hr')))

/-- Non-example. The circles of `b` are no winding family of themselves. -/
theorem not_isWindingFamily_self (R : WindingRegion a b) (avoid : Set S) (n : ℤ) :
    ¬ R.IsWindingFamily avoid n b := fun h => by
  have h1 := ncard_inter_meridian h.1
  have : Nontrivial Circle := ⟨_, _, GenusOneDiagrams.exp_pi_ne_one⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  have hi : Function.Injective R.band.core := fun _ _ h =>
    congrArg Prod.fst (R.band.isEmbedding.injective h)
  rw [inter_self, ← R.range_core, (infinite_range_of_injective hi).ncard] at h1
  exact absurd h1 (by decide)

/-- Property. A point in the winding region of a circle of `a` has a closest point on the meridian,
which lies on the same circle of `a`. -/
theorem mem_range_of_mem_range (R : WindingRegion a b) {i : Fin d} {z : Circle} {t : Icc (0 : ℝ) 1}
    (h : R.band (z, t) ∈ range (a i)) : R.band.core z ∈ range (a i) ∩ range (b R.meridian) := by
  obtain ⟨Z, -, hZ⟩ := R.exists_inter_band i
  obtain ⟨p, ⟨hp, -⟩, e⟩ := hZ.subset ⟨h, mem_range_self _⟩
  obtain rfl := R.band.isEmbedding.injective e
  exact ⟨(hZ.superset ⟨(z, ⟨1 / 2, by norm_num, by norm_num⟩), ⟨hp, mem_univ _⟩, rfl⟩).1,
    R.range_core.subset (mem_range_self z)⟩

/-- Property. The meridian is no longitude. -/
theorem range_longitude_ne (R : WindingRegion a b) : range R.longitude ≠ range (b R.meridian) := by
  intro h
  have h0 : R.band (R.angle, 0) ∈ range R.band.core := by
    rw [R.range_core, ← h]
    exact (R.longitude_inter_band.superset ⟨(R.angle, 0), ⟨rfl, mem_univ _⟩, rfl⟩).1
  obtain ⟨z, hz⟩ := h0
  have := congrArg (fun p : Circle × Icc (0 : ℝ) 1 => (p.2 : ℝ)) (R.band.isEmbedding.injective hz)
  norm_num at this

end General

/-! ### The torus -/

attribute [local instance] SmoothEmbedding.isManifold_real

/-- The meridian `x = 0` of the torus with the longitude `y = 0`. -/
private def torusRegion (n : ℤ) :
    WindingRegion ((TorusWinding.diagram n).curve 0) ((TorusWinding.diagram n).curve 2) where
  meridian := 0
  band := TorusWinding.band
  longitude := TorusCircles.meridianCurve 1 0
  angle := 1
  range_core := congrArg range (funext fun z => (TorusWinding.band_apply _).trans
    (congrArg (AngleTorus.mk · z) (by norm_num)))
  disjoint_band j hj := absurd (Subsingleton.elim j 0) hj
  exists_inter_band i := ⟨{Circle.exp (π / 2)}, finite_singleton _,
    TorusWinding.meridianCurve_inter_band _ i⟩
  isSmoothEmbedding_longitude := TorusCircles.isSmoothEmbedding_meridianCurve 1 0
  disjoint_longitude j hj := absurd (Subsingleton.elim j 0) hj
  longitude_inter_band := TorusWinding.meridianCurve_inter_band 1 0

/-- The winding curve of the torus winds around the meridian. -/
private theorem isWindingCurve (n : ℤ) :
    (torusRegion n).IsWindingCurve n (TorusWinding.windingCurve n) :=
  ⟨TorusWinding.isSmoothEmbedding_windingCurve n, TorusWinding.windingCurve_diff_band n 0,
    Surface.AnnulusTwist.profile, Surface.AnnulusTwist.contDiff_profile.continuous,
    fun _ _ h => Real.smoothTransition.monotone (by linarith),
    Surface.AnnulusTwist.profile_of_le (by norm_num),
    Surface.AnnulusTwist.profile_of_ge (by norm_num), TorusWinding.windingCurve_inter_band n⟩

/-- Example. On the torus the band around the circle `x = 0` is a positive winding region with the
longitude `y = 0`, and the curve that turns `n` times while it crosses the band winds `n` times
around the meridian. -/
theorem exists_windingRegion (n : ℤ) : ∃ R : WindingRegion ((TorusWinding.diagram n).curve 0)
    ((TorusWinding.diagram n).curve 2), R.band = TorusWinding.band ∧
      R.longitude = TorusCircles.meridianCurve 1 0 ∧ R.IsPositive ∧
        R.IsWindingCurve n (TorusWinding.windingCurve n) :=
  ⟨torusRegion n, rfl, rfl, TorusWinding.isOrientationPreservingOn_band, isWindingCurve n⟩

/-- Example. The triple diagram of the surgery with `n` turns on an unknot.  The longitude misses
the circle of `α`, so that it bounds a disc, and the signature is the sign of `n`, as for the
four-manifold of the surgery with the framing `n`. -/
theorem exists_surgeryTriple (n : ℤ) : ∃ T : SurgeryTriple n,
    T.toMultiDiagram = TorusWinding.diagram n ∧
      (∀ i, Disjoint (range T.region.longitude) (range (T.curve 0 i))) ∧
        ∀ i σ, IsTripleSignature (T.curve 0) (T.curve 2) (T.curve 1) (T.w i) σ ↔ σ = n.sign := by
  obtain ⟨R, -, hl, hR, h⟩ := exists_windingRegion n
  refine ⟨⟨TorusWinding.diagram n, R, hR, h, fun j hj =>
    absurd (Subsingleton.elim (α := Fin 1) j _) hj⟩, rfl, fun i => ?_, fun _ =>
      TorusWinding.isTripleSignature_iff n⟩
  have hd : Disjoint (range (TorusCircles.meridianCurve 1 0))
      (range (TorusCircles.meridianCurve (Circle.exp (π / 2)) i)) :=
    disjoint_left.2 fun q h h' => by
    rw [TorusCircles.mem_range_meridianCurve] at h h'
    have := TorusWinding.exp_pi_div_two_ne 0
    rw [Int.cast_zero, zero_mul, Circle.exp_zero] at this
    exact this (h'.symm.trans h)
  exact hl ▸ hd

/-- Property. Exactly one of the two directions of its circles makes a winding region positive. -/
theorem isPositive_reverse_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {a b : Fin d → Circle → S} (R : WindingRegion a b) :
    R.reverse.IsPositive ↔ ¬ R.IsPositive :=
  R.isPositive_reverse_iff

/-- Property. In the triple diagram of a surgery every curve that goes up in the winding region, as
the longitude does, crosses the meridian, run by increasing angles, with the sign `1`. -/
theorem crossingSign_eq_one {n : ℤ} (T : SurgeryTriple n) {c : Circle → T.Surface} {s z : Circle}
    (hc : ∀ θ ∈ Ioo (-1 / 2 : ℝ) (1 / 2), c (s * Circle.exp θ) =
      T.region.band (z, projIcc 0 1 zero_le_one (1 / 2 + θ))) :
    crossingSign c T.region.band.core s z = 1 :=
  T.isPositive.crossingSign_eq_one ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)) one_pos
    (add_zero _) (Filter.mem_of_superset (Ioo_mem_nhds (by norm_num) (by norm_num)) hc)

/-- Value. In the triple diagram of a surgery with `0` turns the longitude takes the place of the
meridian. -/
theorem range_curve_eq_longitude (T : SurgeryTriple 0) :
    range (T.curve 1 T.region.meridian) = range T.region.longitude :=
  range_eq_of_isWindingCurve_zero T.isWindingFamily.1

/-- Existence. When the circles `b` of a diagram are disjoint, every curve that winds around the
meridian is the first circle of a winding family. -/
theorem exists_isWindingFamily {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {d : ℕ} {a b : Fin d → Circle → S} {R : WindingRegion a b}
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hd : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) {n : ℤ} {c : Circle → S}
    (hc : R.IsWindingCurve n c) : ∃ c', c' R.meridian = c ∧ R.IsWindingFamily ∅ n c' :=
  R.exists_isWindingFamily hb hd isClosed_empty (fun _ _ => disjoint_empty _) hc

/-- Example. A winding family with two circles.  On the torus take the meridian `x = 0` and a round
circle.  The meridian is replaced by the winding curve, and the round circle by a translate. -/
theorem exists_winding_roundCircle (n : ℤ) :
    ∃ (R : WindingRegion (fun _ => TorusCircles.meridianCurve (Circle.exp (π / 2)) 0)
      ![TorusCircles.longitudeCurve 1 0, TorusWinding.roundCircle])
      (c : Fin 2 → Circle → AngleTorus),
      R.meridian = 0 ∧ c 0 = TorusWinding.windingCurve n ∧ R.IsWindingFamily ∅ n c := by
  have hd : Disjoint (range (TorusCircles.longitudeCurve 1 (0 : Fin 1)))
      (range TorusWinding.roundCircle) := by
    refine TorusWinding.disjoint_band_roundCircle.mono_left ?_
    rw [← show _ = range (TorusCircles.longitudeCurve 1 (0 : Fin 1)) from
      (torusRegion 0).range_core]
    exact range_subset_iff.2 fun z => mem_range_self _
  let R : WindingRegion (fun _ => TorusCircles.meridianCurve (Circle.exp (π / 2)) 0)
      ![TorusCircles.longitudeCurve 1 0, TorusWinding.roundCircle] :=
    { meridian := 0
      band := TorusWinding.band
      longitude := TorusCircles.meridianCurve 1 0
      angle := 1
      range_core := (torusRegion 0).range_core
      disjoint_band := fun j hj => by
        obtain rfl := Fin.eq_one_of_ne_zero j hj
        exact TorusWinding.disjoint_band_roundCircle
      exists_inter_band := fun _ =>
        ⟨_, finite_singleton _, TorusWinding.meridianCurve_inter_band _ 0⟩
      isSmoothEmbedding_longitude := TorusCircles.isSmoothEmbedding_meridianCurve 1 0
      disjoint_longitude := fun j hj => by
        obtain rfl := Fin.eq_one_of_ne_zero j hj
        exact TorusWinding.disjoint_meridianCurve_roundCircle
      longitude_inter_band := TorusWinding.meridianCurve_inter_band 1 0 }
  obtain ⟨c, hc, h⟩ := exists_isWindingFamily (R := R)
    (Fin.forall_fin_two.2 ⟨TorusCircles.isSmoothEmbedding_longitudeCurve 1 0,
      TorusWinding.isSmoothEmbedding_roundCircle⟩) (fun i j hij => by
        fin_cases i <;> fin_cases j
        exacts [absurd rfl hij, hd, hd.symm, absurd rfl hij]) (isWindingCurve n)
  exact ⟨R, c, rfl, hc, h⟩

/-- Example. Of the two common points of two great circles of the sphere, with basepoints in the two
bigons that run from `-1` to `1`, the point `1` has the top degree. -/
theorem hasTopDegree_plus : HasTopDegree SpherePair.diagram SpherePair.plus := fun y hy => by
  obtain rfl := (SpherePair.generator_cases y).resolve_left hy
  obtain ⟨φ, μ, nw, hμ, hw⟩ := SpherePair.exists_class SpherePair.plus SpherePair.minus
  refine ⟨1, one_pos, φ, μ, nw, hμ, hw, ?_⟩
  rw [SpherePair.maslovDifference_eq hμ hw, SpherePair.grade_plus, SpherePair.grade_minus]
  rfl

/-- Non-example. The point `-1` has not. -/
theorem not_hasTopDegree_minus : ¬ HasTopDegree SpherePair.diagram SpherePair.minus := fun h => by
  obtain ⟨m, hm, φ, μ, nw, hμ, hw, rfl⟩ := h SpherePair.plus SpherePair.plus_ne_minus
  rw [SpherePair.maslovDifference_eq hμ hw, SpherePair.grade_plus, SpherePair.grade_minus] at hm
  omega

/-- Property. If the degrees come from a function on the generators, there is at most one generator
of top degree. -/
theorem HasTopDegree.eq {D : PointedDiagram} {M : D.Generator → ℤ}
    (hM : ∀ x y m, D.HasDegreeDifference x y m → M x - M y = m) {θ θ' : D.Generator}
    (h : HasTopDegree D θ) (h' : HasTopDegree D θ') : θ = θ' := by
  by_contra hne
  obtain ⟨m, hm, h1⟩ := h θ' (Ne.symm hne)
  obtain ⟨m', hm', h2⟩ := h' θ hne
  have := hM _ _ _ h1
  have := hM _ _ _ h2
  omega

end

end Published2.WindingTripleSanity
