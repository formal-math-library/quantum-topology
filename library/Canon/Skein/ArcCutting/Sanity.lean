import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Skein.AnnulusArcCutting
import Canon.Skein.ArcCutting
import Mathlib.Topology.LocalAtTarget

/-!
# Tests for `Skein.IsArcCutting`

## What a cutting is

* `surjective_of_isArcCutting`, `isQuotientMap_of_isArcCutting`: the natural map of a cutting is
  onto and is a quotient map, so the surface is the cutting with the points over each point of
  the arc glued together.
* `isHomeomorph_restrictPreimage_of_isArcCutting`: away from the arc the natural map is a
  homeomorphism.
* `exists_sides_of_isArcCutting`: the two points over a point of the arc have disjoint
  neighbourhoods whose images meet only along the arc and together fill a neighbourhood of the
  point.
* `image_marked_of_isArcCutting`, `finite_of_isArcCutting`, `mem_marked_of_isArcCutting`: the
  marked points of the surface are the images of the marked points of the cutting, there are
  finitely many of them, and the points over the ends of the arc are marked points on the
  boundary of the cutting.
* `orientation_eq_of_isArcCutting`, `marked_eq_of_isArcCutting`: the orientation and the marked
  points of a cutting are determined by the natural map.

## The annulus cut along a radial arc

The annulus `[0, 1] × Circle`, with the counterclockwise orientation of the circle, has one
marked point on each boundary circle and the radial arc between them.

* `isArcCutting_wrap`: the square `[0, 1] × [0, 1]` with its four corners marked, wrapped once
  around the annulus, is the cutting of the annulus along the radial arc.
* `isArcCutting_wrap_iff`, `ncard_corners`: the marked points of this cutting are the four
  corners and nothing else.
* `image_wrap_inter_image_wrap`: the two halves of the square, one along each of the sides that
  are glued, have images which meet exactly along the arc.
* Not cuttings: the annulus itself (`not_isArcCutting_id`), the double cover of the annulus by
  itself (`not_isArcCutting_sq`), the square wrapped half-way around
  (`not_isArcCutting_halfWrap`), the square with the opposite orientation
  (`not_isArcCutting_neg`), the square over an annulus with infinitely many marked points
  (`not_isArcCutting_of_infinite`).
-/

namespace Skein.ArcCuttingSanity

open Set HomotopicMulticurves AnnulusArcCutting
open scoped Manifold ContDiff Topology

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S]
  [CompactSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}
  {o : Manifold.Orientation I S} {x : MarkedCurve I S M}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Fact (Module.finrank ℝ E' = 2)]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S']
  [T2Space S']
  [CompactSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o' o'' : Manifold.Orientation I' S'} {M' M'' : Set S'} {π : S' → S}

/-- **The natural map of a cutting is onto.** Every point away from the arc has a preimage, every
point of the arc between its ends has two, and the ends are limits of such points. -/
theorem surjective_of_isArcCutting (h : IsArcCutting o x o' M' π) : Function.Surjective π := by
  obtain ⟨⟨hl, -, -⟩, hc, -, -, hb, hn, -, -⟩ := h
  have hcl : IsClosed (range π) := (isCompact_range hc).isClosed
  intro p
  by_cases hp : p ∈ range x.toFun
  · obtain ⟨t, rfl⟩ := hp
    have hproj : x.toFun t = x.toFun (projIcc 0 1 zero_le_one t) := x.2.2.1 hl t
    rw [hproj]
    have hu : (projIcc 0 1 zero_le_one t : ℝ) ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one t).2
    have hcont : ContinuousOn x.toFun (Icc 0 1) := by
      have := x.2.2.2.1.continuousOn
      change ContinuousOn x.toFun (MarkedCurve.domain x.loop) at this
      rwa [hl, PlaneMarkedCurve.domain_false] at this
    have hmem : x.toFun (projIcc 0 1 zero_le_one t) ∈ closure (x.toFun '' Ioo 0 1) :=
      ((hcont _ hu).mono Ioo_subset_Icc_self).mem_closure_image
        (by rw [closure_Ioo zero_ne_one]; exact hu)
    refine closure_minimal ?_ hcl hmem
    rintro _ ⟨s, hs, rfl⟩
    have hne : (π ⁻¹' {x.toFun s}).Nonempty :=
      nonempty_of_ncard_ne_zero (by rw [hn s hs]; norm_num)
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, hz⟩
  · obtain ⟨z, -, rfl⟩ := hb.surjOn hp
    exact ⟨z, rfl⟩

/-- **The surface is the cutting glued back along the arc**: the natural map of a cutting is a
quotient map, so the surface has the quotient topology of the cutting. -/
theorem isQuotientMap_of_isArcCutting (h : IsArcCutting o x o' M' π) :
    Topology.IsQuotientMap π :=
  h.2.1.isClosedMap.isQuotientMap h.2.1 (surjective_of_isArcCutting h)

/-- **Away from the arc the natural map of a cutting is a homeomorphism** from the complement of
the preimage of the arc onto the complement of the arc. -/
theorem isHomeomorph_restrictPreimage_of_isArcCutting (h : IsArcCutting o x o' M' π) :
    IsHomeomorph ((range x.toFun)ᶜ.restrictPreimage π) := by
  obtain ⟨-, hc, -, -, hb, -, -, -⟩ := h
  rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
  refine ⟨hc.restrictPreimage, IsClosedMap.restrictPreimage hc.isClosedMap _,
    fun a b hab => ?_, fun b => ?_⟩
  · exact Subtype.ext (hb.injOn a.2 b.2 (congrArg Subtype.val hab))
  · obtain ⟨a, ha, hab⟩ := hb.surjOn b.2
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩

/-- **The two sides of the arc.** The two points of a cutting over a point of the arc between
its ends have disjoint open neighbourhoods whose images meet only along the arc, and the two
images together are a neighbourhood of the point: near the arc the surface consists of two
pieces of the cutting, joined along the arc. -/
theorem exists_sides_of_isArcCutting (h : IsArcCutting o x o' M' π) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ z₁ z₂ : S', ∃ U₁ U₂ : Set S', π ⁻¹' {x.toFun t} = {z₁, z₂} ∧ IsOpen U₁ ∧ IsOpen U₂ ∧
      z₁ ∈ U₁ ∧ z₂ ∈ U₂ ∧ Disjoint U₁ U₂ ∧ π '' U₁ ∩ π '' U₂ ⊆ range x.toFun ∧
      π '' U₁ ∪ π '' U₂ ∈ 𝓝 (x.toFun t) := by
  have hsurj := surjective_of_isArcCutting h
  obtain ⟨-, hc, -, -, hb, hn, -, -⟩ := h
  obtain ⟨z₁, z₂, hne, hpre⟩ := ncard_eq_two.1 (hn t ht)
  obtain ⟨U₁, U₂, hU₁, hU₂, h₁, h₂, hd⟩ := t2_separation hne
  refine ⟨z₁, z₂, U₁, U₂, hpre, hU₁, hU₂, h₁, h₂, hd, ?_, ?_⟩
  · rintro p ⟨⟨a, ha, rfl⟩, ⟨b, hb', hab⟩⟩
    by_contra hp
    have hb'' : b ∈ (π ⁻¹' range x.toFun)ᶜ := fun hb'' => hp (hab ▸ hb'')
    have := hb.injOn hb'' (show a ∈ (π ⁻¹' range x.toFun)ᶜ from hp) hab
    exact disjoint_left.1 hd ha (this ▸ hb')
  · have hK : IsClosed (π '' (U₁ ∪ U₂)ᶜ) := hc.isClosedMap _ (hU₁.union hU₂).isClosed_compl
    have hx : x.toFun t ∉ π '' (U₁ ∪ U₂)ᶜ := by
      rintro ⟨z, hz, hzx⟩
      have hz' : z ∈ ({z₁, z₂} : Set S') := hpre ▸ hzx
      rcases hz' with rfl | hz'
      · exact hz (Or.inl h₁)
      · rw [mem_singleton_iff] at hz'
        exact hz (Or.inr (hz' ▸ h₂))
    refine Filter.mem_of_superset (hK.isOpen_compl.mem_nhds hx) fun p hp => ?_
    obtain ⟨z, rfl⟩ := hsurj p
    have hz : z ∈ U₁ ∪ U₂ := by
      by_contra hz
      exact hp ⟨z, hz, rfl⟩
    exact hz.elim (fun hz => Or.inl ⟨z, hz, rfl⟩) fun hz => Or.inr ⟨z, hz, rfl⟩

/-- **The marked points of the surface are the images of the marked points of the cutting.** -/
theorem image_marked_of_isArcCutting (h : IsArcCutting o x o' M' π) : π '' M' = M := by
  rw [h.2.2.2.2.2.2.2, image_preimage_eq M (surjective_of_isArcCutting h)]

/-- **Only a surface with finitely many marked points has a cutting**, as the cutting is a
marked surface. -/
theorem finite_of_isArcCutting (h : IsArcCutting o x o' M' π) : M.Finite := by
  rw [← image_marked_of_isArcCutting h]
  exact h.2.2.2.2.2.2.1.image π

/-- **Marked points where the ends of the arc were.** A point of a cutting over an end of the
arc is a marked point of the cutting, and it lies on its boundary. -/
theorem mem_marked_of_isArcCutting (h : IsArcCutting o x o' M' π) {z : S'}
    (hz : π z = x.toFun 0 ∨ π z = x.toFun 1) : z ∈ M' ∧ z ∈ I'.boundary S' := by
  obtain ⟨⟨hl, -, -⟩, -, -, hbd, -, -, -, hM'⟩ := h
  have hm : x.toFun 0 ∈ M ∧ x.toFun 1 ∈ M := x.2.2.2.2.2.1 hl
  refine ⟨?_, hbd ?_⟩
  · rw [hM']
    rcases hz with hz | hz
    · exact mem_preimage.2 (hz ▸ hm.1)
    · exact mem_preimage.2 (hz ▸ hm.2)
  · rcases hz with hz | hz
    · exact ⟨0, hz.symm⟩
    · exact ⟨1, hz.symm⟩

/-- **The orientation of a cutting is the one pulled back along the natural map**: two
orientations of the cutting for which it is a cutting with the same natural map agree at every
point which does not lie over an end of the arc. -/
theorem orientation_eq_of_isArcCutting (h : IsArcCutting o x o' M' π)
    (h' : IsArcCutting o x o'' M'' π) {z : S'} (h0 : π z ≠ x.toFun 0) (h1 : π z ≠ x.toFun 1) :
    o'.toFun z = o''.toFun z := by
  obtain ⟨A, hA, hAo⟩ := (h.2.2.1 z h0 h1).2
  obtain ⟨B, hB, hBo⟩ := (h'.2.2.1 z h0 h1).2
  have hAB : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  subst hAB
  exact (_root_.Orientation.map _ A).injective
    ((_root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)).injective (hAo.trans hBo.symm))

/-- **The marked points of a cutting are determined by the natural map.** -/
theorem marked_eq_of_isArcCutting (h : IsArcCutting o x o' M' π)
    (h' : IsArcCutting o x o'' M'' π) : M' = M'' :=
  h.2.2.2.2.2.2.2.trans h'.2.2.2.2.2.2.2.symm

end General

section Annulus

open scoped Real

attribute [local instance] finrankFact

variable {M : Set (Icc (0 : ℝ) 1 × Circle)} (hM : IsRadialMarking M)

/-- The square wrapped once around the annulus has all the properties of the cutting of the
annulus along the radial arc, whatever the marked points away from the arc are; what remains is
the condition on the marked points of the square. -/
theorem isArcCutting_wrap_iff_of_isRadialMarking (M' : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :
    IsArcCutting annulusOrientation (radialArc hM) squareOrientation M' wrap ↔
      M'.Finite ∧ M' = wrap ⁻¹' M :=
  ⟨fun h => ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, fun h =>
    ⟨⟨radialArc_loop hM, isSimpleMulticurve_radialArc hM,
      not_range_subset_boundary_of_homotopic hM⟩, continuous_wrap,
      fun z _ _ => ⟨contMDiff_wrap z, preserves_wrap z⟩,
      preimage_range_radialArc_subset_boundary hM, bijOn_wrap hM,
      fun _ ht => ncard_preimage_wrap_radialArc hM (Ioo_subset_Icc_self ht), h.1, h.2⟩⟩

/-- **Example: the annulus cut along a radial arc is a square.** The annulus `[0, 1] × Circle`
has one marked point on each boundary circle and the radial arc between them. The square
`[0, 1] × [0, 1]` with its four corners marked, wrapped once around the annulus by
`(t, s) ↦ (t, exp (2 π i s))`, is the cutting of the annulus along the arc. -/
theorem isArcCutting_wrap :
    IsArcCutting annulusOrientation (radialArc isRadialMarking_marked) squareOrientation corners
      wrap :=
  (isArcCutting_wrap_iff_of_isRadialMarking isRadialMarking_marked corners).2
    ⟨finite_corners, preimage_wrap_marked.symm⟩

/-- **The marked points of the cut annulus are the four corners of the square**, and nothing
else: with any other set of marked points the square is not the cutting. -/
theorem isArcCutting_wrap_iff (M' : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :
    IsArcCutting annulusOrientation (radialArc isRadialMarking_marked) squareOrientation M' wrap ↔
      M' = corners :=
  ⟨fun h => marked_eq_of_isArcCutting h isArcCutting_wrap, fun h => h ▸ isArcCutting_wrap⟩

/-- The cut annulus has four marked points. -/
theorem ncard_corners : corners.ncard = 4 :=
  AnnulusArcCutting.ncard_corners

/-- **The two sides of the radial arc.** The half of the square along its side `s = 0` and the
half along its side `s = 1` have images in the annulus which meet exactly along the arc: the two
sides of the square which are glued lie on the two sides of the arc. -/
theorem image_wrap_inter_image_wrap :
    wrap '' {p | (p.2 : ℝ) < 1 / 2} ∩ wrap '' {p | 1 / 2 < (p.2 : ℝ)} =
      range (radialArc hM).toFun := by
  ext a
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
    rw [mem_ofPred_eq] at hp hq
    obtain ⟨-, h | ⟨h, -⟩ | ⟨-, h⟩⟩ := (wrap_eq_wrap_iff q p).1 hqp
    · rw [h] at hq
      exact absurd hq (not_lt.2 hp.le)
    · rw [h, Icc.coe_bot] at hq
      norm_num at hq
    · exact (wrap_mem_range_radialArc_iff hM p).2 (Or.inl h)
  · intro ha
    rw [range_radialArc, mem_ofPred_eq] at ha
    have h0 : wrap (a.1, (⊥ : Icc (0 : ℝ) 1)) = a :=
      Prod.ext rfl (((intervalCircle_eq_one_iff ⊥).2 (Or.inl rfl)).trans ha.symm)
    have h1 : wrap (a.1, (⊤ : Icc (0 : ℝ) 1)) = a :=
      Prod.ext rfl (((intervalCircle_eq_one_iff ⊤).2 (Or.inr rfl)).trans ha.symm)
    exact ⟨⟨_, show ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 / 2 by rw [Icc.coe_bot]; norm_num, h0⟩,
      ⟨_, show 1 / 2 < ((⊤ : Icc (0 : ℝ) 1) : ℝ) by rw [Icc.coe_top]; norm_num, h1⟩⟩

/-- **Non-example: the annulus itself is not its cutting.** With the identity as the natural
map, a point of the arc has one preimage instead of two. -/
theorem not_isArcCutting_id (M' : Set (Icc (0 : ℝ) 1 × Circle)) :
    ¬IsArcCutting annulusOrientation (radialArc hM) annulusOrientation M' id := by
  intro h
  have h2 := h.2.2.2.2.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [preimage_id, ncard_singleton] at h2
  norm_num at h2

/-- **Non-example: the double cover of the annulus by itself is not a cutting.** The map
`(t, w) ↦ (t, w ^ 2)` is a local diffeomorphism, but it is two to one away from the arc as
well. -/
theorem not_isArcCutting_sq (M' : Set (Icc (0 : ℝ) 1 × Circle)) :
    ¬IsArcCutting annulusOrientation (radialArc hM) annulusOrientation M'
      (fun p : Icc (0 : ℝ) 1 × Circle => (p.1, p.2 ^ 2)) := by
  intro h
  have hb := h.2.2.2.2.1
  have hpi := Real.pi_pos
  have hsq (a : ℝ) : (Circle.exp a) ^ 2 = Circle.exp (2 * a) := by
    rw [pow_two, ← Circle.exp_add, two_mul]
  have hne : Circle.exp (2 * (π / 2)) ≠ 1 := by
    rw [Ne, Circle.exp_eq_one]
    rintro ⟨n, hn⟩
    have h1 : (2 * n : ℝ) = 1 := by
      have h2 : π * (2 * n - 1) = 0 := by linear_combination -hn
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hpi.ne'
      · linarith
    have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h1
    omega
  have hmem (a : ℝ) (ha : Circle.exp (2 * a) = Circle.exp (2 * (π / 2))) :
      ((0 : Icc (0 : ℝ) 1), Circle.exp a) ∈
        ((fun p : Icc (0 : ℝ) 1 × Circle => (p.1, p.2 ^ 2)) ⁻¹'
          range (radialArc hM).toFun)ᶜ := by
    rw [mem_compl_iff, mem_preimage, range_radialArc, mem_ofPred_eq]
    change ¬(Circle.exp a) ^ 2 = 1
    rw [hsq, ha]
    exact hne
  have e : Circle.exp (2 * -(π / 2)) = Circle.exp (2 * (π / 2)) :=
    Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
  have hinj := hb.injOn (hmem (π / 2) rfl) (hmem (-(π / 2)) e)
    (Prod.ext rfl (by change (Circle.exp (π / 2)) ^ 2 = (Circle.exp (-(π / 2))) ^ 2
                      rw [hsq, hsq, e]))
  have h2 : Circle.exp (π / 2) = Circle.exp (-(π / 2)) := congrArg Prod.snd hinj
  rw [Circle.exp_eq_exp] at h2
  obtain ⟨m, hm⟩ := h2
  have h1 : (2 * m : ℝ) = 1 := by
    have h2 : π * (2 * m - 1) = 0 := by linear_combination -hm
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hpi.ne'
    · linarith
  have h3 : (2 * m : ℤ) = 1 := by exact_mod_cast h1
  omega

/-- **Non-example: the square wrapped half-way around the annulus is not a cutting.** The map
`(t, s) ↦ (t, exp (π i s))` covers half of the annulus only. -/
theorem not_isArcCutting_halfWrap (M' : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :
    ¬IsArcCutting annulusOrientation (radialArc hM) squareOrientation M'
      (Prod.map id fun s : Icc (0 : ℝ) 1 => Circle.exp (π * s)) := by
  intro h
  have hpi := Real.pi_pos
  obtain ⟨p, hp⟩ := surjective_of_isArcCutting h ((0 : Icc (0 : ℝ) 1), Circle.exp (-(π / 2)))
  have h2 : Circle.exp (π * p.2) = Circle.exp (-(π / 2)) := congrArg Prod.snd hp
  rw [Circle.exp_eq_exp] at h2
  obtain ⟨m, hm⟩ := h2
  have h1 : (p.2 : ℝ) = -1 / 2 + 2 * m := by
    have h2 : π * ((p.2 : ℝ) - (-1 / 2 + 2 * m)) = 0 := by linear_combination hm
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hpi.ne'
    · linarith
  have hlo : (0 : ℝ) < 4 * m := by linarith [p.2.2.1]
  have hhi : (4 * m : ℝ) < 4 := by linarith [p.2.2.2]
  have hlo' : (0 : ℤ) < 4 * m := by exact_mod_cast hlo
  have hhi' : (4 * m : ℤ) < 4 := by exact_mod_cast hhi
  omega

/-- **Non-example: infinitely many marked points.** When the annulus has infinitely many marked
points, the square is not a cutting, whatever its marked points: a cutting is a marked surface,
with finitely many marked points, and they map onto the marked points of the annulus. -/
theorem not_isArcCutting_of_infinite (hinf : M.Infinite)
    (M' : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :
    ¬IsArcCutting annulusOrientation (radialArc hM) squareOrientation M' wrap :=
  fun h => hinf (finite_of_isArcCutting h)

/-- **Non-example: the square with the opposite orientation is not the cutting**: the natural
map carries the orientation of the cutting to that of the surface. -/
theorem not_isArcCutting_neg (M' : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :
    ¬IsArcCutting annulusOrientation (radialArc hM) (-squareOrientation) M' wrap := by
  intro h
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hz (t : ℝ) (ht : t ≠ 1 / 2) (ht' : t ∈ Icc (0 : ℝ) 1) :
      wrap ((⟨1 / 2, hmem⟩ : Icc (0 : ℝ) 1), (⟨1 / 2, hmem⟩ : Icc (0 : ℝ) 1)) ≠
        (radialArc hM).toFun t := by
    intro e
    have e1 := congrArg (fun p : Icc (0 : ℝ) 1 × Circle => (p.1 : ℝ)) e
    rw [radialArc_toFun] at e1
    simp only [wrap_apply, AnnulusArc.radialPath_fst_coe ht'] at e1
    exact ht e1.symm
  exact (preserves_wrap _).not_neg
    (h.2.2.1 _ (hz 0 (by norm_num) (left_mem_Icc.2 zero_le_one))
      (hz 1 (by norm_num) (right_mem_Icc.2 zero_le_one))).2.of_neg_left

end Annulus

end Skein.ArcCuttingSanity
