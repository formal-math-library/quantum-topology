/-
Tests of the generalized framed links of a punctured surface.
-/
import Canon.Skein.RogerYang
import Canon.Lemmas.Skein.RogerYang.Stack.Isotopy
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.RogerYang.FramedKnot
import Canon.Lemmas.Skein.RogerYang.MonogonLinks
import Canon.Lemmas.Checks.Skein.RogerYangFraming
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Canon.Lemmas.Topology.SqrtLoop

/-!
# Tests of generalized framed links

* The vertical band over the segment between two punctures of the plane is a link; its fibres over
  the punctures are vertical segments.
* The vertical ring of radius `2` around a puncture is a framed knot, whose class is not that of
  the empty link; moved so as to meet the line over a puncture it is no link.  The ring and an
  arc are components of one link exactly when they do not meet.
* A knot cannot be moved across a puncture: in the plane punctured at `(3, 0)` the rings of radius
  `2` and `4` about the origin have different classes.  In the plane punctured at the origin they
  are isotopic.
* The framing is part of the class: rings with different numbers of full twists along one circle
  have different classes.
* Over a puncture a link has no point or at least two: a horizontal end is not allowed, nor is an
  end at a point that is no puncture. An arc may not stop on its way.
* The heights of two ends over one puncture differ; two arcs, or both ends of one arc, may lie over
  one puncture at different heights, and an isotopy cannot exchange the heights of two arcs.
* Isotopy is reflexive and symmetric, moves links up and along the surface, as a ring around a
  puncture to one of another radius or an arc to a bent one, and keeps the punctures that a link
  meets: arcs with different punctures at their ends are not isotopic and have different classes.
* Stacking is compatible with isotopy in both arguments, so it descends to the classes, where it
  is associative with the empty link as unit.
* The links with heights in `(0, 1)`, up to isotopy through such links, have the same classes as
  the links with arbitrary real heights.
-/

noncomputable section

namespace Skein.RogerYangLinkSanity

open scoped Manifold ContDiff
open Set

open RogerYang

/-- The plane. -/
abbrev Plane : Type :=
  EuclideanSpace ℝ (Fin 2)

/-- The point `(x, 0)` of the plane. -/
def pt (x : ℝ) : Plane :=
  x • EuclideanSpace.single 0 1

/-- The map `x ↦ (x, 0)` is injective. -/
theorem pt_injective : Function.Injective pt := fun x y h => by
  simpa [pt] using congrArg (fun p : Plane => p 0) h

/-- The band over the segment from `(a, 0)` to `(b, 0)`, at heights within `1 / 4` of `d`. -/
def segBand (a b d : ℝ) (p : ℝ × ℝ) : Plane × ℝ :=
  (pt ((1 - p.1) * a + p.1 * b), d + p.2 / 4)

/-- The segment band is smooth. -/
theorem contMDiff_segBand (a b d : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (segBand a b d) := by
  refine ContMDiff.prodMk ?_ ?_
  · exact contMDiff_iff_contDiff.2 (by unfold pt; fun_prop)
  · exact contMDiff_iff_contDiff.2 (by fun_prop)

/-- The segment band is injective when `a ≠ b`. -/
theorem segBand_injective {a b : ℝ} (hab : a ≠ b) (d : ℝ) :
    Function.Injective (segBand a b d) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have e := pt_injective h1
  refine Prod.ext ?_ (by simpa [segBand] using h2)
  have : (s - s') * (b - a) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd (sub_eq_zero.1 h).symm hab

/-- The segment band has injective differential when `a ≠ b`. -/
theorem segBand_mfderivWithin_injective {a b : ℝ} (hab : a ≠ b) (d : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (segBand a b d) bandRect p) := by
  let L : ℝ × ℝ →L[ℝ] Plane × ℝ :=
    ((b - a) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))).prod
        ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : HasFDerivAt (segBand a b d) L p := by
    have e : segBand a b d = fun q => (pt a, d) + L q := by
      funext q
      refine Prod.ext ?_ ?_
      · show pt _ = pt a + (b - a) • q.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
        simp only [pt, smul_smul, ← add_smul]
        congr 1
        ring
      · show d + q.2 / 4 = d + (1 / 4 : ℝ) • q.2
        simp only [smul_eq_mul]
        ring
    rw [e]
    exact L.hasFDerivAt.const_add _
  have hM : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (segBand a b d) p L := by
    rw [← modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hL.hasMFDerivAt
  rw [mfderivWithin_eq_mfderiv (HalfPlaneBand.uniqueMDiffOn_bandRect p hp)
    hM.mdifferentiableAt, hM.mfderiv]
  intro (v : ℝ × ℝ) (w : ℝ × ℝ) (h : L v = L w)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext ?_ ?_
  · have e := congrArg (fun p : Plane => p 0) h1
    simpa [L, sub_ne_zero.2 (Ne.symm hab)] using e
  · simpa [L] using h2

/-- The vertical band over the segment between two punctures parametrises a link. -/
theorem isLinkParam_segBand {a b : ℝ} (hab : a ≠ b) (d : ℝ) :
    IsLinkParam ({pt a, pt b} : Set Plane)
      (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Plane × ℝ)) (fun _ : Fin 1 => segBand a b d) := by
  obtain ⟨h1, h2, -⟩ := isLinkParam_empty (V := ({pt a, pt b} : Set Plane))
  refine ⟨h1, h2, fun _ => (contMDiff_segBand a b d).contMDiffOn,
    fun _ p hp => segBand_mfderivWithin_injective hab d hp,
    fun j j' p _ p' _ h => ⟨Subsingleton.elim j j', segBand_injective hab d h⟩,
    fun _ p _ => ?_, fun _ t _ s _ => rfl, fun _ t _ s _ s' _ hs => ?_,
    by simp [bandSet]⟩
  · simp only [segBand, mem_insert_iff, mem_singleton_iff, pt_injective.eq_iff]
    constructor
    · rintro (h | h)
      · exact .inl ((mul_eq_zero.1 (show p.1 * (b - a) = 0 by linear_combination h)).resolve_right
          (sub_ne_zero.2 (Ne.symm hab)))
      · refine .inr ?_
        have := (mul_eq_zero.1 (show (p.1 - 1) * (b - a) = 0 by linear_combination h)).resolve_right
          (sub_ne_zero.2 (Ne.symm hab))
        linarith
    · rintro (h | h)
      · exact .inl (by rw [h]; ring)
      · exact .inr (by rw [h]; ring)
  · show d + s / 4 < d + s' / 4
    linarith

/-- The link of the vertical band over the segment between two punctures. -/
def segLink {a b : ℝ} (hab : a ≠ b) (d : ℝ) : Link ({pt a, pt b} : Set Plane) :=
  ⟨arcBandSet (fun _ : Fin 1 => segBand a b d),
    0, 1, _, _, isLinkParam_segBand hab d, by simp [bandSystemSet, bandSet]⟩

/-- There is a generalized framed link of a twice punctured plane with a point over a puncture
and a point over no puncture. -/
theorem exists_link_arc :
    ∃ L : Link ({pt 0, pt 1} : Set Plane),
      (pt 0, (0 : ℝ)) ∈ L.1 ∧ (pt 1, (1 / 8 : ℝ)) ∈ L.1 ∧ (pt (1 / 2), (0 : ℝ)) ∈ L.1 ∧
        (pt 2, (0 : ℝ)) ∉ L.1 := by
  refine ⟨segLink zero_ne_one 0, ?_, ?_, ?_, ?_⟩
  · exact mem_iUnion.2 ⟨0, (0, 0), by simp [bandRect], by simp [segBand]⟩
  · refine mem_iUnion.2 ⟨0, (1, 1 / 2), ⟨by simp, by norm_num⟩, ?_⟩
    simp [segBand]
    norm_num
  · refine mem_iUnion.2 ⟨0, (1 / 2, 0), ⟨by norm_num, by simp⟩, ?_⟩
    simp [segBand]
  · rintro h
    obtain ⟨_, p, hp, e⟩ := mem_iUnion.1 h
    have := pt_injective (congrArg Prod.fst e)
    have := hp.1.2
    linarith

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

/-- A link has two points of different heights over every puncture that it meets: its framing
there is vertical. -/
theorem exists_two_points_over_puncture (L : Link V) {p : Sbar × ℝ} (hp : p ∈ L.1)
    (hV : p.1 ∈ V) :
    ∃ q ∈ L.1, ∃ q' ∈ L.1, q.1 = p.1 ∧ q'.1 = p.1 ∧ q.2 < q'.2 := by
  obtain ⟨n, m, c, a, h, hL⟩ := L.2
  obtain ⟨-, hc, -, -, -, hend, hvert, hmono, -⟩ := h
  rw [hL] at hp ⊢
  rcases hp with hp | hp
  · exact absurd hV (hc p hp)
  obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 hp
  have ht : x.1 ∈ ({0, 1} : Set ℝ) := (hend j x hx).1 hV
  have hm : ∀ s ∈ Icc (-1 : ℝ) 1, a j (x.1, s) ∈ bandSystemSet c a ∧
      (a j (x.1, s)).1 = (a j x).1 := fun s hs =>
    ⟨.inr (mem_iUnion.2 ⟨j, (x.1, s), ⟨hx.1, hs⟩, rfl⟩),
      (hvert j x.1 ht s hs).trans (hvert j x.1 ht x.2 hx.2).symm⟩
  refine ⟨_, (hm (-1) (by simp)).1, _, (hm 1 (by simp)).1, (hm (-1) (by simp)).2,
    (hm 1 (by simp)).2, hmono j x.1 ht (by simp) (by simp) (by norm_num)⟩

/-- A nonempty set with a single point over a puncture is no link: so ends with horizontal
framing are excluded. -/
theorem not_link_of_single_point {S : Set (Sbar × ℝ)} {p : Sbar × ℝ} (hp : p ∈ S) (hV : p.1 ∈ V)
    (h : ∀ q ∈ S, q.1 = p.1 → q = p) : ¬ ∃ L : Link V, L.1 = S := by
  rintro ⟨L, rfl⟩
  obtain ⟨q, hq, q', hq', e, e', hlt⟩ := exists_two_points_over_puncture L hp hV
  rw [h q hq e, h q' hq' e'] at hlt
  exact lt_irrefl _ hlt

/-- The horizontal segment between two punctures at height `0` is no link. -/
theorem not_link_flat_segment :
    ¬ ∃ L : Link ({pt 0, pt 1} : Set Plane),
      L.1 = (fun x : ℝ => (pt x, (0 : ℝ))) '' Icc 0 1 := by
  refine not_link_of_single_point (p := (pt 0, 0)) ⟨0, by simp, rfl⟩ (.inl rfl) ?_
  rintro _ ⟨x, -, rfl⟩ e
  exact congrArg (fun y => (pt y, (0 : ℝ))) (pt_injective e)

/-- A flat band between two lines of punctures is no link: the framing at the ends is vertical. -/
theorem not_link_flat_band :
    ¬ ∃ L : Link ({P : Plane | P 0 = 0 ∨ P 0 = 1}),
      L.1 = (fun q : ℝ × ℝ => ((!₂[q.1, q.2] : Plane), (0 : ℝ))) '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  refine not_link_of_single_point (p := ((!₂[0, 0] : Plane), 0))
    ⟨(0, 0), by simp, rfl⟩ (.inl rfl) ?_
  rintro _ ⟨q, -, rfl⟩ e
  exact Prod.ext e rfl

/-- A closed band over a puncture is no link. -/
theorem not_link_annulus_over_puncture :
    ¬ ∃ L : Link ({!₂[3 / 2, 0]} : Set Plane),
      L.1 = {p : Plane × ℝ | p.2 = 0 ∧ 1 ≤ p.1 0 * p.1 0 + p.1 1 * p.1 1 ∧
        p.1 0 * p.1 0 + p.1 1 * p.1 1 ≤ 4} := by
  refine not_link_of_single_point (p := ((!₂[3 / 2, 0] : Plane), 0)) ?_ rfl ?_
  · norm_num
  · exact fun q hq e => Prod.ext e hq.1

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The framing points up at both ends of an arc, so there is no half twist between punctures. -/
theorem end_upwards {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a) (j : Fin m) :
    (a j (0, -1)).2 < (a j (0, 1)).2 ∧ (a j (1, -1)).2 < (a j (1, 1)).2 :=
  ⟨h.2.2.2.2.2.2.2.1 j 0 (.inl rfl) (by simp) (by simp) (by norm_num),
    h.2.2.2.2.2.2.2.1 j 1 (.inr rfl) (by simp) (by simp) (by norm_num)⟩

/-- The band over the segment with downward framing at both ends is excluded. -/
theorem not_isLinkParam_downward :
    ¬ IsLinkParam ({pt 0, pt 1} : Set Plane) (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Plane × ℝ))
      (fun _ : Fin 1 => fun p => segBand 0 1 0 (p.1, -p.2)) := by
  intro h
  have := (end_upwards h 0).1
  norm_num [segBand] at this

/-- An arc through a puncture is not allowed. -/
theorem not_isLinkParam_through_puncture :
    ¬ IsLinkParam ({pt 0, pt 1, pt 2} : Set Plane)
      (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Plane × ℝ)) (fun _ : Fin 1 => segBand 0 2 0) := by
  intro h
  have := (h.2.2.2.2.2.1 0 (1 / 2, 0) (by norm_num [bandRect])).1
    (by norm_num [segBand])
  norm_num at this

/-- **An arc does not stop**: the segment between two punctures is no link when it is run through
with speed zero in its middle. -/
theorem not_isLinkParam_stopped :
    ¬ IsLinkParam ({pt 0, pt 1} : Set Plane) (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Plane × ℝ))
      (fun _ : Fin 1 => fun p => segBand 0 1 0 (4 * (p.1 - 1 / 2) ^ 3 + 1 / 2, p.2)) := by
  intro h
  have hp : ((1 / 2, 0) : ℝ × ℝ) ∈ bandRect := by norm_num [bandRect]
  have hinj := h.2.2.2.1 0 (1 / 2, 0) hp
  let L : ℝ × ℝ →L[ℝ] Plane × ℝ :=
    (0 : ℝ × ℝ →L[ℝ] Plane).prod ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hf : HasFDerivAt (fun q : ℝ × ℝ => 4 * (q.1 - 1 / 2) ^ 3 + 1 / 2) (0 : ℝ × ℝ →L[ℝ] ℝ)
      (1 / 2, 0) := by
    have e := (((hasFDerivAt_fst (𝕜 := ℝ) (p := ((1 / 2, 0) : ℝ × ℝ))).sub_const (1 / 2)).pow
      3).const_mul 4 |>.add_const (1 / 2)
    simpa using e
  have hL : HasFDerivAt
      (fun p : ℝ × ℝ => segBand 0 1 0 (4 * (p.1 - 1 / 2) ^ 3 + 1 / 2, p.2)) L (1 / 2, 0) := by
    have h1 : HasFDerivAt
        (fun q : ℝ × ℝ => pt ((1 - (4 * (q.1 - 1 / 2) ^ 3 + 1 / 2)) * 0 +
          (4 * (q.1 - 1 / 2) ^ 3 + 1 / 2) * 1)) (0 : ℝ × ℝ →L[ℝ] Plane) (1 / 2, 0) := by
      simpa [pt] using hf.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => (0 : ℝ) + q.2 / 4)
        ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1 / 2, 0) := by
      simpa [div_eq_inv_mul] using (hasFDerivAt_snd (𝕜 := ℝ) (p := ((1 / 2, 0) : ℝ × ℝ))).const_mul
        (4⁻¹ : ℝ)
    exact h1.prodMk h2
  have hM : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun p : ℝ × ℝ => segBand 0 1 0 (4 * (p.1 - 1 / 2) ^ 3 + 1 / 2, p.2)) (1 / 2, 0) L := by
    rw [← modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hL.hasMFDerivAt
  rw [mfderivWithin_eq_mfderiv (HalfPlaneBand.uniqueMDiffOn_bandRect _ hp)
    hM.mdifferentiableAt, hM.mfderiv] at hinj
  have e : ((1, 0) : ℝ × ℝ) = 0 := hinj (show L (1, 0) = L 0 by simp [L])
  exact one_ne_zero (congrArg Prod.fst e)

/-- An arc must end at punctures: without punctures every link consists of closed bands. -/
theorem link_without_punctures (L : Link (∅ : Set Sbar)) :
    ∃ (n : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ),
      IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c ∧ L.1 = bandSet c := by
  obtain ⟨n, m, c, a, h, hL⟩ := L.2
  obtain ⟨h1, -, -, -, -, hend, -⟩ := h
  refine ⟨n, c, h1, hL.trans ?_⟩
  have : IsEmpty (Fin m) := ⟨fun j =>
    ((hend j (0, 0) (by simp [bandRect])).2 (.inl rfl) : _ ∈ (∅ : Set Sbar))⟩
  simp [bandSystemSet, arcBandSet]

/-- The closed bands avoiding the punctures are exactly the links without ends: a band family of
the surface gives back a framed link. -/
theorem exists_link_of_isBandFamily {n : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    (h : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c) (hV : ∀ p ∈ bandSet c, p.1 ∉ V) :
    ∃ L : Link V, L.1 = bandSet c := by
  refine ⟨⟨bandSet c, n, 0, c, fun j => j.elim0, ⟨h, hV, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩, ?_⟩, rfl⟩ <;>
  simp [bandSystemSet, arcBandSet]

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- Distinct bands are disjoint and an arc is embedded: the two ends of an arc at one puncture
have different heights. -/
theorem end_heights_ne {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a) {j j' : Fin m} {t t' : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) (ht' : t' ∈ ({0, 1} : Set ℝ)) (hne : j ≠ j' ∨ t ≠ t')
    (he : (a j (t, 0)).1 = (a j' (t', 0)).1) : (a j (t, 0)).2 ≠ (a j' (t', 0)).2 := by
  intro h2
  have hmem : ∀ t ∈ ({0, 1} : Set ℝ), (t, (0 : ℝ)) ∈ bandRect := by
    rintro t (rfl | rfl) <;> simp [bandRect]
  obtain ⟨e1, e2⟩ := h.2.2.2.2.1 j j' _ (hmem t ht) _ (hmem t' ht') (Prod.ext he h2)
  exact hne.elim (· e1) (· (congrArg Prod.fst e2))

/-- Isotopy is reflexive and symmetric. -/
theorem isotopicB_refl_symm (L L' : Link V) :
    L.IsotopicB L ∧ (L.IsotopicB L' → L'.IsotopicB L) := by
  refine ⟨Link.isotopicB_refl L, ?_⟩
  rintro ⟨n, m, c, a, ⟨hc, ha⟩, hP, h0, h1⟩
  refine ⟨n, m, fun u => c (1 - u), fun u => a (1 - u), ⟨fun i => ?_, fun j => ?_⟩,
    fun u hu => hP _ ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simpa using h1, by simpa using h0⟩
  · exact (hc i).comp (contMDiff_iff_contDiff.2
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
  · exact (ha j).comp (contMDiff_iff_contDiff.2
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)).contMDiffOn
      fun p hp => ⟨mem_univ _, hp.2⟩

/-- Isotopy moves a link to other heights. -/
theorem segLink_isotopicB {a b : ℝ} (hab : a ≠ b) (d d' : ℝ) :
    (segLink hab d).IsotopicB (segLink hab d') := by
  refine ⟨0, 1, fun _ i => i.elim0, fun u _ => segBand a b ((1 - u) * d + u * d'),
    ⟨fun i => i.elim0, fun _ => ContMDiff.contMDiffOn ?_⟩,
    fun u _ => isLinkParam_segBand hab _, ?_, ?_⟩
  · refine ContMDiff.prodMk ?_ ?_
    · exact contMDiff_iff_contDiff.2 (by unfold pt; fun_prop)
    · exact contMDiff_iff_contDiff.2 (by fun_prop)
  all_goals simp [segLink, bandSystemSet, bandSet]

/-- The isotopic links have one class. -/
theorem segLink_class_eq {a b : ℝ} (hab : a ≠ b) :
    LinkClass.mk (segLink hab 0) = LinkClass.mk (segLink hab 5) :=
  Quot.sound (segLink_isotopicB hab 0 5)

/-- Links at different heights are different links. -/
theorem segLink_ne {a b : ℝ} (hab : a ≠ b) : segLink hab 0 ≠ segLink hab 5 := by
  intro h
  have hm : (pt a, (0 : ℝ)) ∈ (segLink hab 0).1 :=
    mem_iUnion.2 ⟨0, (0, 0), by simp [bandRect], by simp [segBand]⟩
  rw [h] at hm
  obtain ⟨_, p, hp, e⟩ := mem_iUnion.1 hm
  have := congrArg Prod.snd e
  simp only [segBand] at this
  linarith [hp.2.1]

/-- The punctures over which a link has points. -/
def meets (L : Link V) : Set Sbar :=
  {v | v ∈ V ∧ ∃ h, (v, h) ∈ L.1}

/-- The punctures met by a parametrised link are the projections of its ends. -/
theorem meets_eq {L : Link V} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a) (hL : L.1 = bandSystemSet c a) :
    meets L = ⋃ j, {(a j (0, 0)).1, (a j (1, 0)).1} := by
  obtain ⟨-, hc, -, -, -, hend, hvert, -, -⟩ := h
  ext v
  simp only [meets, hL, mem_ofPred_eq, mem_iUnion, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hv, t, ht | ht⟩
    · exact absurd hv (hc _ ht)
    obtain ⟨j, x, hx, e⟩ := mem_iUnion.1 ht
    have hv' : (a j x).1 ∈ V := by rw [e]; exact hv
    refine ⟨j, ?_⟩
    rcases (hend j x hx).1 hv' with h0 | h0
    · left
      rw [← hvert j 0 (.inl rfl) x.2 hx.2, ← h0, e]
    · right
      rw [← hvert j 1 (.inr rfl) x.2 hx.2, ← h0, e]
  · rintro ⟨j, rfl | rfl⟩
    · exact ⟨(hend j (0, 0) (by simp [bandRect])).2 (.inl rfl), _,
        .inr (mem_iUnion.2 ⟨j, (0, 0), by simp [bandRect], rfl⟩)⟩
    · exact ⟨(hend j (1, 0) (by simp [bandRect])).2 (.inr rfl), _,
        .inr (mem_iUnion.2 ⟨j, (1, 0), by simp [bandRect], rfl⟩)⟩

/-- For finitely many punctures isotopy keeps the punctures that a link meets. -/
theorem meets_eq_of_isotopicB (hV : V.Finite) {L L' : Link V} (h : L.IsotopicB L') :
    meets L = meets L' := by
  obtain ⟨n, m, c, a, ⟨-, ha⟩, hP, h0, h1⟩ := h
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  rw [meets_eq (hP 0 h01.1) h0, meets_eq (hP 1 h01.2) h1]
  have key : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (a 0 j (t, 0)).1 = (a 1 j (t, 0)).1 := by
    intro j t ht
    have hmem : (t, (0 : ℝ)) ∈ bandRect := by
      rcases ht with rfl | rfl <;> simp [bandRect]
    have hcont : ContinuousOn (fun u : ℝ => (a u j (t, 0)).1) (Icc 0 1) :=
      continuous_fst.comp_continuousOn ((ha j).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun u _ => ⟨mem_univ _, hmem⟩)
    exact isPreconnected_Icc.constant_of_mapsTo hV.isDiscrete hcont
      (fun u hu => ((hP u hu).2.2.2.2.2.1 j (t, 0) hmem).2 ht) h01.1 h01.2
  simp only [key _ 0 (.inl rfl), key _ 1 (.inr rfl)]

/-- Classes of links of finitely many punctures remember which punctures are met. -/
theorem meets_eq_of_class_eq (hV : V.Finite) {L L' : Link V}
    (h : LinkClass.mk L = LinkClass.mk L') : meets L = meets L' :=
  congrArg (Quot.lift meets fun _ _ => meets_eq_of_isotopicB hV) h

/-- The arc between two punctures is not isotopic to the empty link, and its class is another
one. -/
theorem segLink_class_ne_empty {a b : ℝ} (hab : a ≠ b) :
    LinkClass.mk (segLink hab 0) ≠ LinkClass.mk (Link.empty _) := by
  intro h
  have hm : pt a ∈ meets (segLink hab 0) := by
    refine ⟨.inl rfl, 0, mem_iUnion.2 ⟨0, (0, 0), by simp [bandRect], by simp [segBand]⟩⟩
  rw [meets_eq_of_class_eq (toFinite _) h] at hm
  exact hm.2.choose_spec

/-- The bands of an arc from `(0, 0)` to `(1, 0)` about height `d` and of one from `(0, 0)` to
`(-1, 0)` about height `d'`. -/
def twoArcs (d d' : ℝ) : Fin 2 → ℝ × ℝ → Plane × ℝ :=
  ![segBand 0 1 d, segBand 0 (-1) d']

/-- Three punctures on a line. -/
abbrev threePunctures : Set Plane :=
  {pt (-1), pt 0, pt 1}

/-- Two arcs that end over one puncture at different heights parametrise a link. -/
theorem isLinkParam_twoArcs {d d' : ℝ} (h : 1 / 2 < |d - d'|) :
    IsLinkParam threePunctures
      (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Plane × ℝ)) (twoArcs d d') := by
  obtain ⟨h1, h2, -⟩ := isLinkParam_empty (V := threePunctures)
  have hb : ∀ j, ∃ b e : ℝ, b ≠ 0 ∧ (b = 1 ∨ b = -1) ∧ twoArcs d d' j = segBand 0 b e := by
    intro j
    fin_cases j
    · exact ⟨1, d, one_ne_zero, .inl rfl, rfl⟩
    · exact ⟨-1, d', by norm_num, .inr rfl, rfl⟩
  have hcross : ∀ p ∈ bandRect, ∀ p' ∈ bandRect,
      segBand 0 1 d p ≠ segBand 0 (-1) d' p' := by
    rintro p ⟨-, hp⟩ p' ⟨-, hp'⟩ e
    have e2 : d + p.2 / 4 = d' + p'.2 / 4 := congrArg Prod.snd e
    rcases lt_abs.1 h with h | h <;> linarith [hp.1, hp.2, hp'.1, hp'.2]
  refine ⟨h1, h2, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' e => ?_, fun j p hp => ?_,
    fun j t _ s _ => ?_, fun j t _ => ?_, by simp [bandSet]⟩
  · obtain ⟨b, e, -, -, he⟩ := hb j
    rw [he]
    exact (contMDiff_segBand 0 b e).contMDiffOn
  · obtain ⟨b, e, hb0, -, he⟩ := hb j
    rw [he]
    exact segBand_mfderivWithin_injective hb0.symm e hp
  · fin_cases j <;> fin_cases j' <;> simp [twoArcs] at e ⊢
    · exact segBand_injective zero_ne_one d e
    · exact hcross p hp p' hp' e
    · exact hcross p' hp' p hp e.symm
    · exact segBand_injective (by norm_num) d' e
  · obtain ⟨b, e, -, hb1, he⟩ := hb j
    rw [he]
    simp only [segBand, mem_insert_iff, mem_singleton_iff, pt_injective.eq_iff]
    have := hp.1.1
    have := hp.1.2
    rcases hb1 with rfl | rfl <;> constructor <;> intro h
    all_goals
      first
        | (rcases h with h | h | h <;>
            first | (left; linarith) | (right; linarith))
        | (rcases h with h | h <;> rw [h] <;> norm_num)
  · obtain ⟨b, e, -, -, he⟩ := hb j
    rw [he]
    rfl
  · obtain ⟨b, e, -, -, he⟩ := hb j
    rw [he]
    intro s _ s' _ hs
    show e + s / 4 < e + s' / 4
    linarith

/-- The link of two arcs at one puncture. -/
def twoLink {d d' : ℝ} (h : 1 / 2 < |d - d'|) : Link threePunctures :=
  ⟨arcBandSet (twoArcs d d'), 0, 2, _, _, isLinkParam_twoArcs h,
    by simp [bandSystemSet, bandSet]⟩

/-- A link may have several arcs, ending over one puncture at different heights. -/
theorem exists_link_two_arcs :
    ∃ L : Link threePunctures, L.1 = arcBandSet (twoArcs 0 5) :=
  ⟨twoLink (by norm_num), rfl⟩

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- A connected part of a link over two punctures lies on an arc between them. -/
theorem exists_arc_ends {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a) {B : Set (Sbar × ℝ)}
    (hB : IsPreconnected B) (hBL : B ⊆ bandSystemSet c a) {P Q : Sbar × ℝ} (hP : P ∈ B)
    (hQ : Q ∈ B) (hPV : P.1 ∈ V) (hQV : Q.1 ∈ V) (hne : P.1 ≠ Q.1) :
    ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), (a j (t, 0)).1 = P.1 ∧ (a j (1 - t, 0)).1 = Q.1 := by
  obtain ⟨hc, hcV, has, -, hinj, hend, hvert, -, hdisj⟩ := h
  rcases hBL hP with hP' | hP'
  · exact absurd hPV (hcV P hP')
  obtain ⟨j, x, hx, hxP⟩ := mem_iUnion.1 hP'
  set W := (⋃ i, band c i) ∪ ⋃ k : {k // k ≠ j}, a k.1 '' bandRect with hW
  have hcomp : ∀ k, IsCompact (a k '' bandRect) := fun k =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (has k).continuousOn
  have hU : IsClosed (a j '' bandRect) := (hcomp j).isClosed
  have hWc : IsClosed W := (isClosed_iUnion_of_finite fun i => (hc.isCompact_band i).isClosed).union
    (isClosed_iUnion_of_finite fun k => (hcomp k.1).isClosed)
  have hband : ∀ y, y ∈ (⋃ i, band c i) → y ∈ bandSet c := by
    intro y hy
    obtain ⟨i, ⟨s, r⟩, ⟨-, hr⟩, rfl⟩ := mem_iUnion.1 hy
    exact ⟨i, s, r, abs_le.2 hr, rfl⟩
  have hcov : B ⊆ a j '' bandRect ∪ W := by
    intro y hy
    rcases hBL hy with hy | hy
    · obtain ⟨i, s, r, hr, rfl⟩ := hy
      exact .inr (.inl (mem_iUnion.2 ⟨i, (s, r), ⟨trivial, abs_le.1 hr⟩, rfl⟩))
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      by_cases hkj : k = j
      · exact .inl (hkj ▸ hk)
      · exact .inr (.inr (mem_iUnion.2 ⟨⟨k, hkj⟩, hk⟩))
  have hempty : a j '' bandRect ∩ W = ∅ := by
    refine eq_empty_of_forall_notMem fun y ⟨hy, hy'⟩ => ?_
    rcases hy' with hy' | hy'
    · exact Set.disjoint_left.1 hdisj (hband y hy') (mem_iUnion.2 ⟨j, hy⟩)
    · obtain ⟨⟨k, hk⟩, p', hp', e'⟩ := mem_iUnion.1 hy'
      obtain ⟨p, hp, e⟩ := hy
      exact hk (hinj j k p hp p' hp' (e.trans e'.symm)).1.symm
  have hBj : B ⊆ a j '' bandRect := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hB _ _ hU hWc hcov
      (by rw [hempty, inter_empty]) with h | h
    · exact h
    · exact absurd ⟨⟨x, hx, hxP⟩, h hP⟩ (hempty ▸ notMem_empty P)
  obtain ⟨y, hy, hyQ⟩ := hBj hQ
  have ht : x.1 = 0 ∨ x.1 = 1 := (hend j x hx).1 (hxP ▸ hPV)
  have ht' : y.1 = 0 ∨ y.1 = 1 := (hend j y hy).1 (hyQ ▸ hQV)
  have e1 : (a j (x.1, 0)).1 = P.1 := (hvert j x.1 ht x.2 hx.2).symm.trans (by rw [← hxP])
  have e2 : (a j (y.1, 0)).1 = Q.1 := (hvert j y.1 ht' y.2 hy.2).symm.trans (by rw [← hyQ])
  refine ⟨j, x.1, ht, e1, ?_⟩
  rcases ht with ht | ht <;> rcases ht' with ht' | ht' <;> rw [ht] at e1 ⊢ <;> rw [ht'] at e2
  · exact absurd (e1.symm.trans e2) hne
  · simpa using e2
  · simpa using e2
  · exact absurd (e1.symm.trans e2) hne

/-- The arc band over a segment is connected. -/
theorem isPreconnected_segBand (a b d : ℝ) : IsPreconnected (segBand a b d '' bandRect) :=
  (isPreconnected_Icc.prod isPreconnected_Icc).image _
    (contMDiff_segBand a b d).continuous.continuousOn

/-- In the link of two arcs about the heights `d` and `d'`, the end at the middle puncture of an
arc to the right is about `d`, of an arc to the left about `d'`. -/
theorem end_height_of_param {d d' : ℝ} (hd : 1 / 2 < |d - d'|) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → Plane × ℝ} {a : Fin m → ℝ × ℝ → Plane × ℝ}
    (h : IsLinkParam threePunctures c a) (hL : arcBandSet (twoArcs d d') = bandSystemSet c a)
    {j : Fin m} {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    ((a j (1 - t, 0)).1 = pt 1 → |(a j (t, 0)).2 - d| ≤ 1 / 4) ∧
      ((a j (1 - t, 0)).1 = pt (-1) → |(a j (t, 0)).2 - d'| ≤ 1 / 4) := by
  have hmem : ∀ r ∈ ({0, 1} : Set ℝ), (r, (0 : ℝ)) ∈ bandRect := by
    rintro r (rfl | rfl) <;> simp [bandRect]
  have ht' : 1 - t ∈ ({0, 1} : Set ℝ) := by
    rcases ht with rfl | rfl <;> simp
  let A : Set (Plane × ℝ) := {y | |y.2 - d| ≤ 1 / 4}
  let B : Set (Plane × ℝ) := {y | |y.2 - d'| ≤ 1 / 4}
  have hAB : ∀ y, y ∈ A → y ∈ B → False := fun y (h1 : |y.2 - d| ≤ 1 / 4)
      (h2 : |y.2 - d'| ≤ 1 / 4) => by
    rcases lt_abs.1 hd with h | h <;>
      linarith [(abs_le.1 h1).1, (abs_le.1 h1).2, (abs_le.1 h2).1, (abs_le.1 h2).2]
  have hside : ∀ y ∈ a j '' bandRect, (y ∈ A ∧ 0 ≤ y.1 0) ∨ (y ∈ B ∧ y.1 0 ≤ 0) := by
    intro y hy
    have hy' : y ∈ arcBandSet (twoArcs d d') := hL ▸ Or.inr (mem_iUnion.2 ⟨j, hy⟩)
    obtain ⟨k, p, ⟨hp, hp'⟩, rfl⟩ := mem_iUnion.1 hy'
    have := hp.1
    have : |p.2 / 4| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hp'.1], by linarith [hp'.2]⟩
    fin_cases k <;> simp [twoArcs, segBand, pt, A, B] <;>
      [exact .inl ⟨by linarith, hp.1⟩; exact .inr ⟨by linarith, hp.1⟩]
  have hconn : IsPreconnected (a j '' bandRect) :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image _ (h.2.2.1 j).continuousOn
  have key := isPreconnected_iff_subset_of_disjoint_closed.1 hconn A B
    (isClosed_le (continuous_snd.sub continuous_const).abs continuous_const)
    (isClosed_le (continuous_snd.sub continuous_const).abs continuous_const)
    (fun y hy => (hside y hy).imp And.left And.left)
    (eq_empty_of_forall_notMem fun y ⟨_, h1, h2⟩ => hAB y h1 h2)
  have hin : a j (t, 0) ∈ a j '' bandRect := ⟨_, hmem t ht, rfl⟩
  have hin' : a j (1 - t, 0) ∈ a j '' bandRect := ⟨_, hmem _ ht', rfl⟩
  rcases key with hl | hl
  · refine ⟨fun _ => hl hin, fun e => ?_⟩
    rcases hside _ hin' with ⟨-, h1⟩ | ⟨h1, -⟩
    · rw [e] at h1
      norm_num [pt] at h1
    · exact (hAB _ (hl hin') h1).elim
  · refine ⟨fun e => ?_, fun _ => hl hin⟩
    rcases hside _ hin' with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact (hAB _ h1 (hl hin')).elim
    · rw [e] at h1
      norm_num [pt] at h1

/-- During an isotopy the arcs stay disjoint, so the order of the heights of their ends at a
puncture stays: two arcs cannot exchange their heights. -/
theorem not_isotopicB_exchanged_heights (L L' : Link threePunctures)
    (hL : L.1 = arcBandSet (twoArcs 0 5)) (hL' : L'.1 = arcBandSet (twoArcs 5 0)) :
    ¬ L.IsotopicB L' := by
  rintro ⟨n, m, c, a, ⟨-, ha⟩, hP, h0, h1⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  rw [hL] at h0
  rw [hL'] at h1
  have hsub : ∀ k, twoArcs 5 0 k '' bandRect ⊆ bandSystemSet (c 1) (a 1) := fun k y hy =>
    h1 ▸ mem_iUnion.2 ⟨k, hy⟩
  obtain ⟨j, t, ht, hj, hj'⟩ := exists_arc_ends (hP 1 h01.2) (isPreconnected_segBand 0 1 5)
    (hsub 0) (P := (pt 0, 5)) (Q := (pt 1, 5))
    ⟨(0, 0), by simp [bandRect], by simp [segBand]⟩ ⟨(1, 0), by simp [bandRect], by simp [segBand]⟩
    (by simp) (by simp) (by simp [pt_injective.eq_iff])
  obtain ⟨k, r, hr, hk, hk'⟩ := exists_arc_ends (hP 1 h01.2) (isPreconnected_segBand 0 (-1) 0)
    (hsub 1) (P := (pt 0, 0)) (Q := (pt (-1), 0))
    ⟨(0, 0), by simp [bandRect], by simp [segBand]⟩ ⟨(1, 0), by simp [bandRect], by simp [segBand]⟩
    (by simp) (by simp) (by simp [pt_injective.eq_iff])
  have hflip : ∀ t ∈ ({0, 1} : Set ℝ), 1 - t ∈ ({0, 1} : Set ℝ) := by
    rintro t (rfl | rfl) <;> simp
  have hmem : ∀ t ∈ ({0, 1} : Set ℝ), (t, (0 : ℝ)) ∈ bandRect := by
    rintro t (rfl | rfl) <;> simp [bandRect]
  have hcont : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ContinuousOn (fun u : ℝ => a u j (t, 0)) (Icc 0 1) :=
    fun j t ht => (ha j).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn fun u _ => ⟨mem_univ _, hmem t ht⟩
  have hfix : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      (a u j (t, 0)).1 = (a 1 j (t, 0)).1 := fun j t ht u hu =>
    isPreconnected_Icc.constant_of_mapsTo (toFinite threePunctures).isDiscrete
      (continuous_fst.comp_continuousOn (hcont j t ht))
      (fun v hv => ((hP v hv).2.2.2.2.2.1 j (t, 0) (hmem t ht)).2 ht) hu h01.2
  have low0 := abs_le.1 ((end_height_of_param (by norm_num) (hP 0 h01.1) h0 ht).1
    ((hfix j _ (hflip t ht) 0 h01.1).trans hj'))
  have high0 := abs_le.1 ((end_height_of_param (by norm_num) (hP 0 h01.1) h0 hr).2
    ((hfix k _ (hflip r hr) 0 h01.1).trans hk'))
  have high1 := abs_le.1 ((end_height_of_param (by norm_num) (hP 1 h01.2) h1 ht).1 hj')
  have low1 := abs_le.1 ((end_height_of_param (by norm_num) (hP 1 h01.2) h1 hr).2 hk')
  have hne : j ≠ k := by
    rintro rfl
    rcases ht with rfl | rfl <;> rcases hr with rfl | rfl <;> norm_num at hj' hk'
    · exact absurd (pt_injective (hj'.symm.trans hk')) (by norm_num)
    · exact absurd (pt_injective (hj.symm.trans hk')) (by norm_num)
    · exact absurd (pt_injective (hj.symm.trans hk')) (by norm_num)
    · exact absurd (pt_injective (hj'.symm.trans hk')) (by norm_num)
  obtain ⟨u, hu, hu'⟩ := isPreconnected_Icc.intermediate_value h01.1 h01.2
    ((continuous_snd.comp_continuousOn (hcont j t ht)).sub
      (continuous_snd.comp_continuousOn (hcont k r hr)))
    (show (0 : ℝ) ∈ Icc ((a 0 j (t, 0)).2 - (a 0 k (r, 0)).2)
      ((a 1 j (t, 0)).2 - (a 1 k (r, 0)).2) by constructor <;> linarith)
  exact end_heights_ne (hP u hu) ht hr (.inl hne)
    ((hfix j t ht u hu).trans (hj.trans (hk.symm.trans (hfix k r hr u hu).symm)))
    (sub_eq_zero.1 hu')

/-- Stacking respects isotopy in each argument, so it is an operation on classes, associative,
with the class of the empty link as its unit on both sides. -/
theorem exists_stack_on_classes :
    ∃ op : RogerYang.LinkClass V → RogerYang.LinkClass V → RogerYang.LinkClass V,
      (∀ L L' : Link V, op (RogerYang.LinkClass.mk L) (RogerYang.LinkClass.mk L') =
        RogerYang.LinkClass.mk (L.stack L')) ∧
      (∀ x y z, op (op x y) z = op x (op y z)) ∧
      ∀ x, op (RogerYang.LinkClass.mk (Link.empty V)) x = x ∧
        op x (RogerYang.LinkClass.mk (Link.empty V)) = x :=
  let _ : Monoid (RogerYang.LinkClass V) := RogerYang.LinkClass.monoid
  ⟨(· * ·), fun _ _ => rfl, mul_assoc, fun x => ⟨one_mul x, mul_one x⟩⟩

/-! ### More arcs -/

/-- **An arc may return to its puncture**: the plane with one puncture has a link with an end over
it at the height `-1` and another at the height `1`. -/
theorem exists_link_returning_arc :
    ∃ L : Link ({RogerYang.Plane.point 0 0} : Set Plane),
      (RogerYang.Plane.point 0 0, (-1 : ℝ)) ∈ L.1 ∧ (RogerYang.Plane.point 0 0, (1 : ℝ)) ∈ L.1 ∧
        (RogerYang.Plane.point 0 0, (0 : ℝ)) ∉ L.1 := by
  have h0 : Monogon.monogonHeight 0 = -1 := by
    simp [Monogon.monogonHeight, Real.smoothTransition.zero_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0)]
  have h1 : Monogon.monogonHeight (2 * Real.pi) = 1 := by
    rw [Monogon.monogonHeight, Real.smoothTransition.one_of_one_le (by linarith [Real.pi_gt_three])]
    norm_num
  refine ⟨⟨_, 0, 1, _, _, Monogon.isLinkParam_monogon, rfl⟩,
    .inr (mem_iUnion.2 ⟨0, (0, 0), by simp [bandRect], ?_⟩),
    .inr (mem_iUnion.2 ⟨0, (1, 0), by simp [bandRect], ?_⟩), ?_⟩
  · simp [Monogon.monogon, Monogon.band, Monogon.pos, h0]
  · simp [Monogon.monogon, Monogon.band, Monogon.pos, h1]
  · rintro (⟨i, -⟩ | h)
    · exact i.elim0
    obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 h
    have hh := congrArg Prod.snd e
    rcases (Monogon.isLinkParam_monogon.2.2.2.2.2.1 j p hp).1 (by rw [e]; rfl) with ht | ht <;>
      simp [Monogon.monogon, Monogon.band, ht, h0, h1] at hh <;> linarith [hp.2.1, hp.2.2]

/-- **An arc moves along the surface**: the vertical bands over the segment from `(0, 0)` to
`(1, 0)` and over the arch `y = x (1 - x)` between these punctures are isotopic. -/
theorem exists_isotopicB_arcs :
    ∃ L L' : Link ({RogerYang.Plane.point 0 0, RogerYang.Plane.point 1 0} : Set Plane),
      L.1 = RogerYang.Plane.graphBand (fun _ => 0) (fun _ => 0) 0 1 '' bandRect ∧
      L'.1 = RogerYang.Plane.graphBand (fun x => x * (1 - x)) (fun _ => 0) 0 1 '' bandRect ∧
        L.IsotopicB L' := by
  have hP (u : ℝ) : IsLinkParam ({RogerYang.Plane.point 0 0, RogerYang.Plane.point 1 0} : Set Plane)
      (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Plane × ℝ)) fun _ : Fin 1 =>
        RogerYang.Plane.graphBand (fun x => u * (x * (1 - x))) (fun _ => 0) 0 1 := by
    refine RogerYang.Plane.isLinkParam_graphBand (by fun_prop) contDiff_const zero_ne_one
      fun t _ => ?_
    simp only [mem_insert_iff, mem_singleton_iff, RogerYang.Plane.point_eq_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      exacts [.inl (by linarith), .inr (by linarith)]
    · rintro (rfl | rfl) <;> simp
  refine ⟨⟨_, 0, 1, _, _, hP 0, rfl⟩, ⟨_, 0, 1, _, _, hP 1, rfl⟩, ?_, ?_, 0, 1,
    fun _ i => i.elim0, _, ⟨fun i => i.elim0, fun _ => ContMDiff.contMDiffOn ?_⟩,
    fun u _ => hP u, rfl, rfl⟩
  · simp [bandSystemSet, bandSet, arcBandSet, iUnion_const]
  · simp [bandSystemSet, bandSet, arcBandSet, iUnion_const]
  · refine contMDiff_iff_contDiff.2 ?_ |>.prodMk (contMDiff_iff_contDiff.2 (by fun_prop))
    exact RogerYang.Plane.contDiff_point (by fun_prop) (by fun_prop)

/-! ### Framed knots -/

/-- **Example, a framed knot**: the vertical ring of radius `2` around the puncture at the origin
parametrises a link with one closed component and no arc. -/
theorem isLinkParam_knot :
    IsLinkParam ({RogerYang.Plane.point 0 0} : Set Plane)
      (fun _ : Fin 1 => RogerYang.Plane.ringBand fun _ => 2)
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → Plane × ℝ)) :=
  RogerYang.Plane.isLinkParam_ringBand_origin

/-- **A failure**: the same ring is no knot when one of its points lies over a puncture. -/
theorem not_isLinkParam_knot_through_puncture :
    ¬ IsLinkParam ({RogerYang.Plane.point 2 0} : Set Plane)
      (fun _ : Fin 1 => RogerYang.Plane.ringBand fun _ => 2)
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → Plane × ℝ)) :=
  RogerYang.Plane.not_isLinkParam_ringBand_point

/-- **A knot with an arc**: the ring of radius `2` and the band over a segment of a half-line from
its centre are components of one link exactly when the segment misses the circle of radius `2`. -/
theorem isLinkParam_knot_arc_iff {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsLinkParam ({pt a, pt b} : Set Plane) (fun _ : Fin 1 => RogerYang.Plane.ringBand fun _ => 2)
      (fun _ : Fin 1 => segBand a b 0) ↔ b < 2 ∨ 2 < a := by
  have hring : ∀ s t x : ℝ, 0 ≤ x → (RogerYang.Plane.ringBand (fun _ => 2) (s, t)).1 = pt x →
      x = 2 := by
    intro s t x hx h
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    simp [RogerYang.Plane.ringBand, RogerYang.Plane.point, pt] at h0 h1
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rw [h1] at this
    nlinarith
  constructor
  · intro h
    by_contra! hn
    have hb : 0 < b - a := sub_pos.2 hab
    have hp : RogerYang.Plane.ringBand (fun _ => 2) (0, 0) ∈
        bandSet fun _ : Fin 1 => RogerYang.Plane.ringBand fun _ => 2 := ⟨0, 0, 0, by simp, rfl⟩
    refine Set.disjoint_left.1 h.2.2.2.2.2.2.2.2 hp
      (mem_iUnion.2 ⟨0, ((2 - a) / (b - a), 0), ⟨⟨div_nonneg (by linarith) hb.le,
        (div_le_one hb).2 (by linarith)⟩, by simp⟩, ?_⟩)
    refine Prod.ext ?_ (by simp [segBand, RogerYang.Plane.ringBand])
    have e : (1 - (2 - a) / (b - a)) * a + (2 - a) / (b - a) * b = 2 := by
      field_simp
      ring
    ext i
    fin_cases i <;> simp [segBand, e, pt, RogerYang.Plane.ringBand, RogerYang.Plane.point]
  · intro h
    obtain ⟨-, -, h3, h4, h5, h6, h7, h8, -⟩ := isLinkParam_segBand hab.ne 0
    have hoff : ∀ x ∈ Icc a b, x ≠ 2 := by
      rintro _ hx rfl
      rcases h with h | h <;> linarith [hx.1, hx.2]
    refine ⟨RogerYang.Plane.isBandFamily_ringBand contDiff_const fun _ => two_pos, ?_, h3, h4, h5,
      h6, h7, h8, Set.disjoint_left.2 ?_⟩
    · rintro _ ⟨_, s, t, -, rfl⟩ (hp | hp)
      · exact hoff a (left_mem_Icc.2 hab.le) (hring s t a ha hp)
      · exact hoff b (right_mem_Icc.2 hab.le) (hring s t b (ha.trans hab.le) hp)
    · rintro _ ⟨_, s, t, -, rfl⟩ hp
      obtain ⟨_, q, hq, e⟩ := mem_iUnion.1 hp
      have hx : (1 - q.1) * a + q.1 * b ∈ Icc a b := by
        constructor <;> nlinarith [hq.1.1, hq.1.2]
      exact hoff _ hx (hring s t _ (ha.trans hx.1) (congrArg Prod.fst e).symm)

/-- The knot is a link off the line over the puncture, in another class than the empty link. -/
theorem exists_knot_link :
    ∃ L : Link ({RogerYang.Plane.point 0 0} : Set Plane),
      L.1 = bandSet (fun _ : Fin 1 => RogerYang.Plane.ringBand fun _ => 2) ∧
        LinkClass.mk L ≠ LinkClass.mk (Link.empty _) := by
  obtain ⟨L, h1, -, h2⟩ := RogerYang.Plane.exists_knot
  exact ⟨L, h1, h2⟩

/-- Closed components are allowed: some link is not empty and misses the line over the puncture. -/
theorem exists_nonempty_link_off_puncture :
    ∃ L : Link ({!₂[0, 0]} : Set Plane), L.1.Nonempty ∧ ∀ p ∈ L.1, p.1 ≠ !₂[0, 0] := by
  obtain ⟨L, h1, h2, -⟩ := RogerYang.Plane.exists_knot
  refine ⟨L, ⟨RogerYang.Plane.ringBand (fun _ => 2) (0, 0), ?_⟩, ?_⟩
  · rw [h1]
    exact ⟨0, 0, 0, by simp, rfl⟩
  · exact h2

/-- The vertical ring of any radius around the puncture is a framed knot. -/
theorem isLinkParam_ring {ρ : ℝ} (hρ : 0 < ρ) :
    IsLinkParam ({RogerYang.Plane.point 0 0} : Set Plane)
      (fun _ : Fin 1 => RogerYang.Plane.ringBand fun _ => ρ)
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → Plane × ℝ)) := by
  refine ⟨RogerYang.Plane.isBandFamily_ringBand contDiff_const fun _ => hρ, ?_, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    by simp [arcBandSet]⟩
  rintro p ⟨i, s, t, -, rfl⟩ h
  obtain ⟨hc, hs⟩ := RogerYang.Plane.point_eq_iff.1 (mem_singleton_iff.1 h)
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  rw [(mul_eq_zero.1 hs).resolve_left hρ.ne', (mul_eq_zero.1 hc).resolve_left hρ.ne'] at this
  norm_num at this

/-- **An isotopy along the surface**: the rings of two radii around the puncture are isotopic,
although no point of the one lies over a point of the other. -/
theorem exists_isotopicB_rings {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hne : r ≠ r') :
    ∃ L L' : Link ({RogerYang.Plane.point 0 0} : Set Plane),
      L.1 = bandSet (fun _ : Fin 1 => RogerYang.Plane.ringBand fun _ => r) ∧
      L'.1 = bandSet (fun _ : Fin 1 => RogerYang.Plane.ringBand fun _ => r') ∧
      Disjoint (Prod.fst '' L.1) (Prod.fst '' L'.1) ∧ L.IsotopicB L' := by
  have e : ∀ ρ : ℝ, bandSystemSet (fun _ : Fin 1 => RogerYang.Plane.ringBand fun _ => ρ)
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → Plane × ℝ)) =
        bandSet fun _ : Fin 1 => RogerYang.Plane.ringBand fun _ => ρ := fun ρ => by
    simp [bandSystemSet, arcBandSet]
  refine ⟨⟨_, 1, 0, _, _, isLinkParam_ring hr, (e r).symm⟩,
    ⟨_, 1, 0, _, _, isLinkParam_ring hr', (e r').symm⟩, rfl, rfl, Set.disjoint_left.2 ?_, 1, 0,
    fun u _ => RogerYang.Plane.ringBand fun _ => (1 - u) * r + u * r', fun _ j => j.elim0,
    ⟨fun _ => ?_, fun j => j.elim0⟩, fun u hu => isLinkParam_ring ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨_, s, t, -, rfl⟩, rfl⟩ ⟨_, ⟨_, s', t', -, rfl⟩, h⟩
    obtain ⟨hc, hs⟩ := RogerYang.Plane.point_eq_iff.1 h
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * s')
    have : r' ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * h1 - r' ^ 2 * h2 +
        (r' * Real.cos (2 * Real.pi * s') + r * Real.cos (2 * Real.pi * s)) * hc +
        (r' * Real.sin (2 * Real.pi * s') + r * Real.sin (2 * Real.pi * s)) * hs
    exact hne (((sq_eq_sq₀ hr'.le hr.le).1 this).symm)
  · refine contMDiff_iff_contDiff.2 ?_ |>.prodMk (contMDiff_iff_contDiff.2 (by fun_prop))
    exact RogerYang.Plane.contDiff_point (by fun_prop) (by fun_prop)
  · rcases hu.1.eq_or_lt with rfl | h0
    · simpa using hr
    · nlinarith [hu.2, mul_pos h0 hr', mul_nonneg (sub_nonneg.2 hu.2) hr.le]
  · simp [e]
  · simp [e]

/-! ### Knots and punctures -/

section Across

open SqrtSection

/-- The complex coordinate of the plane with the origin `(3, 0)`. -/
def coord (p : Plane × ℝ) : ℂ :=
  ⟨p.1 0 - 3, p.1 1⟩

/-- The coordinate is continuous. -/
theorem continuous_coord : Continuous coord := by
  have h : Continuous fun p : Plane × ℝ => ((p.1 0 - 3, p.1 1) : ℝ × ℝ) := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp h

/-- A continuous square root of a function is carried along an isotopy of knots on which the
function has no zeros. -/
theorem hasSqrtOn_bandSet {u : Plane × ℝ → ℂ} (hu : Continuous u) {n : ℕ}
    {c : ℝ → Fin n → ℝ × ℝ → Plane × ℝ} (hc : ∀ i, Continuous fun q : ℝ × ℝ × ℝ => c q.1 i q.2)
    (hb : ∀ v ∈ Icc (0 : ℝ) 1, IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) (c v))
    (h0 : ∀ v ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSet (c v), u p ≠ 0)
    (h : HasSqrtOn u (bandSet (c 0))) : HasSqrtOn u (bandSet (c 1)) := by
  let v (q : ℝ × ℝ × ℝ) : ℝ := projIcc 0 1 zero_le_one q.1
  let t (q : ℝ × ℝ × ℝ) : ℝ := projIcc (-1) 1 (by norm_num) q.2.2
  have hv q : v q ∈ Icc (0 : ℝ) 1 := Subtype.prop _
  have ht q : |t q| ≤ 1 := abs_le.2 (Subtype.prop (projIcc (-1 : ℝ) 1 (by norm_num) q.2.2))
  have hne i q : u (c (v q) i (q.2.1, t q)) ≠ 0 := h0 _ (hv q) _ ⟨i, _, _, ht q, rfl⟩
  have hcu i : Continuous fun q : ℝ × ℝ × ℝ => u (c (v q) i (q.2.1, t q)) :=
    hu.comp ((hc i).comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (v q, q.2.1, t q)))
  choose S hS using fun i => exists_continuousMap_sq_eq ⟨_, hcu i⟩ (hne i)
  simp only [ContinuousMap.coe_mk] at hS
  have hper i q : S i (q.1, q.2.1 + 1, q.2.2) = S i q := by
    obtain ⟨κ, hκ, e⟩ := IsSqrtOn.exists_sign (u := fun q => u (c (v q) i (q.2.1, t q)))
      (σ := fun q => S i (q.1, q.2.1 + 1, q.2.2)) (σ' := S i) (Y := univ)
      ⟨(by fun_prop : Continuous _).continuousOn, fun q _ => (hS i _).trans
        (congrArg u ((hb _ (hv q)).2.1 i _ _))⟩
      ⟨(S i).continuous.continuousOn, fun q _ => hS i q⟩ isPreconnected_univ fun q _ => hne i q
    rcases hκ with rfl | rfl
    · simpa using e (mem_univ q)
    · have hv0 s : v (0, s, 0) = 0 := by simp [v]
      have ht0 s : t (0, s, 0) = 0 := by simp [t, projIcc_of_mem]
      exact absurd h (not_hasSqrtOn_of_antiperiodic (γ := fun s => c 0 i (s, 0))
        (w := fun s => S i (0, s, 0))
        ((hc i).comp (by fun_prop : Continuous fun s : ℝ => ((0, s, 0) : ℝ × ℝ × ℝ)))
        (fun s => ⟨i, s, 0, by simp, rfl⟩) (fun s => (hb 0 (by simp)).2.1 i s 0) (by fun_prop)
        (fun s => by rw [hS, hv0, ht0]) (fun s => by simpa using e (mem_univ (0, s, 0)))
        fun s => h0 0 (by simp) _ ⟨i, s, 0, by simp, rfl⟩)
  have hint i (r x : ℝ) (k : ℤ) : S i (1, r + k, x) = S i (1, r, x) := by
    simpa using (show Function.Periodic (fun r => S i (1, r, x)) 1 from
      fun r => hper i (1, r, x)).int_mul k r
  let f (q : {q : Fin n × ℝ × ℝ // |q.2.2| ≤ 1}) : Plane × ℝ := c 1 q.1.1 q.1.2
  have key : Function.FactorsThrough (fun q => S q.1.1 (1, q.1.2)) f := by
    rintro ⟨⟨i, s, x⟩, hx⟩ ⟨⟨j, s', x'⟩, hx'⟩ e
    obtain ⟨rfl, rfl, k, rfl⟩ := (hb 1 (by simp)).2.2.2.1 i j s x s' x' hx hx' e
    exact (hint i s x k).symm
  refine ⟨Function.extend f (fun q => S q.1.1 (1, q.1.2)) 0, ?_, ?_⟩
  · rw [bandSet_eq_iUnion]
    refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun i => ((hb 1 (by simp)).isCompact_band i).isClosed) fun i => ?_
    rw [(hb 1 (by simp)).band_eq_image_Icc]
    exact continuousOn_image_of_comp (isCompact_Icc.prod isCompact_Icc)
      ((hb 1 (by simp)).continuous i).continuousOn
      ((by fun_prop : Continuous fun p : ℝ × ℝ => S i (1, p)).continuousOn.congr
        fun p hp => key.extend_apply 0 ⟨(i, p), abs_le.2 hp.2⟩)
  · rintro _ ⟨i, s, x, hx, rfl⟩
    rw [show Function.extend f _ 0 (c 1 i (s, x)) = S i (1, s, x) from
      key.extend_apply 0 ⟨(i, s, x), hx⟩, hS]
    simp [v, t, projIcc_of_mem _ (abs_le.1 hx)]

/-- Off the line over the puncture the coordinate has no zero. -/
theorem coord_ne_zero {p : Plane × ℝ} (hp : p.1 ∉ ({RogerYang.Plane.point 3 0} : Set Plane)) :
    coord p ≠ 0 := by
  refine fun h => hp ?_
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  ext i
  fin_cases i
  · simpa [coord, RogerYang.Plane.point, sub_eq_zero] using h1
  · simpa [coord, RogerYang.Plane.point] using h2

/-- The ring of radius `4` about the origin goes once around the puncture `(3, 0)`. -/
theorem not_hasSqrtOn_ring :
    ¬ HasSqrtOn coord (bandSet fun _ : Fin 1 => RogerYang.Plane.ringBand fun _ => 4) := by
  have hb := RogerYang.Plane.isBandFamily_ringBand (r := fun _ => 4) contDiff_const fun _ => by simp
  let z (s : ℝ) : ℂ := 1 - 3 / 4 * Complex.exp ((-(2 * Real.pi * s) : ℝ) * Complex.I)
  have hz s : z s ∈ Complex.slitPlane := by
    have h := Complex.exp_ofReal_mul_I_re (-(2 * Real.pi * s))
    have := Real.cos_le_one (2 * Real.pi * s)
    refine .inl ?_
    simp only [z, Complex.sub_re, Complex.one_re, Complex.mul_re, h]
    norm_num
    linarith
  let w (s : ℝ) : ℂ := 2 * Complex.exp ((Real.pi * s : ℝ) * Complex.I) *
    Complex.exp (Complex.log (z s) / 2)
  have hw s : w s ^ 2 = coord (RogerYang.Plane.ringBand (fun _ => 4) (s, 0)) := by
    have h1 : Complex.exp ((Real.pi * s : ℝ) * Complex.I) ^ 2 *
        Complex.exp ((-(2 * Real.pi * s) : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      push_cast
      ring
    have h2 : Complex.exp (Complex.log (z s) / 2) ^ 2 = z s := by
      rw [← Complex.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero,
        Complex.exp_log (Complex.slitPlane_ne_zero (hz s))]
    have h3 : coord (RogerYang.Plane.ringBand (fun _ => 4) (s, 0)) =
        4 * Complex.exp ((Real.pi * s : ℝ) * Complex.I) ^ 2 - 3 := by
      rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * ((Real.pi * s : ℝ) * Complex.I) =
        (2 * Real.pi * s : ℝ) * Complex.I by push_cast; ring]
      apply Complex.ext <;> simp [coord, RogerYang.Plane.ringBand, RogerYang.Plane.point,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul]
    rw [h3, mul_pow, h2, mul_pow]
    linear_combination (-3) * h1
  refine not_hasSqrtOn_of_antiperiodic (γ := fun s => RogerYang.Plane.ringBand (fun _ => 4) (s, 0))
    (w := w) ((hb.continuous 0).comp (by fun_prop : Continuous fun s : ℝ => (s, (0 : ℝ))))
    (fun s => ⟨0, s, 0, by simp, rfl⟩) (fun s => hb.2.1 0 s 0) ?_ hw (fun s => ?_)
    fun s => ?_
  · have := Continuous.clog (f := z) (by fun_prop) hz
    fun_prop
  · have h1 : z (s + 1) = z s := by
      refine congrArg (1 - 3 / 4 * ·) (Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩)
      push_cast
      ring
    have h2 : Complex.exp ((Real.pi * (s + 1) : ℝ) * Complex.I) =
        -Complex.exp ((Real.pi * s : ℝ) * Complex.I) := by
      rw [← Complex.exp_add_pi_mul_I]
      push_cast
      ring_nf
    simp only [w, h1, h2]
    ring
  · rw [← hw]
    simp [w]

/-- **A knot cannot be moved across a puncture**: in the plane punctured at `(3, 0)` the rings of
radius `2` and `4` about the origin have different classes. -/
theorem exists_rings_class_ne :
    ∃ L L' : Link ({RogerYang.Plane.point 3 0} : Set Plane),
      L.1 = bandSet (fun _ : Fin 1 => RogerYang.Plane.ringBand fun _ => 2) ∧
      L'.1 = bandSet (fun _ : Fin 1 => RogerYang.Plane.ringBand fun _ => 4) ∧
      LinkClass.mk L ≠ LinkClass.mk L' := by
  have hV (r : ℝ) (hr : r ^ 2 ≠ 9) :
      ∀ p ∈ bandSet (fun _ : Fin 1 => RogerYang.Plane.ringBand fun _ => r),
        p.1 ∉ ({RogerYang.Plane.point 3 0} : Set Plane) := by
    rintro _ ⟨_, s, t, -, rfl⟩ h
    obtain ⟨hc, hs⟩ := RogerYang.Plane.point_eq_iff.1 (mem_singleton_iff.1 h)
    exact hr (by linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * s) +
      (r * Real.cos (2 * Real.pi * s) + 3) * hc + r * Real.sin (2 * Real.pi * s) * hs)
  obtain ⟨L, hL⟩ := exists_link_of_isBandFamily (RogerYang.Plane.isBandFamily_ringBand
    (r := fun _ => 2) contDiff_const fun _ => by simp) (hV 2 (by norm_num))
  obtain ⟨L', hL'⟩ := exists_link_of_isBandFamily (RogerYang.Plane.isBandFamily_ringBand
    (r := fun _ => 4) contDiff_const fun _ => by simp) (hV 4 (by norm_num))
  refine ⟨L, L', hL, hL', fun h => not_hasSqrtOn_ring ?_⟩
  let f (L : Link ({RogerYang.Plane.point 3 0} : Set Plane)) : Prop :=
    (∀ p ∈ L.1, p.1 ∉ ({RogerYang.Plane.point 3 0} : Set Plane)) ∧ HasSqrtOn coord L.1
  have hf : ∀ A B : Link ({RogerYang.Plane.point 3 0} : Set Plane), A.IsotopicB B → f A → f B := by
    rintro A B ⟨n, m, c, a, ⟨hc, -⟩, hP, h0, h1⟩ ⟨hA, hA'⟩
    obtain _ | m := m
    · have e v : bandSystemSet (c v) (a v) = bandSet (c v) := by simp [bandSystemSet, arcBandSet]
      rw [e] at h0 h1
      exact ⟨h1 ▸ (hP 1 (by simp)).2.1, h1 ▸ hasSqrtOn_bandSet continuous_coord
        (fun i => (hc i).continuous) (fun v hv => (hP v hv).1)
        (fun v hv p hp => coord_ne_zero ((hP v hv).2.1 p hp)) (h0 ▸ hA')⟩
    · exact absurd (((hP 0 (by simp)).2.2.2.2.2.1 0 (0, 0) (by simp [bandRect])).2 (.inl rfl))
        (hA _ (h0 ▸ .inr (mem_iUnion.2 ⟨0, (0, 0), by simp [bandRect], rfl⟩)))
  have hf' := congrArg (Quot.lift f fun A B hAB => propext
    ⟨hf A B hAB, hf B A ((isotopicB_refl_symm A B).2 hAB)⟩) h
  refine hL' ▸ ((show f L = f L' from hf').mp ⟨hL ▸ hV 2 (by norm_num), hL ▸ ?_⟩).2
  refine hasSqrtOn_of_neg_mem_slitPlane continuous_coord.continuousOn ?_
  rintro _ ⟨_, s, t, -, rfl⟩
  have := Real.cos_le_one (2 * Real.pi * s)
  refine .inl ?_
  simp [coord, RogerYang.Plane.ringBand, RogerYang.Plane.point]
  linarith

end Across

/-! ### The framing -/

/-- **The framing matters**: the rings around the puncture with `k` and `k'` full twists, an edge of
which is the unit circle, have one class only for `k = k'`. -/
theorem mk_eq_mk_twistedRing_iff {k k' : ℤ} {L L' : Link ({!₂[0, 0]} : Set Plane)}
    (hL : L.1 = bandSet fun _ : Fin 1 => Checks.TwistedRing.twistedRing k)
    (hL' : L'.1 = bandSet fun _ : Fin 1 => Checks.TwistedRing.twistedRing k') :
    LinkClass.mk L = LinkClass.mk L' ↔ k = k' :=
  Checks.RogerYangFraming.mk_eq_mk_twistedRing_iff hL hL'

/-! ### Heights in the unit interval -/

/-- A link lies in the slab over the heights in `(0, 1)`. -/
def InSlab (L : Link V) : Prop :=
  ∀ p ∈ L.1, p.2 ∈ Ioo (0 : ℝ) 1

/-- The links in the slab. -/
abbrev SlabLink (V : Set Sbar) : Type _ :=
  {L : Link V // InSlab L}

/-- Isotopy of links in the slab through links in the slab. -/
def SlabIsotopic (A B : SlabLink V) : Prop :=
  ∃ (n m : ℕ) (c : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ) (a : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ),
    IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) c a ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsLinkParam V (c u) (a u) ∧
      ∀ p ∈ bandSystemSet (c u) (a u), p.2 ∈ Ioo (0 : ℝ) 1) ∧
    A.1.1 = bandSystemSet (c 0) (a 0) ∧ B.1.1 = bandSystemSet (c 1) (a 1)

/-- The family of height changes from the identity to the sigmoid function. -/
def squeeze (u t : ℝ) : ℝ :=
  (1 - Real.smoothTransition u) * t + Real.smoothTransition u * Real.sigmoid t

/-- The family is smooth in the time and the height. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ fun q : ℝ × ℝ => squeeze q.1 q.2 := by
  have h := (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_fst (E := ℝ) (F := ℝ))
  exact ((contDiff_const.sub h).mul contDiff_snd).add
    (h.mul ((contDiff_sigmoid.of_le le_top).comp contDiff_snd))

/-- Every member of the family increases with positive derivative. -/
theorem deriv_squeeze_pos (u t : ℝ) : 0 < deriv (squeeze u) t := by
  have h : HasDerivAt (squeeze u) ((1 - Real.smoothTransition u) +
      Real.smoothTransition u * (Real.sigmoid t * (1 - Real.sigmoid t))) t := by
    exact (((hasDerivAt_id t).const_mul (1 - Real.smoothTransition u)).add
      ((Real.hasDerivAt_sigmoid t).const_mul (Real.smoothTransition u))).congr_deriv (by simp)
  rw [h.deriv]
  have h0 := Real.smoothTransition.nonneg u
  have h1 := Real.smoothTransition.le_one u
  have hs : 0 < Real.sigmoid t * (1 - Real.sigmoid t) :=
    mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))
  rcases h0.lt_or_eq with h0 | h0
  · nlinarith
  · rw [← h0]
    norm_num

/-- The family keeps the interval `(0, 1)`. -/
theorem squeeze_mem_Ioo (u : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    squeeze u t ∈ Ioo (0 : ℝ) 1 := by
  have h0 := Real.smoothTransition.nonneg u
  have h1 := Real.smoothTransition.le_one u
  have := Real.sigmoid_pos t
  have := Real.sigmoid_lt_one t
  obtain ⟨_, _⟩ := ht
  simp only [squeeze]
  rcases h0.lt_or_eq with h0 | h0
  · constructor <;> nlinarith
  · rw [← h0]
    constructor <;> linarith

/-- The family starts at the identity. -/
theorem squeeze_zero : squeeze 0 = id := by
  funext t
  simp [squeeze, Real.smoothTransition.zero]

/-- The family ends at the sigmoid function. -/
theorem squeeze_one : squeeze 1 = Real.sigmoid := by
  funext t
  simp [squeeze, Real.smoothTransition.one]

/-- A member of the family pushes a link to a link. -/
def squeezeLink (u : ℝ) (L : Link V) : Link V :=
  ⟨Prod.map id (squeeze u) '' L.1, by
    obtain ⟨n, m, c, a, h, e⟩ := L.2
    refine ⟨n, m, _, _, h.prodMap_id
      (contDiff_squeeze.comp (contDiff_const.prodMk contDiff_id)) (deriv_squeeze_pos u), ?_⟩
    rw [e, TangleStack.bandSystemSet_comp]
    rfl⟩

/-- A link pushed by the sigmoid function lies in the slab. -/
def toSlab (L : Link V) : SlabLink V :=
  ⟨squeezeLink 1 L, by
    rintro _ ⟨q, -, rfl⟩
    show squeeze 1 q.2 ∈ _
    rw [squeeze_one]
    exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩⟩

/-- Every link is isotopic to one in the slab. -/
theorem isotopicB_toSlab (L : Link V) : L.IsotopicB (toSlab L).1 :=
  Link.isotopicB_push L _ _ contDiff_squeeze deriv_squeeze_pos (by simp [squeeze_zero]) rfl

/-- A link in the slab is isotopic to its image within the slab. -/
theorem slabIsotopic_toSlab (A : SlabLink V) : SlabIsotopic A (toSlab A.1) := by
  obtain ⟨n, m, c, a, h, e⟩ := A.1.2
  refine ⟨n, m, fun u i => Prod.map id (squeeze u) ∘ c i, fun u j => Prod.map id (squeeze u) ∘ a j,
    TangleStack.isSmoothBandDeformation_push h.isSmoothBandDeformation_const contDiff_squeeze,
    fun u _ => ⟨h.prodMap_id (contDiff_squeeze.comp (contDiff_const.prodMk contDiff_id))
      (deriv_squeeze_pos u), ?_⟩, ?_, ?_⟩
  · rw [TangleStack.bandSystemSet_comp, ← e]
    rintro _ ⟨q, hq, rfl⟩
    exact squeeze_mem_Ioo u (A.2 q hq)
  · rw [TangleStack.bandSystemSet_comp, ← e, squeeze_zero, Prod.map_id, image_id]
  · rw [TangleStack.bandSystemSet_comp, ← e]
    rfl

/-- Isotopic links have images that are isotopic within the slab. -/
theorem slabIsotopic_toSlab_toSlab {L L' : Link V} (h : L.IsotopicB L') :
    SlabIsotopic (toSlab L) (toSlab L') := by
  obtain ⟨n, m, c, a, hs, hP, e0, e1⟩ := h
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => squeeze 1 q.2 :=
    contDiff_squeeze.comp (contDiff_const.prodMk contDiff_snd)
  refine ⟨n, m, fun u i => Prod.map id (squeeze 1) ∘ c u i,
    fun u j => Prod.map id (squeeze 1) ∘ a u j,
    TangleStack.isSmoothBandDeformation_push (Hf := fun _ => squeeze 1) hs hc,
    fun u hu => ⟨(hP u hu).prodMap_id (contDiff_squeeze.comp (contDiff_const.prodMk contDiff_id))
      (deriv_squeeze_pos 1), ?_⟩, ?_, ?_⟩
  · rw [TangleStack.bandSystemSet_comp]
    rintro _ ⟨q, -, rfl⟩
    show squeeze 1 q.2 ∈ _
    rw [squeeze_one]
    exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  · rw [TangleStack.bandSystemSet_comp, ← e0]
    rfl
  · rw [TangleStack.bandSystemSet_comp, ← e1]
    rfl

/-- The classes of links with heights in `(0, 1)`, up to isotopy within these heights, are in
bijection with the classes of links, by the inclusion. -/
theorem bijective_slabClasses :
    ∃ f : Quot (SlabIsotopic (V := V)) → RogerYang.LinkClass V,
      (∀ A, f (Quot.mk _ A) = RogerYang.LinkClass.mk A.1) ∧ Function.Bijective f := by
  refine ⟨Quot.map Subtype.val fun A B ⟨n, m, c, a, hs, hP, e⟩ =>
      ⟨n, m, c, a, hs, fun u hu => (hP u hu).1, e⟩, fun _ => rfl,
    Function.bijective_iff_has_inverse.2
      ⟨Quot.map toSlab fun _ _ => slabIsotopic_toSlab_toSlab, ?_, ?_⟩⟩
  · intro x
    induction x using Quot.ind with
    | mk A => exact (Quot.sound (slabIsotopic_toSlab A)).symm
  · intro x
    induction x using Quot.ind with
    | mk L => exact (Quot.sound (isotopicB_toSlab L)).symm

end Skein.RogerYangLinkSanity

end
