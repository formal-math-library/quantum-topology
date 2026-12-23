/-
Tests for the twist of the framing of one component of a framed oriented link.
-/
import Canon.Skein.FramingTwistAt
import Canon.Skein.Kauffman.Sanity
import Canon.Lemmas.Skein.FramingTwistAt
import Canon.Lemmas.Skein.FramingTwist
import Canon.Lemmas.Skein.Bracket.Value
import Canon.Lemmas.Skein.BallExistence

/-!
# Tests for `Skein.IsFramingTwistAt`

Throughout, `b` is a framed oriented link with numbered components, `k` one of its components and
`a` an annulus; `Function.update b k a` is the link `b` with `a` in the place of the annulus of
`k`.

* The link with `Skein.IsFramingTwist`: if `a` is the annulus of `k` with one more positive twist, the
  framed link swept out by the new family is obtained from the one swept out by `b` by a positive
  twist of the framing in the sense of `Skein.IsFramingTwist`.
* The oriented link is kept: every centre line of the new family is the centre line of the old
  one with the same number, run in the same direction.  Running the new annulus backwards
  destroys the relation, and running the old and the new annulus backwards keeps it.
* The component is determined: the new annulus is not the old one, and it cannot also be a twist
  of the annulus of another component.
* Values in `ℝ³`: the Gauss linking integral of the two edges of the new annulus is `4π` more
  than that of the two edges of the old one, so the linking number of the two edges grows by
  one; the total framing grows by one, the Kauffman bracket is multiplied by `-A³`, and a
  positive twist is not undone by a positive twist.
* Examples in `ℝ³`: a flat band about a circle of the standard unlink and the band which makes
  one right-handed turn about the same circle, with edges of linking number `0` and `1`; the
  flat band itself, the turned band run backwards, the flat band as a twist of the turned band,
  the turned band in the place of another circle, and an old or new band run twice around its
  circle all fail.
* Such twists are carried along by orientation-preserving embeddings, they exist in every
  oriented 3-manifold, for every number of components and every component, and in no manifold
  of another dimension.  In the Kauffman bracket skein module the class of the new link is
  `-A³` times the class of the old one.
-/

namespace Skein

open scoped Manifold ContDiff

open KauffmanSphere Unlink

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {k : Fin n}
  {a : ℝ × ℝ → M}

/-! ### The link with the twist of the framing of an unoriented framed link -/

/-- **The link with `Skein.IsFramingTwist`.**  If `a` is the annulus of the component `k` of `b`
with one more positive twist, then every framed link swept out by the new family is obtained from
every framed link swept out by `b` by a positive twist of the framing. -/
theorem IsFramingTwistAt.isFramingTwist (h : IsFramingTwistAt o b k a) {L L' : FramedLink I M}
    (hL : (L : Set M) = bandSet b) (hL' : (L' : Set M) = bandSet (Function.update b k a)) :
    IsFramingTwist o L L' := by
  obtain ⟨-, -, -, L₀, L₀', h₀, h₀', ht⟩ := h
  rw [FramedLink.ext (hL.trans h₀.symm), FramedLink.ext (hL'.trans h₀'.symm)]
  exact ht

/-! ### The oriented link is kept -/

/-- **Forgetting the framings, `L⁽¹⁾` and `L` are the same oriented link.**  Every centre line of
the new family is the centre line of the old family with the same number, run in the same
direction. -/
theorem IsFramingTwistAt.exists_strictMono_core (h : IsFramingTwistAt o b k a) (i : Fin n) :
    ∃ ρ : ℝ → ℝ, StrictMono ρ ∧ ∀ s, Function.update b k a i (s, 0) = b i (ρ s, 0) := by
  by_cases hi : i = k
  · subst hi
    simpa using h.2.2.1
  · exact ⟨id, strictMono_id, fun s => by simp [Function.update_of_ne hi]⟩

/-- **The direction of the centre line matters.**  If `a` is the annulus of the component `k`
with one more positive twist, then `a` run backwards is not: its centre line is that of `b k` run
in the other direction. -/
theorem IsFramingTwistAt.not_reverse (h : IsFramingTwistAt o b k a) :
    ¬ IsFramingTwistAt o b k fun p => a (-p.1, p.2) := by
  intro h'
  obtain ⟨ρ, hρ, hc⟩ := h.2.2.1
  obtain ⟨ρ', hρ', hc'⟩ := h'.2.2.1
  refine not_strictMono_of_forall_exists_int (g := fun s => ρ' s - ρ (-s)) (fun s => ?_)
    fun s s' hs => ?_
  · have e : b k (ρ (-s), 0) = b k (ρ' s, 0) := by
      rw [← hc (-s)]
      exact hc' s
    obtain ⟨-, -, m, hm⟩ := h.1.2.2.2.1 k k (ρ (-s)) 0 (ρ' s) 0 (by simp) (by simp) e
    exact ⟨m, by rw [hm]; ring⟩
  · have h1 := hρ' hs
    have h2 : ρ (-s') < ρ (-s) := hρ (by linarith)
    show ρ' s - ρ (-s) < ρ' s' - ρ (-s')
    linarith

/-- **The twist does not depend on the direction of the component.**  If `a` is the annulus of the
component `k` with one more positive twist, the same holds after the annulus of `k` and the
annulus `a` are both run backwards. -/
theorem IsFramingTwistAt.reverse (h : IsFramingTwistAt o b k a) :
    IsFramingTwistAt o (Function.update b k fun p => b k (-p.1, p.2)) k
      fun p => a (-p.1, p.2) := by
  obtain ⟨hb, hb', ⟨ρ, hρ, hc⟩, L, L', hL, hL', ht⟩ := h
  have hb1 : IsBandFamily I (Function.update b k (b k)) := by rwa [Function.update_eq_self]
  refine ⟨hb1.update_reverse, ?_, ⟨fun s => -ρ (-s), fun s s' hs => ?_, fun s => ?_⟩, L, L', ?_,
    ?_, ht⟩
  · rw [Function.update_idem]
    exact hb'.update_reverse
  · have : ρ (-s') < ρ (-s) := hρ (by linarith)
    show -ρ (-s) < -ρ (-s')
    linarith
  · simp [hc]
  · rw [hL, bandSet_update_reverse, Function.update_eq_self]
  · rw [hL', Function.update_idem, bandSet_update_reverse]

/-! ### The component is determined -/

/-- A twist of the framing changes the framed link: the new family does not sweep out the set
swept out by the old one. -/
theorem IsFramingTwistAt.bandSet_ne (h : IsFramingTwistAt o b k a) :
    bandSet (Function.update b k a) ≠ bandSet b := by
  obtain ⟨-, -, -, L, L', hL, hL', ht⟩ := h
  intro e
  exact (isFramingTwist_rightHanded o).2.2 L L' ht (FramedLink.ext (hL.trans (e.symm.trans hL'.symm)))

/-- **No annulus is its own twist.**  The annulus of the component `k` is not the annulus of `k`
with one more positive twist. -/
theorem not_isFramingTwistAt_self (o : Manifold.Orientation I M) (b : Fin n → ℝ × ℝ → M)
    (k : Fin n) : ¬ IsFramingTwistAt o b k (b k) := fun h =>
  h.bandSet_ne (by rw [Function.update_eq_self])

/-- **The twisted component is determined by the new annulus.**  An annulus which is the annulus
of the component `k` with one more positive twist is not also a twist of the annulus of another
component. -/
theorem IsFramingTwistAt.eq_of_isFramingTwistAt {j : Fin n} (h : IsFramingTwistAt o b k a)
    (h' : IsFramingTwistAt o b j a) : j = k := by
  obtain ⟨ρ, -, hρ⟩ := h.2.2.1
  exact h'.2.1.eq_of_update_core_eq (hρ 0)

/-! ### The manifold -/

/-- **Twists of the framing of a component exist only in dimension three.** -/
theorem IsFramingTwistAt.finrank_eq_three (h : IsFramingTwistAt o b k a) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨-, -, -, L, L', -, -, ht⟩ := h
  exact ht.finrank_eq_three

/-- **The framing relation of the Kauffman bracket skein module.**  If `a` is the annulus of the
component `k` of `b` with one more positive twist, then in the Kauffman bracket skein module the
class of the framed link swept out by the new family is `-A³` times the class of the framed link
swept out by `b`. -/
theorem IsFramingTwistAt.skeinModule_mk [T2Space M] (h : IsFramingTwistAt o b k a) (R : Type*)
    [CommRing R] (A : Rˣ) {L L' : FramedLink I M} (hL : (L : Set M) = bandSet b)
    (hL' : (L' : Set M) = bandSet (Function.update b k a)) :
    SkeinModule.mk o R A L' = -((A : R) ^ 3 • SkeinModule.mk o R A L) :=
  SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist o R A (h.isFramingTwist hL hL')

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- **Twists are carried along by orientation-preserving embeddings.**  If `a` is the annulus of
the component `k` of `b` with one more positive twist and `j` is a smooth injective
orientation-preserving map into an oriented manifold, then `j ∘ a` is the annulus of the
component `k` of the image link with one more positive twist. -/
theorem IsFramingTwistAt.comp [T2Space M'] (h : IsFramingTwistAt o b k a) {j : M → M'}
    (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (ho : o.Preserves o' j) :
    IsFramingTwistAt o' (fun i p => j (b i p)) k fun p => j (a p) := by
  obtain ⟨hb, hb', ⟨ρ, hρ, hc⟩, L, L', hL, hL', ht⟩ := h
  have hB := hb.comp_of_preserves hj hinj ho
  have hB' := hb'.comp_of_preserves hj hinj ho
  rw [← update_comp_left] at hB'
  refine ⟨hB, hB', ⟨ρ, hρ, fun s => congrArg j (hc s)⟩, ⟨_, n, _, hB, rfl⟩, ⟨_, n, _, hB', rfl⟩,
    rfl, rfl, ht.image hj hinj ho ?_ ?_⟩
  · show bandSet (fun i p => j (b i p)) = _
    rw [bandSet_comp, hL]
  · show bandSet (Function.update (fun i p => j (b i p)) k fun p => j (a p)) = _
    rw [update_comp_left, bandSet_comp, hL']

end General

/-! ### Values in Euclidean 3-space -/

section Euclidean

open Knot (coords3)

open GaussLinking

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {k : Fin n}
  {a : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **The annulus of `k` wraps once more about its centre line, in the positive direction.**  In
`ℝ³`, if `a` is the annulus of the component `k` of `b` with one more positive twist, then the
Gauss linking integral of the two edges of `a` is `4π` more than the Gauss linking integral of
the two edges of the annulus `b k`: the linking number of the two edges, run in the same
direction, has grown by one. -/
theorem IsFramingTwistAt.gaussLinking_eq
    (h : IsFramingTwistAt (Manifold.Orientation.euclidean 3) b k a) :
    gaussLinking 1 (fun s => coords3 (a (s, 1))) (fun s => coords3 (a (s, -1))) =
      gaussLinking 1 (fun s => coords3 (b k (s, 1))) (fun s => coords3 (b k (s, -1))) +
        4 * Real.pi := by
  obtain ⟨hb, hb', -, L, L', hL, hL', ht⟩ := h
  have h1 := ht.framingIntegral_eq hb hb' hL hL'
  have h2 := framingIntegral_update b k a
  linarith

/-- In `ℝ³` a twist of the framing of one component adds one to the total framing of the link,
the sum of the linking numbers of the two edges of the annuli. -/
theorem IsFramingTwistAt.framing_eq
    (h : IsFramingTwistAt (Manifold.Orientation.euclidean 3) b k a)
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b)
    (hL' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet (Function.update b k a)) :
    L'.framing = L.framing + 1 :=
  KauffmanSphere.IsFramingTwist.framing_eq (h.isFramingTwist hL hL')

/-- **The Kauffman bracket of `L⁽¹⁾`.**  In `ℝ³` a twist of the framing of one component
multiplies the Kauffman bracket of the framed link by `-A³`. -/
theorem IsFramingTwistAt.bracket_eq
    (h : IsFramingTwistAt (Manifold.Orientation.euclidean 3) b k a) {R : Type*} [CommRing R]
    (A : Rˣ) {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b)
    (hL' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet (Function.update b k a)) :
    (L'.bracket A : R) = -(A : R) ^ 3 * L.bracket A :=
  IsFramingTwist.bracket_eq A (h.isFramingTwist hL hL')

/-- **A positive twist is not undone by a positive twist.**  In `ℝ³`, if `a` is the annulus of
the component `k` of `b` with one more positive twist, then the annulus `b k` is not the annulus
`a` of the new link with one more positive twist. -/
theorem IsFramingTwistAt.not_symm
    (h : IsFramingTwistAt (Manifold.Orientation.euclidean 3) b k a) :
    ¬ IsFramingTwistAt (Manifold.Orientation.euclidean 3) (Function.update b k a) k (b k) := by
  intro h'
  have h1 := h.gaussLinking_eq
  have h2 := h'.gaussLinking_eq
  simp only [Function.update_self] at h2
  have hpi := Real.pi_pos
  linarith

end Euclidean

/-! ### Examples in Euclidean 3-space -/

section Examples

open Knot (coords3)

open GaussLinking

/-- **A real example.**  In `ℝ³` take the `n` flat bands about the circles of the standard
unlink, oriented by their parametrisation.  The band about the `i`-th circle which makes one full
right-handed turn about the circle is the annulus of the component `i` with one more positive
twist. -/
theorem isFramingTwistAt_flatBands (n : ℕ) (i : Fin n) :
    IsFramingTwistAt (Manifold.Orientation.euclidean 3) (flatBands n) i (turnedBand i) :=
  ⟨isBandFamily_flatBands n, isBandFamily_update_flatBands n i,
    ⟨id, strictMono_id, fun s => turnedBand_zero n i s⟩,
    ⟨_, n, _, isBandFamily_flatBands n, rfl⟩, ⟨_, n, _, isBandFamily_update_flatBands n i, rfl⟩,
    rfl, rfl, isFramingTwist_update_flatBands n i rfl rfl⟩

/-- **The framings of the example.**  The two edges of a flat band about a circle of the
standard unlink have the Gauss linking integral `0`, and the two edges of the turned band have
the Gauss linking integral `4π`: their linking numbers are `0` and `1`. -/
theorem gaussLinking_turnedBand (n : ℕ) (i : Fin n) :
    gaussLinking 1 (fun s => coords3 (flatBands n i (s, 1)))
        (fun s => coords3 (flatBands n i (s, -1))) = 0 ∧
      gaussLinking 1 (fun s => coords3 (turnedBand i (s, 1)))
        (fun s => coords3 (turnedBand i (s, -1))) = 4 * Real.pi := by
  have h := (isFramingTwistAt_flatBands n i).gaussLinking_eq
  rw [gaussLinking_flatBands, zero_add] at h
  exact ⟨gaussLinking_flatBands n i, h⟩

/-- A flat band is not its own twist. -/
theorem not_isFramingTwistAt_flatBands_self (n : ℕ) (i : Fin n) :
    ¬ IsFramingTwistAt (Manifold.Orientation.euclidean 3) (flatBands n) i (flatBands n i) :=
  not_isFramingTwistAt_self _ _ i

/-- **The turned band run backwards fails.**  It has one more positive twist than the flat band,
but its centre line is the circle run in the other direction. -/
theorem not_isFramingTwistAt_flatBands_reverse (n : ℕ) (i : Fin n) :
    ¬ IsFramingTwistAt (Manifold.Orientation.euclidean 3) (flatBands n) i
      fun p => turnedBand i (-p.1, p.2) :=
  (isFramingTwistAt_flatBands n i).not_reverse

/-- An annulus run twice around is not embedded: a family with such an annulus is no framed
oriented link. -/
theorem not_isBandFamily_update_twice {n : ℕ}
    (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n)
    {a : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (ha : a (0 + 1, 0) = a (0, 0)) :
    ¬ IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Function.update b i fun p => a (2 * p.1, p.2)) := by
  intro h
  have e : Function.update b i (fun p => a (2 * p.1, p.2)) i (0, 0) =
      Function.update b i (fun p => a (2 * p.1, p.2)) i (1 / 2, 0) := by
    simp only [Function.update_self]
    rw [show (2 : ℝ) * 0 = 0 by norm_num, show (2 : ℝ) * (1 / 2) = 0 + 1 by norm_num]
    exact ha.symm
  obtain ⟨-, -, m, hm⟩ := h.2.2.2.1 i i 0 0 (1 / 2) 0 (by simp) (by simp) e
  have h1 : (2 : ℝ) * m = 1 := by linarith
  have h2 : 2 * m = 1 := by exact_mod_cast h1
  omega

/-- **The turned band run twice around fails.**  Its centre line runs along the circle in the
right direction, but twice around, and so it is not an embedded annulus. -/
theorem not_isFramingTwistAt_flatBands_twice (n : ℕ) (i : Fin n) :
    ¬ IsFramingTwistAt (Manifold.Orientation.euclidean 3) (flatBands n) i
      fun p => turnedBand i (2 * p.1, p.2) := fun h =>
  not_isBandFamily_update_twice _ i
    (by simpa using (isBandFamily_update_flatBands n i).2.1 i 0 0) h.2.1

/-- **A flat band run twice around has no twist.**  It sweeps out the flat band, and its centre
line runs along the circle in the right direction, but the annulus that is to be twisted is not
embedded; so the turned band is no twist of it. -/
theorem not_isFramingTwistAt_twice_flatBands (n : ℕ) (i : Fin n) :
    ¬ IsFramingTwistAt (Manifold.Orientation.euclidean 3)
      (Function.update (flatBands n) i fun p => flatBands n i (2 * p.1, p.2)) i
      (turnedBand i) := fun h =>
  not_isBandFamily_update_twice _ i ((isBandFamily_flatBands n).2.1 i 0 0) h.1

/-- **The flat band is not a positive twist of the turned band**: it has one twist less. -/
theorem not_isFramingTwistAt_turnedBand (n : ℕ) (i : Fin n) :
    ¬ IsFramingTwistAt (Manifold.Orientation.euclidean 3)
      (Function.update (flatBands n) i (turnedBand i)) i (flatBands n i) :=
  (isFramingTwistAt_flatBands n i).not_symm

/-- **The turned band about one circle is not a twist of the band about another circle.** -/
theorem not_isFramingTwistAt_flatBands_of_ne (n : ℕ) (i j : Fin n) (hij : j ≠ i) :
    ¬ IsFramingTwistAt (Manifold.Orientation.euclidean 3) (flatBands n) j (turnedBand i) :=
  fun h => hij ((isFramingTwistAt_flatBands n i).eq_of_isFramingTwistAt h)

end Examples

/-! ### Existence in every oriented 3-manifold -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Every oriented 3-manifold has such twists.**  In a Hausdorff oriented manifold of dimension
three with an interior point there are, for every `n` and every `k`, a framed oriented link with
`n` numbered components and an annulus which is the annulus of its component `k` with one more
positive twist. -/
theorem exists_isFramingTwistAt [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {x : M} (hx : I.IsInteriorPoint x) (n : ℕ) (k : Fin n) :
    ∃ (b : Fin n → ℝ × ℝ → M) (a : ℝ × ℝ → M), IsFramingTwistAt o b k a := by
  obtain ⟨φ, h1, h2, h3, -, -⟩ :=
    exists_contMDiff_injective_preserves_disjoint o hE ∅ hx Filter.univ_mem
  exact ⟨_, _, (isFramingTwistAt_flatBands n k).comp h1 h2 h3⟩

end Existence

end Skein
