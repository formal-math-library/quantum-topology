import Canon.Topology.Knot.Khovanov.Cobordism.Oriented
import Canon.Topology.Knot.Khovanov.Cobordism.Corners.Widening.Agreement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for oriented 1-cobordisms between signed points

* The sign rule: in a cobordism a source point has sign `1` exactly when an arc starts at it,
  a target point has sign `1` exactly when an arc ends at it; source and target have the same
  signed number of points; there is a cobordism from a plus point to a plus point, none from a
  plus point to a minus point, none between infinite sets.
* Classification: up to isomorphism a cobordism is its matching of boundary points, which may
  be any bijection from the points where arcs start to the points where arcs end, together
  with its number of circles.
* The link with `OneCobordism` and `StdCobordism`, which record that normal form: isomorphism
  classes of `(m, n)`-cobordisms correspond to the elements of `StdCobordism m n`, basic ones
  to basic ones, and so there are `(n + m)!` basic `(m, n)`-cobordisms up to isomorphism.
-/

namespace OrientedOneCobordismSanity

open OrientedOneCobordism

section General

variable {K L : Type} {εK : K → ℤˣ} {εL : L → ℤˣ}

/-- Distinct arcs start at distinct boundary points. -/
theorem tail_injective (c : OrientedOneCobordism εK εL) : Function.Injective c.tail :=
  fun a b h => Sum.inl_injective (c.bijective_ends.1 (a₁ := Sum.inl a) (a₂ := Sum.inl b) h)

/-- Distinct arcs end at distinct boundary points. -/
theorem head_injective (c : OrientedOneCobordism εK εL) : Function.Injective c.head :=
  fun a b h => Sum.inr_injective (c.bijective_ends.1 (a₁ := Sum.inr a) (a₂ := Sum.inr b) h)

/-- No boundary point is both the tail of an arc and the head of an arc. -/
theorem tail_ne_head (c : OrientedOneCobordism εK εL) (a b : c.Arc) : c.tail a ≠ c.head b :=
  fun h => Sum.inl_ne_inr (c.bijective_ends.1 (a₁ := Sum.inl a) (a₂ := Sum.inr b) h)

/-- The arcs of a cobordism correspond, by their tails, to the boundary points that are plus
points of the source or minus points of the target. -/
noncomputable def tailEquiv (c : OrientedOneCobordism εK εL) :
    c.Arc ≃ {p : K ⊕ L // Sum.elim εK (-εL) p = 1} :=
  Equiv.ofBijective (fun a => ⟨c.tail a, c.sign_tail a⟩)
    ⟨fun _ _ h => tail_injective c (congrArg Subtype.val h), fun ⟨p, hp⟩ => by
      obtain ⟨a | a, ha⟩ := c.bijective_ends.2 p
      · exact ⟨a, Subtype.ext ha⟩
      · have h := c.sign_head a
        rw [show c.head a = p from ha, hp] at h
        exact absurd h (units_ne_neg_self 1)⟩

/-- The arcs of a cobordism correspond, by their heads, to the boundary points that are minus
points of the source or plus points of the target. -/
noncomputable def headEquiv (c : OrientedOneCobordism εK εL) :
    c.Arc ≃ {p : K ⊕ L // Sum.elim εK (-εL) p = -1} :=
  Equiv.ofBijective (fun a => ⟨c.head a, c.sign_head a⟩)
    ⟨fun _ _ h => head_injective c (congrArg Subtype.val h), fun ⟨p, hp⟩ => by
      obtain ⟨a | a, ha⟩ := c.bijective_ends.2 p
      · have h := c.sign_tail a
        rw [show c.tail a = p from ha, hp] at h
        exact absurd h (neg_units_ne_self 1)
      · exact ⟨a, Subtype.ext ha⟩⟩

/-- The matching of a cobordism: the arc that starts at the boundary point `p` ends at the
boundary point `matching c p`. -/
noncomputable def matching (c : OrientedOneCobordism εK εL) :
    {p : K ⊕ L // Sum.elim εK (-εL) p = 1} ≃ {p : K ⊕ L // Sum.elim εK (-εL) p = -1} :=
  (tailEquiv c).symm.trans (headEquiv c)

/-- The matching sends the tail of every arc to its head. -/
theorem matching_tail (c : OrientedOneCobordism εK εL) (a : c.Arc) :
    (matching c ⟨c.tail a, c.sign_tail a⟩ : K ⊕ L) = c.head a := by
  have h : (tailEquiv c).symm ⟨c.tail a, c.sign_tail a⟩ = a :=
    (tailEquiv c).symm_apply_apply a
  simp only [matching, Equiv.trans_apply, h]
  rfl

/-- The sign rule at the source: a point of the source has sign `1` exactly when an arc starts
at it, so that the arc points upward near it. -/
theorem source_sign_eq_one_iff (c : OrientedOneCobordism εK εL) (k : K) :
    εK k = 1 ↔ ∃ a, c.tail a = Sum.inl k := by
  constructor
  · intro h
    exact ⟨(tailEquiv c).symm ⟨Sum.inl k, h⟩,
      congrArg Subtype.val ((tailEquiv c).apply_symm_apply ⟨Sum.inl k, h⟩)⟩
  · rintro ⟨a, ha⟩
    have h := c.sign_tail a
    rwa [ha] at h

/-- The sign rule at the target: a point of the target has sign `1` exactly when an arc ends at
it, so that the arc points upward near it. -/
theorem target_sign_eq_one_iff (c : OrientedOneCobordism εK εL) (l : L) :
    εL l = 1 ↔ ∃ a, c.head a = Sum.inr l := by
  constructor
  · intro h
    have h' : Sum.elim εK (-εL) (Sum.inr l) = -1 := by simp [h]
    exact ⟨(headEquiv c).symm ⟨Sum.inr l, h'⟩,
      congrArg Subtype.val ((headEquiv c).apply_symm_apply ⟨Sum.inr l, h'⟩)⟩
  · rintro ⟨a, ha⟩
    have h := c.sign_head a
    rw [ha] at h
    exact neg_injective h

/-- The source and the target of a cobordism have the same signed number of points. -/
theorem sum_sign_eq [Fintype K] [Fintype L] (c : OrientedOneCobordism εK εL) :
    ∑ k, (εK k : ℤ) = ∑ l, (εL l : ℤ) := by
  have : Fintype c.Arc := Fintype.ofFinite c.Arc
  have h : ∑ p : K ⊕ L, ((Sum.elim εK (-εL) p : ℤˣ) : ℤ) = 0 := by
    rw [← (Equiv.ofBijective _ c.bijective_ends).sum_comp, Fintype.sum_sum_type]
    simp [c.sign_tail, c.sign_head]
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Units.val_neg, Finset.sum_neg_distrib]
    at h
  linarith

/-- A cobordism has half as many arcs as boundary points. -/
theorem two_mul_card_arc [Finite K] [Finite L] (c : OrientedOneCobordism εK εL) :
    2 * Nat.card c.Arc = Nat.card K + Nat.card L := by
  rw [← Nat.card_sum, ← Nat.card_congr (Equiv.ofBijective _ c.bijective_ends), Nat.card_sum,
    two_mul]

/-- A cobordism is basic exactly when its number of circles is zero. -/
theorem isBasic_iff_card_circle (c : OrientedOneCobordism εK εL) :
    c.IsBasic ↔ Nat.card c.Circle = 0 := by
  rw [IsBasic, Finite.card_eq_zero_iff]

/-- A cobordism with a circle component is not basic. -/
theorem not_isBasic_of_nonempty_circle (c : OrientedOneCobordism εK εL)
    (h : Nonempty c.Circle) : ¬ c.IsBasic :=
  fun hc => hc.false h.some

/-- An isomorphism of cobordisms with the same source and target, the combinatorial form of an
orientation-preserving diffeomorphism that fixes the boundary: bijections between the arcs and
between the circles that keep the tail and the head of every arc. -/
structure Iso (c c' : OrientedOneCobordism εK εL) where
  /-- The bijection between the arcs. -/
  arc : c.Arc ≃ c'.Arc
  /-- The bijection between the circles. -/
  circle : c.Circle ≃ c'.Circle
  /-- The bijection keeps the tail of every arc. -/
  tail_arc (a : c.Arc) : c'.tail (arc a) = c.tail a
  /-- The bijection keeps the head of every arc. -/
  head_arc (a : c.Arc) : c'.head (arc a) = c.head a

/-- Classification: two cobordisms are isomorphic exactly when they have the same matching and
the same number of circles. -/
theorem nonempty_iso_iff (c c' : OrientedOneCobordism εK εL) :
    Nonempty (Iso c c') ↔ matching c = matching c' ∧ Nat.card c.Circle = Nat.card c'.Circle := by
  constructor
  · rintro ⟨e⟩
    refine ⟨Equiv.ext fun p => ?_, Nat.card_congr e.circle⟩
    obtain ⟨a, rfl⟩ := (tailEquiv c).surjective p
    have h1 : (matching c (tailEquiv c a) : K ⊕ L) = c.head a := matching_tail c a
    have h2 : (matching c' ⟨c'.tail (e.arc a), c'.sign_tail (e.arc a)⟩ : K ⊕ L) =
        c'.head (e.arc a) := matching_tail c' (e.arc a)
    have h3 : (⟨c'.tail (e.arc a), c'.sign_tail (e.arc a)⟩ :
        {p : K ⊕ L // Sum.elim εK (-εL) p = 1}) = tailEquiv c a := Subtype.ext (e.tail_arc a)
    rw [h3] at h2
    exact Subtype.ext (h1.trans ((e.head_arc a).symm.trans h2.symm))
  · rintro ⟨hm, hc⟩
    obtain ⟨f⟩ := (Finite.card_eq (α := c.Circle) (β := c'.Circle)).1 hc
    refine ⟨⟨(tailEquiv c).trans (tailEquiv c').symm, f, fun a => ?_, fun a => ?_⟩⟩
    · exact congrArg Subtype.val ((tailEquiv c').apply_symm_apply (tailEquiv c a))
    · have h1 : (matching c' (tailEquiv c a) : K ⊕ L) =
          c'.head ((tailEquiv c').symm (tailEquiv c a)) := rfl
      have h2 : (matching c (tailEquiv c a) : K ⊕ L) = c.head a := matching_tail c a
      rw [Equiv.trans_apply, ← h1, ← hm, h2]

variable [Finite K] [Finite L]

/-- The cobordism with a given matching of the boundary points and a given number of
circles. -/
def ofMatching
    (σ : {p : K ⊕ L // Sum.elim εK (-εL) p = 1} ≃ {p : K ⊕ L // Sum.elim εK (-εL) p = -1})
    (k : ℕ) : OrientedOneCobordism εK εL where
  Arc := {p : K ⊕ L // Sum.elim εK (-εL) p = 1}
  Circle := Fin k
  finite_arc := inferInstance
  finite_circle := inferInstance
  tail p := p.1
  head p := (σ p).1
  bijective_ends := by
    constructor
    · rintro (p | p) (q | q) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · have h' := (σ q).2
        rw [← show (p : K ⊕ L) = σ q from h, p.2] at h'
        exact absurd h' (units_ne_neg_self 1)
      · have h' := (σ p).2
        rw [show ((σ p : {p : K ⊕ L // Sum.elim εK (-εL) p = -1}) : K ⊕ L) = q from h, q.2] at h'
        exact absurd h' (units_ne_neg_self 1)
      · exact congrArg Sum.inr (σ.injective (Subtype.ext h))
    · intro p
      rcases Int.units_eq_one_or (Sum.elim εK (-εL) p) with h | h
      · exact ⟨Sum.inl ⟨p, h⟩, rfl⟩
      · exact ⟨Sum.inr (σ.symm ⟨p, h⟩), by simp⟩
  sign_tail p := p.2
  sign_head p := (σ p).2

/-- Every bijection from the points where arcs start to the points where arcs end is the
matching of a cobordism. -/
theorem matching_ofMatching
    (σ : {p : K ⊕ L // Sum.elim εK (-εL) p = 1} ≃ {p : K ⊕ L // Sum.elim εK (-εL) p = -1})
    (k : ℕ) : matching (ofMatching σ k) = σ := by
  refine Equiv.ext fun p => Subtype.ext ?_
  exact matching_tail (ofMatching σ k) p

/-- Every natural number is the number of circles of a cobordism. -/
theorem card_circle_ofMatching
    (σ : {p : K ⊕ L // Sum.elim εK (-εL) p = 1} ≃ {p : K ⊕ L // Sum.elim εK (-εL) p = -1})
    (k : ℕ) : Nat.card (ofMatching σ k).Circle = k :=
  Nat.card_fin k

end General

section Examples

/-- Example: there is a basic cobordism from one plus point to one plus point, a single arc
from the source to the target. -/
theorem exists_isBasic_plus_to_plus :
    ∃ c : OrientedOneCobordism (fun _ : Unit => (1 : ℤˣ)) (fun _ : Unit => (1 : ℤˣ)),
      c.IsBasic ∧ ∀ a, c.tail a = Sum.inl () ∧ c.head a = Sum.inr () := by
  refine ⟨⟨Unit, Empty, inferInstance, inferInstance, fun _ => Sum.inl (), fun _ => Sum.inr (),
    ⟨?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩, (inferInstance : IsEmpty Empty), fun _ => ⟨rfl, rfl⟩⟩
  · rintro (_ | _) (_ | _) h <;> simp_all
  · rintro (_ | _)
    · exact ⟨Sum.inl (), rfl⟩
    · exact ⟨Sum.inr (), rfl⟩

/-- Non-example: no cobordism runs from one plus point to one minus point. -/
theorem isEmpty_plus_to_minus :
    IsEmpty (OrientedOneCobordism (fun _ : Unit => (1 : ℤˣ)) (fun _ : Unit => (-1 : ℤˣ))) := by
  refine ⟨fun c => ?_⟩
  have h := sum_sign_eq c
  simp at h

/-- Non-example: no cobordism runs from one minus point to one plus point. -/
theorem isEmpty_minus_to_plus :
    IsEmpty (OrientedOneCobordism (fun _ : Unit => (-1 : ℤˣ)) (fun _ : Unit => (1 : ℤˣ))) := by
  refine ⟨fun c => ?_⟩
  have h := sum_sign_eq c
  simp at h

/-- Non-example: an infinite set of points is not the boundary of a cobordism, which has
finitely many arcs. -/
theorem isEmpty_of_infinite :
    IsEmpty (OrientedOneCobordism (fun _ : ℕ => (1 : ℤˣ)) (fun _ : ℕ => (1 : ℤˣ))) := by
  refine ⟨fun c => ?_⟩
  have h : Finite (ℕ ⊕ ℕ) := Finite.of_surjective _ c.bijective_ends.2
  exact not_finite (ℕ ⊕ ℕ)

/-- In the standard set of signed points `1` the left point is the plus point and the right
point is the minus point. -/
theorem standardSign_one : standardSign 1 0 = 1 ∧ standardSign 1 1 = -1 :=
  ⟨rfl, rfl⟩

/-- The standard set of signed points `n` has `n` plus points and `n` minus points. -/
theorem card_standardSign (n : ℕ) :
    Nat.card {i // standardSign n i = 1} = n ∧ Nat.card {i // standardSign n i = -1} = n := by
  have h1 : ∀ i : Fin (2 * n), standardSign n i = 1 ↔ (i : ℕ) < n := fun i => by
    by_cases h : (i : ℕ) < n <;> simp [standardSign, h, neg_units_ne_self]
  have h2 : ∀ i : Fin (2 * n), standardSign n i = -1 ↔ ¬ (i : ℕ) < n := fun i => by
    by_cases h : (i : ℕ) < n <;> simp [standardSign, h, units_ne_neg_self]
  have e1 : Fintype.card {i : Fin (2 * n) // (i : ℕ) < n} = n := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt]
    omega
  constructor
  · rw [Nat.card_congr (Equiv.subtypeEquivRight h1), Nat.card_eq_fintype_card, e1]
  · rw [Nat.card_congr (Equiv.subtypeEquivRight h2), Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, e1, Fintype.card_fin]
    omega

/-- An `(m, n)`-cobordism has `n + m` arcs. -/
theorem card_arc_standard {m n : ℕ} (c : Standard m n) : Nat.card c.Arc = n + m := by
  have h := two_mul_card_arc c
  rw [Nat.card_fin, Nat.card_fin] at h
  omega

/-- The source of a `(1, 0)`-cobordism is empty: every arc starts in the target. -/
theorem tail_standard_one_zero (c : Standard 1 0) (a : c.Arc) : ∃ l, c.tail a = Sum.inr l := by
  rcases h : c.tail a with k | l
  · exact absurd k.2 (by omega)
  · exact ⟨l, rfl⟩

end Examples

section Twin

variable {M N : OrientedZeroManifold}

/-- The signs of the points of an `OrientedZeroManifold`. -/
def sgn (M : OrientedZeroManifold) (x : M.Pt) : ℤˣ :=
  bif M.isPlus x then 1 else -1

/-- The points of sign `1` are the plus points. -/
theorem sgn_eq_one_iff (x : M.Pt) : sgn M x = 1 ↔ M.isPlus x = true := by
  cases h : M.isPlus x <;> simp [sgn, h, neg_units_ne_self]

/-- The points of sign `-1` are the minus points. -/
theorem sgn_eq_neg_one_iff (x : M.Pt) : sgn M x = -1 ↔ M.isPlus x = false := by
  cases h : M.isPlus x <;> simp [sgn, h, units_ne_neg_self]

/-- The standard set of signed points `n` is the `OrientedZeroManifold` `n` with its signs. -/
theorem sgn_std (n : ℕ) : sgn (OrientedZeroManifold.std n) = standardSign n :=
  rfl

/-- The boundary points where arcs start are the tails of `OneCobordism`. -/
def tailEquivTwin (M N : OrientedZeroManifold) :
    {p : M.Pt ⊕ N.Pt // Sum.elim (sgn M) (-sgn N) p = 1} ≃ OneCobordism.Tail M N :=
  Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.subtypeEquivRight fun x => sgn_eq_one_iff x)
    (Equiv.subtypeEquivRight fun y => neg_eq_iff_eq_neg.trans (sgn_eq_neg_one_iff y)))

/-- The boundary points where arcs end are the heads of `OneCobordism`. -/
def headEquivTwin (M N : OrientedZeroManifold) :
    {p : M.Pt ⊕ N.Pt // Sum.elim (sgn M) (-sgn N) p = -1} ≃ OneCobordism.Head M N :=
  Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.subtypeEquivRight fun x => sgn_eq_neg_one_iff x)
    (Equiv.subtypeEquivRight fun y => neg_inj.trans (sgn_eq_one_iff y)))

/-- The normal form of a cobordism: its matching and its number of circles. -/
noncomputable def toOneCobordism (c : OrientedOneCobordism (sgn M) (sgn N)) :
    OneCobordism M N where
  arc := (tailEquivTwin M N).symm.trans ((matching c).trans (headEquivTwin M N))
  circles := Nat.card c.Circle

/-- The cobordism with a given normal form. -/
def ofOneCobordism (c : OneCobordism M N) : OrientedOneCobordism (sgn M) (sgn N) :=
  ofMatching ((tailEquivTwin M N).trans (c.arc.trans (headEquivTwin M N).symm)) c.circles

/-- Every `OneCobordism` is the normal form of a cobordism. -/
theorem toOneCobordism_ofOneCobordism (c : OneCobordism M N) :
    toOneCobordism (ofOneCobordism c) = c := by
  ext1
  · rw [toOneCobordism, ofOneCobordism, matching_ofMatching]
    exact Equiv.ext fun t => by simp
  · exact card_circle_ofMatching _ _

/-- Two cobordisms have the same normal form exactly when they are isomorphic. -/
theorem toOneCobordism_eq_iff (c c' : OrientedOneCobordism (sgn M) (sgn N)) :
    toOneCobordism c = toOneCobordism c' ↔ Nonempty (Iso c c') := by
  rw [nonempty_iso_iff, OneCobordism.ext_iff]
  refine and_congr ⟨fun h => Equiv.ext fun p => (headEquivTwin M N).injective ?_, fun h => ?_⟩
    Iff.rfl
  · have h' := Equiv.congr_fun h (tailEquivTwin M N p)
    simpa [toOneCobordism] using h'
  · simp only [toOneCobordism, h]

/-- A cobordism is basic exactly when its normal form is basic in the sense of
`OneCobordism.IsBasic`: every point of the space of the normal form lies in a component that
meets the boundary. -/
theorem isBasic_iff_toOneCobordism (c : OrientedOneCobordism (sgn M) (sgn N)) :
    c.IsBasic ↔ (toOneCobordism c).IsBasic := by
  rw [OneCobordism.isBasic_iff_circles_eq_zero, isBasic_iff_card_circle]
  rfl

/-- The normal form of an `(m, n)`-cobordism, an element of `StdCobordism m n`. -/
noncomputable def toStd {m n : ℕ} (c : Standard m n) : StdCobordism m n :=
  toOneCobordism (M := OrientedZeroManifold.std n) (N := OrientedZeroManifold.std m) c

/-- The `(m, n)`-cobordism with a given normal form. -/
def ofStd {m n : ℕ} (c : StdCobordism m n) : Standard m n :=
  ofOneCobordism c

/-- Every element of `StdCobordism m n` is the normal form of an `(m, n)`-cobordism. -/
theorem toStd_ofStd {m n : ℕ} (c : StdCobordism m n) : toStd (ofStd c) = c :=
  toOneCobordism_ofOneCobordism c

/-- Two `(m, n)`-cobordisms have the same normal form exactly when they are isomorphic. -/
theorem toStd_eq_iff {m n : ℕ} (c c' : Standard m n) :
    toStd c = toStd c' ↔ Nonempty (Iso c c') :=
  toOneCobordism_eq_iff (M := OrientedZeroManifold.std n) (N := OrientedZeroManifold.std m) c c'

/-- An `(m, n)`-cobordism is basic exactly when its normal form is. -/
theorem isBasic_iff_toStd {m n : ℕ} (c : Standard m n) : c.IsBasic ↔ (toStd c).IsBasic :=
  isBasic_iff_toOneCobordism (M := OrientedZeroManifold.std n)
    (N := OrientedZeroManifold.std m) c

/-- Up to isomorphism there are `(n + m)!` basic `(m, n)`-cobordisms: a list of `(n + m)!`
basic `(m, n)`-cobordisms, no two of them isomorphic, such that every basic `(m, n)`-cobordism
is isomorphic to one of the list. -/
theorem exists_basic_representatives (m n : ℕ) :
    ∃ f : Fin (n + m).factorial → Standard m n, (∀ i, (f i).IsBasic) ∧
      (∀ i j, Nonempty (Iso (f i) (f j)) → i = j) ∧
      ∀ c : Standard m n, c.IsBasic → ∃ i, Nonempty (Iso c (f i)) := by
  have hcard := StdCobordism.nat_card_cob_eq_factorial m n
  have hfin : Finite (StdCobordism.cob m n) :=
    Nat.finite_of_card_ne_zero (hcard ▸ (Nat.factorial_pos _).ne')
  let e : StdCobordism.cob m n ≃ Fin (n + m).factorial := Finite.equivFinOfCardEq hcard
  refine ⟨fun i => ofStd (e.symm i).1, fun i => ?_, fun i j h => ?_, fun c hc => ?_⟩
  · exact (isBasic_iff_toStd _).2 ((toStd_ofStd _).symm ▸ (e.symm i).2)
  · have h' := (toStd_eq_iff _ _).2 h
    rw [toStd_ofStd, toStd_ofStd] at h'
    exact e.symm.injective (Subtype.ext h')
  · refine ⟨e ⟨toStd c, (isBasic_iff_toStd c).1 hc⟩, (toStd_eq_iff _ _).1 ?_⟩
    rw [toStd_ofStd, e.symm_apply_apply]

end Twin

end OrientedOneCobordismSanity
