import Canon.Topology.Knot.KhovanovRozansky.Cobordism
import Canon.Topology.Knot.KhovanovRozansky.Cobordism.Category
import Canon.Models.PantsObjects
import Canon.KhovanovRozansky.OrientationMap
import Canon.Lemmas.KhovanovRozansky.CliffordTorus
import Canon.Lemmas.KhovanovRozansky.TorusTwist
import Canon.Lemmas.KhovanovRozansky.IsotopyCalculus
import Canon.Lemmas.KhovanovRozansky.CircleCorner
import Canon.Lemmas.KhovanovRozansky.CobordismCount
import Canon.Lemmas.KhovanovRozansky.FlatStrip
import Canon.Algebra.Homology.MatrixFactorization.Basic.Sanity
import Mathlib.Logic.Equiv.Bool

/-!
# Tests of the cobordism category with corners of Khovanov and Rozansky

* balanced orientation maps: the maps `(1, -1)` on two points and on the empty set are balanced,
  a map on one point and the map `(1, 1)` are not; a map is balanced exactly when its values add
  up to zero, and then half of the points are minus points; `IsBalanced` agrees with
  `IsBalancedOrientationMap`; on a finite nonempty set no constant map is balanced, and outside
  the source's domain, on an infinite set, every constant map is (an infinite fibre counts `0`),
  `n ↦ (-1) ^ n` on `ℕ` is balanced, and a map on `ℕ` with a single point going to `1` is not;
* the arcs of an object of `Cob_{I,s}`: the arc that starts at a minus point `t` ends at the
  plus point `arcs t`; every bijection from the minus points to the plus points is the arcs of
  an object, and an object is its arcs together with its number of circles; the two objects on
  four points of the saddle have different arcs;
* the forward arc of a point of an object: it contains the point, on an interval it reaches the
  end and not the start, on a circle it is a half circle; in the diameter and in the two
  parallel chords it is the part of the segment in front of the point;
* the shifts of a surface: the cylinder has no shift, the shifts add up along a composition,
  the birth and the death of a circle have the shifts `⟨1⟩{n - 1}`, every saddle and the pair of
  pants have the shifts `⟨1⟩{1 - n}`, and the degree shift sees the genus;
* the factorization `C(N)`: its rank is `2 ^ a * n ^ c` for `a` arcs and `c` circles, for one
  arc it is the factorization of the arc, for one circle it is `A⟨1⟩`, and the order of the
  components in the tensor product changes it by a signed relabelling of the basis only;
* oriented tangles in the ball: the diameter is a tangle through the centre, two parallel
  chords are a tangle on the source of the saddle, and a circle of radius `1 / 2` is a tangle
  without end points; a tangle lies in the ball, meets the sphere exactly in its end points and
  has every point of `I` as an end point, its arcs run from the minus points to the plus points,
  and its closed components are embedded circles in the open ball; no tangle ends inside the
  great circle, two diameters that cross are not a tangle, and neither is a curve with a corner;
* tangle cobordisms: the flat strip over the diameter is one, its half is not, and neither is
  the strip with an extra point off it nor the strip with a third sheet glued to it along a
  segment; the surface is
  closed, lies in a box, meets the bottom and the top of the cylinder in the two tangles and the
  side only over the points of `I`, and is oriented along the bottom by the tangle followed by
  the time; a torus in the interior of the cylinder is a cobordism from the empty tangle to
  itself;
* isotopy of tangle cobordisms: it is an equivalence relation: a cobordism is isotopic to
  itself, the inverses of the homeomorphisms of an isotopy make up an isotopy back, and two
  isotopies compose; there are isotopic cobordisms from the diameter to itself; isotopic
  cobordisms have homeomorphic surfaces, and the end of an isotopy fixes the boundary of the
  cylinder; the empty surface is not isotopic to the torus; the torus and the torus turned by a
  quarter in the plane of the first and the third coordinate are different surfaces, and each is
  isotopic to the other, by twists that do not move the boundary of the cylinder: among the
  classes under isotopy the two tori give one class, and the empty surface another.
-/

namespace KhovanovRozansky.CobordismSanity

universe u

open OneCobordism TwoCobordism CobordismObjects PantsObjects MvPolynomial

variable {I : Type} [Fintype I]

/-- Link. The balanced maps of `IsBalanced` are the balanced orientation maps of
`IsBalancedOrientationMap`. -/
theorem isBalanced_iff_isBalancedOrientationMap (s : I → ℤˣ) :
    IsBalanced s ↔ IsBalancedOrientationMap s := by
  rw [IsBalanced, IsBalancedOrientationMap, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- Example. On two points, the map with the values `1` and `-1` is balanced. -/
theorem isBalanced_pair : IsBalanced (fun b : Bool => if b then (1 : ℤˣ) else -1) := by
  rw [IsBalanced, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- Example. The map on the empty set is balanced: the objects of `Cob_∅` are the closed
one-manifolds. -/
theorem isBalanced_empty : IsBalanced (Empty.elim : Empty → ℤˣ) := by
  rw [IsBalanced, Nat.card_of_isEmpty, Nat.card_of_isEmpty]

/-- Non-example. On one point no orientation map is balanced. -/
theorem not_isBalanced_unit (s : Unit → ℤˣ) : ¬ IsBalanced s := by
  rw [IsBalanced, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rcases Int.units_eq_one_or (s ()) with h | h
  · have h1 : Fintype.card {i // s i = 1} = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨(), h⟩, fun ⟨⟨⟩, _⟩ => rfl⟩
    have h2 : Fintype.card {i // s i = -1} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun ⟨⟨⟩, h'⟩ => by rw [h] at h'; exact absurd h' (by decide)⟩
    omega
  · have h1 : Fintype.card {i // s i = 1} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun ⟨⟨⟩, h'⟩ => by rw [h] at h'; exact absurd h' (by decide)⟩
    have h2 : Fintype.card {i // s i = -1} = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨(), h⟩, fun ⟨⟨⟩, _⟩ => rfl⟩
    omega

/-- Non-example. The map with the values `1`, `1` on two points is not balanced. -/
theorem not_isBalanced_const_one : ¬ IsBalanced (fun _ : Bool => (1 : ℤˣ)) := by
  rw [IsBalanced, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- Non-example. On a finite nonempty set no constant map is balanced. -/
theorem not_isBalanced_const [Nonempty I] (u : ℤˣ) : ¬ IsBalanced (fun _ : I => u) := by
  rw [IsBalanced, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  intro h
  obtain ⟨i⟩ := ‹Nonempty I›
  rcases Int.units_eq_one_or u with rfl | rfl
  · have h2 : Fintype.card {_i : I // (1 : ℤˣ) = -1} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun x => absurd x.2 (by decide)⟩
    have h1 : 0 < Fintype.card {_i : I // (1 : ℤˣ) = 1} := Fintype.card_pos_iff.2 ⟨⟨i, rfl⟩⟩
    omega
  · have h2 : Fintype.card {_i : I // (-1 : ℤˣ) = 1} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun x => absurd x.2 (by decide)⟩
    have h1 : 0 < Fintype.card {_i : I // (-1 : ℤˣ) = -1} := Fintype.card_pos_iff.2 ⟨⟨i, rfl⟩⟩
    omega

/-- Outside the source's domain. The source takes `I` finite. `IsBalanced` counts the two fibres
with `Nat.card`, which is `0` on an infinite type: on an infinite set every constant map is
balanced, while on a finite nonempty set none is (`not_isBalanced_const`). -/
theorem isBalanced_const_of_infinite {J : Type} [Infinite J] (u : ℤˣ) :
    IsBalanced (fun _ : J => u) := by
  rw [IsBalanced]
  rcases Int.units_eq_one_or u with rfl | rfl
  · have h1 : Infinite {_i : J // (1 : ℤˣ) = 1} :=
      (Equiv.subtypeUnivEquiv fun _ => rfl).infinite_iff.2 inferInstance
    have h2 : IsEmpty {_i : J // (1 : ℤˣ) = -1} := ⟨fun x => absurd x.2 (by decide)⟩
    rw [Nat.card_eq_zero_of_infinite, Nat.card_of_isEmpty]
  · have h1 : Infinite {_i : J // (-1 : ℤˣ) = -1} :=
      (Equiv.subtypeUnivEquiv fun _ => rfl).infinite_iff.2 inferInstance
    have h2 : IsEmpty {_i : J // (-1 : ℤˣ) = 1} := ⟨fun x => absurd x.2 (by decide)⟩
    rw [Nat.card_of_isEmpty, Nat.card_eq_zero_of_infinite]

/-- Outside the source's domain. On `ℕ` the map `n ↦ (-1) ^ n` is balanced: both fibres are
infinite, and each counts `0`. -/
theorem isBalanced_neg_one_pow : IsBalanced (fun n : ℕ => (-1 : ℤˣ) ^ n) := by
  rw [IsBalanced]
  have h1 : Infinite {n : ℕ // (-1 : ℤˣ) ^ n = 1} :=
    Infinite.of_injective (fun k : ℕ => ⟨2 * k, by simp [pow_mul]⟩)
      fun a b h => by simpa using congrArg Subtype.val h
  have h2 : Infinite {n : ℕ // (-1 : ℤˣ) ^ n = -1} :=
    Infinite.of_injective (fun k : ℕ => ⟨2 * k + 1, by simp [pow_succ, pow_mul]⟩)
      fun a b h => by simpa using congrArg Subtype.val h
  rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]

/-- Outside the source's domain. The map on `ℕ` sending `0` to `1` and every other point to `-1`
is not balanced: its finite fibre counts `1` and its infinite fibre counts `0`. So an infinite
set is not always balanced, and the two fibres are not compared as cardinals. -/
theorem not_isBalanced_ite_zero :
    ¬ IsBalanced (fun n : ℕ => if n = 0 then (1 : ℤˣ) else -1) := by
  rw [IsBalanced]
  have h1 : Nat.card {n : ℕ // (if n = 0 then (1 : ℤˣ) else -1) = 1} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨0, by simp⟩⟩⟩
    have ha : (a : ℕ) = 0 := by
      by_contra h
      have := a.2
      rw [if_neg h] at this
      exact absurd this (by decide)
    have hb : (b : ℕ) = 0 := by
      by_contra h
      have := b.2
      rw [if_neg h] at this
      exact absurd this (by decide)
    rw [ha, hb]
  have h2 : Infinite {n : ℕ // (if n = 0 then (1 : ℤˣ) else -1) = -1} :=
    Infinite.of_injective (fun k : ℕ => ⟨k + 1, by simp⟩)
      fun a b h => by simpa using congrArg Subtype.val h
  rw [h1, Nat.card_eq_zero_of_infinite]
  exact one_ne_zero

/-- Property. A balanced orientation map takes the value `-1` on half of the points: the set
`I` has twice as many points as minus points. -/
theorem card_eq_two_mul_of_isBalanced {s : I → ℤˣ} (hs : IsBalanced s) :
    Fintype.card I = 2 * Fintype.card {i // s i = -1} := by
  rw [IsBalanced, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hs
  have h1 := Fintype.card_subtype_compl (fun i => s i = 1)
  have h2 : Fintype.card {i // s i = -1} = Fintype.card {i // ¬ s i = 1} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
      rcases Int.units_eq_one_or (s i) with h | h <;> simp [h])
  have h3 : Fintype.card {i // s i = 1} ≤ Fintype.card I := Fintype.card_subtype_le _
  omega

/-- Property. An orientation map is balanced exactly when its values add up to zero. -/
theorem isBalanced_iff_sum_eq_zero (s : I → ℤˣ) : IsBalanced s ↔ ∑ i, (s i : ℤ) = 0 := by
  rw [IsBalanced, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 := Fintype.card_subtype_compl (fun i => s i = 1)
  have h2 : Fintype.card {i // s i = -1} = Fintype.card {i // ¬ s i = 1} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
      rcases Int.units_eq_one_or (s i) with h | h <;> simp [h])
  have h3 : Fintype.card {i // s i = 1} ≤ Fintype.card I := Fintype.card_subtype_le _
  have hsum : ∑ i, (s i : ℤ) =
      (Fintype.card {i // s i = 1} : ℤ) - (Fintype.card {i // ¬ s i = 1} : ℤ) := by
    have e : ∀ i, (s i : ℤ) = if s i = 1 then 1 else -1 := by
      intro i
      rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_ite, Fintype.card_subtype,
      Fintype.card_subtype]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
    ring
  rw [hsum, h2]
  omega

variable {s : I → ℤˣ} {hs : IsBalanced s}

/-- Property. The plus points of the oriented zero-manifold of `(I, s)` are the points of `I`
where `s` is `1`. -/
theorem isPlus_zeroManifold (i : I) : (zeroManifold s hs).isPlus i = true ↔ s i = 1 := by
  simp only [zeroManifold, decide_eq_true_eq]

/-- The object of `Cob_{I,s}` whose arcs run from each minus point `t` to the plus point `e t`,
with `c` circles. -/
def ofArcs (hs : IsBalanced s) (e : {i // s i = -1} ≃ {i // s i = 1}) (c : ℕ) :
    OneManifold I s hs where
  arc := (Equiv.emptySum _ _).trans (((Equiv.subtypeEquivRight
      (q := fun i => (zeroManifold s hs).isPlus i = false) fun i => by
        rcases Int.units_eq_one_or (s i) with h | h <;>
          simp only [zeroManifold, h, units_ne_neg_self, neg_units_ne_self, decide_true,
            decide_false, Bool.true_eq_false]).symm.trans (e.trans
      (Equiv.subtypeEquivRight (q := fun i => (zeroManifold s hs).isPlus i = true) fun i => by
        simp only [zeroManifold, decide_eq_true_eq]))).trans (Equiv.emptySum _ _).symm)
  circles := c

/-- Property. Every bijection from the minus points to the plus points is the arcs of an object
of `Cob_{I,s}`, with any number of circles. -/
theorem arcs_ofArcs (e : {i // s i = -1} ≃ {i // s i = 1}) (c : ℕ) :
    (ofArcs hs e c).arcs = e ∧ (ofArcs hs e c).circles = c :=
  ⟨Equiv.ext fun _ => rfl, rfl⟩

/-- Property. An object of `Cob_{I,s}` is given by its arcs and its number of circles. -/
theorem ofArcs_arcs (N : OneManifold I s hs) : ofArcs hs N.arcs N.circles = N := by
  refine OneCobordism.ext ?_ rfl
  ext x
  rcases x with x | x
  · exact isEmptyElim x.1
  · refine (Equiv.emptySum _ _).injective ?_
    simp only [ofArcs, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact Subtype.ext rfl

/-- Property. The objects of `Cob_{I,s}` correspond to the pairs of a bijection from the minus
points to the plus points and a number of circles. -/
theorem bijective_arcs_circles :
    Function.Bijective fun N : OneManifold I s hs => (N.arcs, N.circles) := by
  refine ⟨fun N N' h => ?_, fun p => ⟨ofArcs hs p.1 p.2, ?_⟩⟩
  · rw [← ofArcs_arcs N, ← ofArcs_arcs N']
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  · exact Prod.ext (arcs_ofArcs (hs := hs) p.1 p.2).1 (arcs_ofArcs (hs := hs) p.1 p.2).2

/-- Property. The arc of `N` that starts at the minus point `t` ends at the plus point
`N.arcs t`: in the space of `N`, these two points of the boundary are the start and the end of
one interval. -/
theorem boundary_arcs (N : OneManifold I s hs) (t : {i // s i = -1}) :
    ∃ a, N.boundary (.inr t.1) = .inl ⟨a, 0⟩ ∧ N.boundary (.inr (N.arcs t).1) = .inl ⟨a, 1⟩ := by
  have ht : (zeroManifold s hs).isPlus t.1 = false := by
    have := t.2
    simp only [zeroManifold, this, decide_eq_false_iff_not]
    decide
  have hp : (zeroManifold s hs).isPlus (N.arcs t).1 = true :=
    (isPlus_zeroManifold _).2 (N.arcs t).2
  refine ⟨.inr ⟨t.1, ht⟩, ?_, ?_⟩
  · simp only [OneCobordism.boundary, ht, Bool.false_eq_true, dite_false]
  · simp only [OneCobordism.boundary, hp, dite_true]
    congr 2
    rw [Equiv.symm_apply_eq]
    generalize hy : N.arc (.inr ⟨t.1, ht⟩) = y
    rcases y with y | y
    · exact isEmptyElim y.1
    · congr 1
      refine Subtype.ext ?_
      change ((Equiv.emptySum _ _) (N.arc (.inr ⟨t.1, ht⟩))).1 = y.1
      rw [hy]
      rfl

/-- Example. The arc of `stripObj` runs from the minus point `false` to the plus point
`true`. -/
theorem arcs_stripObj (t : {i // sBool i = -1}) : (stripObj.arcs t).1 = true := by
  have h := (stripObj.arcs t).2
  generalize (stripObj.arcs t).1 = b at h
  cases b
  · exact absurd h (by decide)
  · rfl

/-- The orientation map on four points `(a, b)`: the points `(a, true)` are plus points and
the points `(a, false)` are minus points. In the notation of the saddle of Khovanov and Rozansky,
`x₁ = (true, true)`, `x₂ = (false, false)`, `x₃ = (false, true)`, `x₄ = (true, false)`. -/
def sQuad : Bool × Bool → ℤˣ := fun p => if p.2 then 1 else -1

/-- Example. The orientation map on the four points of the saddle is balanced. -/
theorem sQuad_balanced : IsBalanced sQuad := by
  rw [IsBalanced, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

/-- The matching of the minus points `(a, false)` with the plus points `(f a, true)`. -/
def quadArcs (f : Bool ≃ Bool) : {p // sQuad p = -1} ≃ {p // sQuad p = 1} where
  toFun p := ⟨(f p.1.1, true), rfl⟩
  invFun p := ⟨(f.symm p.1.1, false), rfl⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, h⟩
    cases b
    · simp
    · cases a <;> exact absurd h (by decide)
  right_inv := by
    rintro ⟨⟨a, b⟩, h⟩
    cases b
    · cases a <;> exact absurd h (by decide)
    · simp

/-- The two arcs `x₄ → x₁`, `x₂ → x₃`: the source `N₀` of the saddle. -/
def parallelObj : OneManifold (Bool × Bool) sQuad sQuad_balanced :=
  ofArcs sQuad_balanced (quadArcs (Equiv.refl Bool)) 0

/-- The two arcs `x₂ → x₁`, `x₄ → x₃`: the target `N₁` of the saddle. -/
def crossedObj : OneManifold (Bool × Bool) sQuad sQuad_balanced :=
  ofArcs sQuad_balanced (quadArcs Equiv.boolNot) 0

/-- Example. The source and the target of the saddle on four points have different arcs: from
`x₂` the arc of the source goes to `x₃`, and the arc of the target goes to `x₁`. -/
theorem arcs_parallelObj_ne : parallelObj.arcs ≠ crossedObj.arcs := by
  intro h
  have h1 := congrArg (fun e => (e ⟨(false, false), rfl⟩).1.1) h
  exact absurd h1 (by decide)

/-- Property. Every point of `N` lies on its forward arc. -/
theorem mem_forwardArc (N : OneManifold I s hs) (x : N.space) : x ∈ N.forwardArc x := by
  rcases x with ⟨t, u⟩ | ⟨j, θ⟩
  · exact ⟨u, le_rfl, rfl⟩
  · exact ⟨0, ⟨le_rfl, by norm_num⟩, by rw [AddCircle.coe_zero, add_zero]⟩

/-- Value. On an interval of `N`, the forward arc of a point reaches the end of the interval,
and from a point other than the start it does not contain the start: the forward arc runs in
the direction of the orientation, from the minus end to the plus end. -/
theorem forwardArc_interval (N : OneManifold I s hs)
    (t : Tail (OrientedZeroManifold.std 0) (zeroManifold s hs)) (u : unitInterval) :
    (.inl ⟨t, 1⟩ : N.space) ∈ N.forwardArc (.inl ⟨t, u⟩) ∧
      (u ≠ 0 → (.inl ⟨t, 0⟩ : N.space) ∉ N.forwardArc (.inl ⟨t, u⟩)) := by
  refine ⟨⟨1, unitInterval.le_one u, rfl⟩, fun hu h => ?_⟩
  obtain ⟨u', hu', h'⟩ := h
  have h0 : u' = 0 := by
    have := Sum.inl_injective h'
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
    exact this.symm
  rw [h0] at hu'
  exact hu (le_antisymm hu' (unitInterval.nonneg u))

/-- Value. On a circle of `N`, the forward arc of a point is a half circle: it contains the
opposite point, and it does not contain the point a quarter turn behind. -/
theorem forwardArc_circle (N : OneManifold I s hs) (j : Fin N.circles) (θ : AddCircle (1 : ℝ)) :
    (.inr ⟨j, θ + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))⟩ : N.space) ∈ N.forwardArc (.inr ⟨j, θ⟩) ∧
      (.inr ⟨j, θ - ((1 / 4 : ℝ) : AddCircle (1 : ℝ))⟩ : N.space) ∉
        N.forwardArc (.inr ⟨j, θ⟩) := by
  refine ⟨⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩, ?_⟩
  rintro ⟨r, ⟨hr0, hr1⟩, h⟩
  have h1 := Sum.inr_injective h
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
  have h2 : (((r + 1 / 4 : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_add]
    calc (r : AddCircle (1 : ℝ)) + ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
        = θ + (r : AddCircle (1 : ℝ)) - θ + ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by abel
      _ = θ - ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) - θ + ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
        rw [h1]
      _ = 0 := by abel
  rw [AddCircle.coe_eq_zero_iff] at h2
  obtain ⟨m, hm⟩ := h2
  rw [zsmul_eq_mul, mul_one] at hm
  have h3 : (0 : ℝ) < m := by linarith
  have h4 : (m : ℝ) < 1 := by linarith
  have h5 : (0 : ℤ) < m := by exact_mod_cast h3
  have h6 : m < 1 := by exact_mod_cast h4
  omega

/-- The tails of the arcs of an object of `Cob_{I,s}` are the minus points of `I`. -/
def tailEquiv (hs : IsBalanced s) :
    Tail (OrientedZeroManifold.std 0) (zeroManifold s hs) ≃ {i // s i = -1} :=
  (Equiv.emptySum _ _).trans (Equiv.subtypeEquivRight
      (q := fun i => (zeroManifold s hs).isPlus i = false) fun i => by
        rcases Int.units_eq_one_or (s i) with h | h <;>
          simp only [zeroManifold, h, units_ne_neg_self, neg_units_ne_self, decide_true,
            decide_false, Bool.true_eq_false]).symm

/-- Property. An object of `Cob_{I,s}` has half as many arcs as `I` has points. -/
theorem card_tail (hs : IsBalanced s) :
    Nat.card (Tail (OrientedZeroManifold.std 0) (zeroManifold s hs)) = Fintype.card I / 2 := by
  rw [Nat.card_congr (tailEquiv hs), Nat.card_eq_fintype_card, card_eq_two_mul_of_isBalanced hs]
  omega

/-- Property. The number of the circles of the closed one-manifold `N₀ ∪ N₁`: the circles of
`N₀`, the circles of `N₁`, and the cycles of the permutation of the minus points that follows
an arc of `N₀` forwards and then an arc of `N₁` backwards. -/
theorem card_boundaryCircle (N₀ N₁ : OneManifold I s hs) :
    Nat.card (N₀.BoundaryCircle N₁) = N₀.circles + N₁.circles +
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (N₀.arcs.trans N₁.arcs.symm))) := by
  rw [Nat.card_sum, Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin, add_assoc,
    Equiv.Perm.card_quotient_sameCycle_congr (tailEquiv hs) (N₀.closing N₁)
      (N₀.arcs.trans N₁.arcs.symm) fun x => ?_]
  rcases x with x | x
  · exact isEmptyElim x.1
  · rw [Equiv.trans_apply, Equiv.symm_apply_eq]
    have h0 : ∀ t, N₀.arcs (tailEquiv hs (.inr t)) =
        N₁.arcs (tailEquiv hs (N₁.arc.symm (N₀.arc (.inr t)))) := by
      intro t
      generalize hy : N₀.arc (.inr t) = y
      rcases y with y | y
      · exact isEmptyElim y.1
      · generalize hz : N₁.arc.symm (.inr y) = z
        rcases z with z | z
        · exact isEmptyElim z.1
        · have h1 : N₁.arc (.inr z) = .inr y := by rw [← hz, Equiv.apply_symm_apply]
          have e0 : (N₀.arcs (tailEquiv hs (.inr t))).1 = y.1 := by
            change ((Equiv.emptySum _ _) (N₀.arc (.inr t))).1 = y.1
            rw [hy]
            rfl
          have e1 : (N₁.arcs (tailEquiv hs (.inr z))).1 = y.1 := by
            change ((Equiv.emptySum _ _) (N₁.arc (.inr z))).1 = y.1
            rw [h1]
            rfl
          exact Subtype.ext (e0.trans e1.symm)
    exact h0 x

/-- Property. The Euler characteristic of a connected surface is two minus twice its genus
minus the number of its boundary circles. -/
theorem eulerChar_of_unique {N₀ N₁ : OneManifold I s hs} (S : TwoCobordism N₀ N₁)
    [Unique S.Comp] :
    eulerChar S = 2 - 2 * (S.genus default : ℤ) - Nat.card (N₀.BoundaryCircle N₁) := by
  rw [eulerChar, finsum_unique, TwoCobordism.euler,
    Nat.card_congr (Equiv.subtypeUnivEquiv fun b => Subsingleton.elim _ _)]

/-- Value. The Euler characteristic of the cylinder `N × [0, 1]` is the number of the arcs of
`N`: a disc for each arc and an annulus for each circle. -/
theorem eulerChar_cylinder (N : OneManifold I s hs) :
    eulerChar (TwoCobordism.cylinder N) = (Fintype.card I / 2 : ℕ) := by
  rw [eulerChar, finsum_cylinder N (euler_cylinder_inl N), ← card_tail hs,
    finsum_congr fun t => euler_cylinder_inr N _, finsum_eq_sum_of_fintype,
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
  simp

open Classical in
/-- Property. Gluing two surfaces along `N₁` adds their Euler characteristics and takes off the
number of the arcs of `N₁`. -/
theorem eulerChar_of_isVerticalGluing {N₀ N₁ N₂ : OneManifold I s hs} {S : TwoCobordism N₀ N₁}
    {T : TwoCobordism N₁ N₂} {U : TwoCobordism N₀ N₂} (h : S.IsVerticalGluing T U) :
    eulerChar U = eulerChar S + eulerChar T - (Fintype.card I / 2 : ℕ) := by
  obtain ⟨f, -, -, -, -, -, hf⟩ := h
  let _ : Fintype S.Comp := Fintype.ofFinite _
  let _ : Fintype T.Comp := Fintype.ofFinite _
  let _ : Fintype U.Comp := Fintype.ofFinite _
  simp only [eulerChar, finsum_eq_sum_of_fintype] at hf ⊢
  rw [Finset.sum_congr rfl fun K _ => hf K, Finset.sum_sub_distrib, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr]
  congr 1
  rw [← card_tail hs, Nat.card_eq_fintype_card]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  simp

/-- Property. The cylinder `N × [0, 1]`, the identity of `N`, has parity shift zero. -/
theorem parityShift_cylinder (N : OneManifold I s hs) :
    parityShift (TwoCobordism.cylinder N) = 0 := by
  have h1 : N.arcs.trans N.arcs.symm = 1 := Equiv.self_trans_symm _
  have h2 := card_eq_two_mul_of_isBalanced hs
  rw [parityShift, card_boundaryCircle, h1, card_quotient_one, ZMod.natCast_eq_zero_iff_even]
  exact ⟨N.circles + Fintype.card {i // s i = -1}, by omega⟩

/-- Property. The parity shifts add up along a composition: for surfaces from `N₀` to `N₁`, from
`N₁` to `N₂` and from `N₀` to `N₂`, the third shift is the sum of the first two. -/
theorem parityShift_add {N₀ N₁ N₂ : OneManifold I s hs} (S : TwoCobordism N₀ N₁)
    (T : TwoCobordism N₁ N₂) (U : TwoCobordism N₀ N₂) :
    parityShift U = parityShift S + parityShift T := by
  classical
  have h1 : (N₀.arcs.trans N₁.arcs.symm).trans (N₁.arcs.trans N₂.arcs.symm) =
      N₀.arcs.trans N₂.arcs.symm := Equiv.ext fun x => by simp
  have h2 := card_eq_two_mul_of_isBalanced hs
  obtain ⟨r, hr⟩ := even_card_quotient_add (N₀.arcs.trans N₁.arcs.symm)
    (N₁.arcs.trans N₂.arcs.symm)
  rw [h1, Nat.card_eq_fintype_card (α := {i // s i = -1})] at hr
  simp only [parityShift, card_boundaryCircle]
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  omega

/-- Property. The cylinder `N × [0, 1]`, the identity of `N`, has degree shift zero. -/
theorem degreeShift_cylinder (n : ℕ) (N : OneManifold I s hs) :
    degreeShift n (TwoCobordism.cylinder N) = 0 := by
  rw [degreeShift, eulerChar_cylinder, sub_self, mul_zero]

/-- Property. The degree shifts add up along a composition: the shift of a surface glued from
`S` and `T` along their common boundary is the sum of the shifts of `S` and `T`. -/
theorem degreeShift_add (n : ℕ) {N₀ N₁ N₂ : OneManifold I s hs} {S : TwoCobordism N₀ N₁}
    {T : TwoCobordism N₁ N₂} {U : TwoCobordism N₀ N₂} (h : S.IsVerticalGluing T U) :
    degreeShift n U = degreeShift n S + degreeShift n T := by
  rw [degreeShift, degreeShift, degreeShift, eulerChar_of_isVerticalGluing h]
  ring

/-- The empty one-manifold, an object of `Cob_∅`. -/
def emptyObj : OneManifold Empty sEmpty sEmpty_balanced where
  arc := Equiv.equivOfIsEmpty _ _
  circles := 0

/-- The birth of a circle: a disc, as a surface from the empty manifold to the circle. -/
def birth : TwoCobordism emptyObj circleObj where
  Comp := Unit
  genus _ := 0
  comp _ := ()

/-- The death of a circle: a disc, as a surface from the circle to the empty manifold. -/
def death : TwoCobordism circleObj emptyObj where
  Comp := Unit
  genus _ := 0
  comp _ := ()

/-- A permutation of the empty set of minus points has no cycles. -/
theorem card_quotient_sameCycle_empty (σ : Equiv.Perm {i : Empty // sEmpty i = -1}) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = 0 := by
  have := card_quotient_le σ
  rw [Fintype.card_eq_zero] at this
  omega

/-- Value. The birth of a circle has parity shift `1`: the unit map goes to `A⟨1⟩`. -/
theorem parityShift_birth : parityShift birth = 1 := by
  rw [parityShift, card_boundaryCircle, card_quotient_sameCycle_empty]
  rfl

/-- Value. The death of a circle has parity shift `1`. -/
theorem parityShift_death : parityShift death = 1 := by
  rw [parityShift, card_boundaryCircle, card_quotient_sameCycle_empty]
  rfl

/-- Value. The birth of a circle has degree shift `n - 1`: a disc has Euler characteristic
`1`. -/
theorem degreeShift_birth (n : ℕ) : degreeShift n birth = n - 1 := by
  have : Unique birth.Comp := inferInstanceAs (Unique Unit)
  rw [degreeShift, eulerChar_of_unique, card_boundaryCircle, card_quotient_sameCycle_empty]
  change ((n : ℤ) - 1) * (2 - 2 * ((0 : ℕ) : ℤ) - ((0 + 1 + 0 : ℕ) : ℤ) - ((0 / 2 : ℕ) : ℤ)) = _
  push_cast
  ring

/-- Value. The death of a circle has degree shift `n - 1`. -/
theorem degreeShift_death (n : ℕ) : degreeShift n death = n - 1 := by
  have : Unique death.Comp := inferInstanceAs (Unique Unit)
  rw [degreeShift, eulerChar_of_unique, card_boundaryCircle, card_quotient_sameCycle_empty]
  change ((n : ℤ) - 1) * (2 - 2 * ((0 : ℕ) : ℤ) - ((1 + 0 + 0 : ℕ) : ℤ) - ((0 / 2 : ℕ) : ℤ)) = _
  push_cast
  ring

/-- Value. The pair of pants from one circle to two circles has parity shift `1`: the closed
one-manifold glued from its two ends has three circles. -/
theorem parityShift_pants : parityShift pants = 1 := by
  rw [parityShift, card_boundaryCircle, card_quotient_sameCycle_empty]
  rfl

/-- Value. The pair of pants has degree shift `1 - n`: its Euler characteristic is `-1`. -/
theorem degreeShift_pants (n : ℕ) : degreeShift n pants = 1 - n := by
  have : Unique pants.Comp := inferInstanceAs (Unique Unit)
  rw [degreeShift, eulerChar_of_unique, card_boundaryCircle, card_quotient_sameCycle_empty]
  change ((n : ℤ) - 1) * (2 - 2 * ((0 : ℕ) : ℤ) - ((1 + 2 + 0 : ℕ) : ℤ) - ((0 / 2 : ℕ) : ℤ)) = _
  push_cast
  ring

/-- Value. The annulus with a handle, a surface of genus one from the circle to itself, has
degree shift `2 - 2 n`, while the annulus has degree shift zero: the degree shift is not a
function of the two ends of a surface. -/
theorem degreeShift_handleAnnulus (n : ℕ) : degreeShift n handleAnnulus = 2 - 2 * n := by
  have : Unique handleAnnulus.Comp := inferInstanceAs (Unique Unit)
  rw [degreeShift, eulerChar_of_unique, card_boundaryCircle, card_quotient_sameCycle_empty]
  change ((n : ℤ) - 1) * (2 - 2 * ((1 : ℕ) : ℤ) - ((1 + 1 + 0 : ℕ) : ℤ) - ((0 / 2 : ℕ) : ℤ)) = _
  push_cast
  ring

/-- The saddle between the two pairs of arcs on four points: a disc. -/
def saddle : TwoCobordism parallelObj crossedObj where
  Comp := Unit
  genus _ := 0
  comp _ := ()

/-- Value. The arcs of the source and of the target of the saddle close up to one circle. -/
theorem card_boundaryCircle_saddle : Nat.card (parallelObj.BoundaryCircle crossedObj) = 1 := by
  rw [card_boundaryCircle, Equiv.Perm.card_quotient_sameCycle_eq_one _ ⟨(false, false), rfl⟩ ?_]
  · rfl
  · rintro ⟨⟨a, b⟩, h⟩
    cases b
    · cases a
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, by
          rw [zpow_one, parallelObj, crossedObj, (arcs_ofArcs _ _).1, (arcs_ofArcs _ _).1]
          rfl⟩
    · cases a <;> exact absurd h (by decide)

/-- Value. The saddle between two pairs of arcs has parity shift `1`, as in the target
`C(N₁)⟨1⟩{1 - n}` of the saddle map. -/
theorem parityShift_saddle : parityShift saddle = 1 := by
  rw [parityShift, card_boundaryCircle_saddle]
  rfl

/-- Value. The saddle between two pairs of arcs has degree shift `1 - n`, as in the target
`C(N₁)⟨1⟩{1 - n}` of the saddle map. -/
theorem degreeShift_saddle (n : ℕ) : degreeShift n saddle = 1 - n := by
  have : Unique saddle.Comp := inferInstanceAs (Unique Unit)
  rw [degreeShift, eulerChar_of_unique, card_boundaryCircle_saddle]
  change ((n : ℤ) - 1) * (2 - 2 * ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) - ((4 / 2 : ℕ) : ℤ)) = _
  push_cast
  ring

/-- One arc from the minus point to the plus point of two points, together with a circle. -/
def stripCircleObj : OneManifold Bool sBool sBool_balanced :=
  ofArcs sBool_balanced stripObj.arcs 1

/-- The saddle that turns an arc into an arc together with a circle: an annulus, one of whose
boundary circles is made of the two arcs. -/
def splitSaddle : TwoCobordism stripObj stripCircleObj where
  Comp := Unit
  genus _ := 0
  comp _ := ()

/-- The strip `N × [0, 1]` over one arc with a handle attached: a surface of genus one from
the arc to itself. -/
def stripHandle : TwoCobordism stripObj stripObj where
  Comp := Unit
  genus _ := 1
  comp _ := ()

/-- A permutation of the one minus point of two points has one cycle. -/
theorem card_quotient_sameCycle_strip (σ : Equiv.Perm {i : Bool // sBool i = -1}) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = 1 := by
  refine Equiv.Perm.card_quotient_sameCycle_eq_one σ ⟨false, by decide⟩ fun x => ?_
  have hx : x = ⟨false, by decide⟩ := by
    obtain ⟨b, h⟩ := x
    cases b
    · rfl
    · exact absurd h (by decide)
  rw [hx]

/-- Value. The saddle that turns an arc into an arc together with a circle has parity shift
`1`, as every saddle. -/
theorem parityShift_splitSaddle : parityShift splitSaddle = 1 := by
  rw [parityShift, card_boundaryCircle, card_quotient_sameCycle_strip]
  rfl

/-- Value. The saddle that turns an arc into an arc together with a circle has degree shift
`1 - n`, as every saddle. -/
theorem degreeShift_splitSaddle (n : ℕ) : degreeShift n splitSaddle = 1 - n := by
  have : Unique splitSaddle.Comp := inferInstanceAs (Unique Unit)
  rw [degreeShift, eulerChar_of_unique, card_boundaryCircle, card_quotient_sameCycle_strip]
  change ((n : ℤ) - 1) * (2 - 2 * ((0 : ℕ) : ℤ) - ((0 + 1 + 1 : ℕ) : ℤ) - ((2 / 2 : ℕ) : ℤ)) = _
  push_cast
  ring

/-- Value. A surface from one arc to itself has parity shift zero: the two arcs close up to one
circle, and `I` has two points. -/
theorem parityShift_stripHandle : parityShift stripHandle = 0 := by
  rw [parityShift, card_boundaryCircle, card_quotient_sameCycle_strip]
  rfl

/-- Value. The strip with a handle has degree shift `2 - 2 n`: its Euler characteristic is
`-1`, and `I` has two points. -/
theorem degreeShift_stripHandle (n : ℕ) : degreeShift n stripHandle = 2 - 2 * n := by
  have : Unique stripHandle.Comp := inferInstanceAs (Unique Unit)
  rw [degreeShift, eulerChar_of_unique, card_boundaryCircle, card_quotient_sameCycle_strip]
  change ((n : ℤ) - 1) * (2 - 2 * ((1 : ℕ) : ℤ) - ((0 + 0 + 1 : ℕ) : ℤ) - ((2 / 2 : ℕ) : ℤ)) = _
  push_cast
  ring

variable (k : Type u) [CommRing k] (n : ℕ)

/-- Property. The factorization `C(N)` is free of rank `2 ^ a * n ^ c` over the polynomial ring,
for an object `N` with `a` arcs and `c` circles: every arc contributes a factor of rank two and
every circle a factor of rank `n`. -/
theorem card_factorization (N : OneManifold I s hs) :
    Fintype.card (N.factorization k n).ι =
      2 ^ Fintype.card {i // s i = -1} * n ^ N.circles := by
  refine (FreeFactorization.card_tensorList _ _ _).trans ?_
  rw [Finset.prod_map_toList, Fintype.prod_sum_type]
  congr 1
  · exact (Finset.prod_congr rfl fun t _ => (Fintype.card_fin 2 : _)).trans (by simp)
  · exact (Finset.prod_congr rfl fun j _ => (Fintype.card_fin n : _)).trans (by simp)

/-- The only component of `stripObj` is its arc. -/
theorem toList_univ_stripObj :
    (Finset.univ : Finset ({i // sBool i = -1} ⊕ Fin stripObj.circles)).toList =
      [.inl ⟨false, by decide⟩] := by
  have h : (Finset.univ : Finset ({i // sBool i = -1} ⊕ Fin stripObj.circles)) =
      {.inl ⟨false, by decide⟩} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, ?_⟩
    rintro (⟨b, h⟩ | j) -
    · cases b
      · rfl
      · exact absurd h (by decide)
    · exact j.elim0
  rw [h, Finset.toList_singleton]

/-- Example. For the arc from the minus point `false` to the plus point `true`, the
factorization `C(N)` is the factorization of the arc: it has one basis vector of each parity,
of degrees `0` and `1 - n`, the differential from the even to the odd one is
`∑ x_true ^ a x_false ^ (n - a)`, and the differential back is `x_true - x_false`. -/
theorem factorization_strip :
    ∃ e : (stripObj.factorization k n).ι ≃ Fin 2,
      (stripObj.factorization k n).parity (e.symm 0) = 0 ∧
      (stripObj.factorization k n).parity (e.symm 1) = 1 ∧
      (stripObj.factorization k n).deg (e.symm 0) = 0 ∧
      (stripObj.factorization k n).deg (e.symm 1) = 1 - n ∧
      (stripObj.factorization k n).d (e.symm 1) (e.symm 0) =
        ∑ a ∈ Finset.range (n + 1), X true ^ a * X false ^ (n - a) ∧
      (stripObj.factorization k n).d (e.symm 0) (e.symm 1) = X true - X false := by
  have key : ∃ e : (stripObj.factorization k n).ι ≃
      (arcFactorization k n true false).ι, ∀ a b,
      (stripObj.factorization k n).parity a = (arcFactorization k n true false).parity (e a) ∧
      (stripObj.factorization k n).deg a = (arcFactorization k n true false).deg (e a) ∧
      (stripObj.factorization k n).d a b = (arcFactorization k n true false).d (e a) (e b) :=
    FreeFactorization.exists_equiv_tensorList_singleton _ _ _ _ toList_univ_stripObj
  obtain ⟨e', he⟩ := key
  let e : (stripObj.factorization k n).ι ≃ Fin 2 := e'
  have h0 := he (e.symm 0) (e.symm 1)
  have h1 := he (e.symm 1) (e.symm 0)
  rw [show e' (e.symm 0) = (0 : Fin 2) from e.apply_symm_apply 0,
    show e' (e.symm 1) = (1 : Fin 2) from e.apply_symm_apply 1] at h0 h1
  refine ⟨e, h0.1, h1.1, h0.2.1, h1.2.1, h1.2.2.trans ?_, h0.2.2⟩
  change (∑ a ∈ Finset.range (n + 1), X true ^ a * X false ^ (n + 1 - 1 - a) :
    MvPolynomial Bool k) = _
  simp

/-- The only component of `circleObj` is its circle. -/
theorem toList_univ_circleObj :
    (Finset.univ : Finset ({i // sEmpty i = -1} ⊕ Fin circleObj.circles)).toList =
      [.inr circ0] := by
  have h : (Finset.univ : Finset ({i // sEmpty i = -1} ⊕ Fin circleObj.circles)) =
      {.inr circ0} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, ?_⟩
    rintro (⟨b, h⟩ | j) -
    · exact b.elim
    · rw [circleObj_facts.1 j]
  rw [h, Finset.toList_singleton]

/-- Example. For the circle, the factorization `C(N)` is `A⟨1⟩`: it has `n` basis vectors, the
powers `1, x, …, x ^ (n - 1)` of the variable of `A`, all of odd parity, the `a`-th of degree
`2 a + 1 - n`, and its differential is zero. -/
theorem factorization_circle :
    ∃ e : (circleObj.factorization k n).ι ≃ Fin n,
      (∀ a, (circleObj.factorization k n).parity a = 1) ∧
      (∀ a, (circleObj.factorization k n).deg a = 2 * (e a : ℤ) + 1 - n) ∧
      (circleObj.factorization k n).d = 0 := by
  have key : ∃ e : (circleObj.factorization k n).ι ≃
      (circleFactorization (𝒜 := weightedHomogeneousSubmodule k fun _ : Empty => (2 : ℤ))
        (δ := n + 1) n).ι, ∀ a b,
      (circleObj.factorization k n).parity a = (circleFactorization
        (𝒜 := weightedHomogeneousSubmodule k fun _ : Empty => (2 : ℤ))
        (δ := n + 1) n).parity (e a) ∧
      (circleObj.factorization k n).deg a = (circleFactorization
        (𝒜 := weightedHomogeneousSubmodule k fun _ : Empty => (2 : ℤ))
        (δ := n + 1) n).deg (e a) ∧
      (circleObj.factorization k n).d a b = (circleFactorization
        (𝒜 := weightedHomogeneousSubmodule k fun _ : Empty => (2 : ℤ))
        (δ := n + 1) n).d (e a) (e b) :=
    FreeFactorization.exists_equiv_tensorList_singleton _ _ _ _ toList_univ_circleObj
  obtain ⟨e, he⟩ := key
  exact ⟨e, fun a => (he a a).1, fun a => (he a a).2.1, Matrix.ext fun a b => (he a b).2.2⟩

/-- The factorization of a component of `N`: the factorization of the arc `j → i` for the arc
from `j` to `i`, and `A⟨1⟩` for a circle. -/
noncomputable def componentFactorization (N : OneManifold I s hs) :
    ∀ p : {i // s i = -1} ⊕ Fin N.circles,
      GradedFactorization (weightedHomogeneousSubmodule k fun _ : I => (2 : ℤ)) (n + 1)
        (Sum.elim (fun t => X (N.arcs t).1 ^ (n + 1) - X t.1 ^ (n + 1))
          (fun _ : Fin N.circles => (0 : MvPolynomial I k)) p)
  | .inl t => arcFactorization k n (N.arcs t).1 t.1
  | .inr _ => circleFactorization n

/-- Property. The order in which the components of `N` are taken in the tensor product `C(N)`
does not matter: for every list `l` of the components of `N` without repetitions, `C(N)` is the
tensor product along `l` of the factorizations of the components, up to a relabelling of the
basis that keeps parities and degrees and changes the entries of the differential by signs
`ε x ε y`. -/
theorem factorization_perm (N : OneManifold I s hs)
    (l : List ({i // s i = -1} ⊕ Fin N.circles)) (hl : l.Nodup) (hmem : ∀ p, p ∈ l) :
    let C := N.factorization k n
    let T := GradedFactorization.tensorList _ (componentFactorization k n N) l
    ∃ (e : C.ι ≃ T.ι) (ε : C.ι → ℤˣ), ∀ x y,
      T.parity (e x) = C.parity x ∧ T.deg (e x) = C.deg x ∧
      T.d (e x) (e y) = ((ε x * ε y : ℤˣ) : ℤ) • C.d x y := by
  intro C T
  have hp : (Finset.univ : Finset ({i // s i = -1} ⊕ Fin N.circles)).toList.Perm l :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hl).2 fun p => by
      simp only [Finset.mem_toList, Finset.mem_univ, hmem p]
  exact FreeFactorization.tensorList_perm _
    (fun p => (componentFactorization k n N p).toFreeFactorization) hp

section Tangle

open FlatStrip Set

variable {p : I ↪ ℝ × ℝ}

/-- The two points `(1, 0)`, for `true`, and `(-1, 0)`, for `false`, of the unit circle. -/
noncomputable def pBool : Bool ↪ ℝ × ℝ where
  toFun b := if b then (1, 0) else (-1, 0)
  inj' := by
    intro b b' h
    cases b <;> cases b' <;> simp [Prod.ext_iff] at h ⊢ <;> linarith

theorem pBool_true : pBool true = (1, 0) := rfl

theorem pBool_false : pBool false = (-1, 0) := rfl

/-- The diameter of the unit ball from `(-1, 0, 0)` to `(1, 0, 0)`: an oriented tangle with one
arc, which runs from the minus point `false` to the plus point `true`. -/
noncomputable def axisTangle : BallTangle pBool sBool sBool_balanced where
  onCircle i := by cases i <;> simp [pBool_true, pBool_false]
  N := stripObj
  emb := arcMap stripObj (fun _ u => line ((-1, 0), 0) ((2, 0), 0) u) 0
  isEmbedding := isEmbedding_arcMap stripObj rfl _ _
    (fun _ => (contDiff_line _ _).continuous.comp continuous_subtype_val)
    (fun t t' u u' h => ⟨(tail_sBool t).trans (tail_sBool t').symm,
      Subtype.ext (line_injective _ (by simp) h)⟩)
  boundary i := by
    cases i
    · refine (congrArg _ (boundary_inr_of_not_isPlus stripObj
        (y := (false : Bool)) (by decide))).trans ?_
      rw [arcMap_inl, line_axis, pBool_false]
      norm_num
    · refine (congrArg _ (boundary_inr_of_isPlus stripObj
        (y := (true : Bool)) (by decide))).trans ?_
      rw [arcMap_inl, line_axis, pBool_true]
      norm_num
  interior x hx := by
    obtain ⟨t, u, rfl, h0, h1⟩ := exists_of_notMem_range_boundary stripObj rfl hx
    rw [arcMap_inl, line_axis]
    nlinarith
  regular := ⟨fun _ => ⟨line ((-1, 0), 0) ((2, 0), 0), contDiff_line _ _, fun u => by
    rw [deriv_line]
    simp, fun _ => rfl⟩, fun j => j.elim0⟩

/-- The diameter is the part `-1 ≤ x ≤ 1` of the first axis. -/
theorem range_axisTangle_emb :
    range axisTangle.emb = {v | v.1.2 = 0 ∧ v.2 = 0 ∧ v.1.1 ∈ Icc (-1 : ℝ) 1} := by
  have : Nonempty (Tail (OrientedZeroManifold.std 0) (zeroManifold sBool sBool_balanced)) :=
    ⟨.inr ⟨false, by decide⟩⟩
  have h := range_arcMap_const stripObj rfl
    (fun u : unitInterval => line ((-1, 0), 0) ((2, 0), 0) u) (0 : (ℝ × ℝ) × ℝ)
  have h' := range_line_axis (-1) (d := 2) two_pos
  rw [show (-1 : ℝ) + 2 = 1 by norm_num] at h'
  exact h.trans h'

/-- A point of the first axis lies in the interior of the unit ball exactly when its abscissa
has absolute value less than one. -/
theorem axis_mem_interior_unitBall (x : ℝ) :
    (((x, 0), 0) : (ℝ × ℝ) × ℝ) ∈ interior unitBall ↔ x ^ 2 < 1 := by
  have h : interior unitBall = {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} :=
    interior_ball
  rw [h]
  show x ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1 ↔ x ^ 2 < 1
  norm_num

/-- The flat strip over the diameter: the product of `axisTangle` with the interval, a tangle
cobordism from `axisTangle` to itself, oriented by the direction of the tangle followed by the
direction of the time. -/
noncomputable def axisStrip : TangleCobordism axisTangle axisTangle where
  carrier := rect (Icc (-1) 1) (Icc 0 1)
  isCompact := isCompact_rect isCompact_Icc isCompact_Icc
  subset q hq := by
    refine ⟨?_, hq.2.2.2⟩
    show q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + q.1.2 ^ 2 ≤ 1
    rw [hq.1, hq.2.1]
    nlinarith [hq.2.2.1.1, hq.2.2.1.2]
  collar := by
    refine ⟨1 / 4, by norm_num, fun q => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    · rw [range_axisTangle_emb]
      have h0 : q.2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
      exact ⟨fun hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩, fun hq => ⟨hq.1, hq.2.1, hq.2.2, h0⟩⟩
  side q hq := by
    rw [eq_pt_of_mem_rect hq]
    show ¬ (((q.1.1.1, 0), 0) : (ℝ × ℝ) × ℝ) ∈ interior unitBall ↔
      ∃ i, (((q.1.1.1, 0), 0) : (ℝ × ℝ) × ℝ) = (pBool i, 0)
    rw [axis_mem_interior_unitBall]
    have h1 := hq.2.2.1.1
    have h2 := hq.2.2.1.2
    constructor
    · intro h
      have h3 : (q.1.1.1 - 1) * (q.1.1.1 + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact ⟨true, by rw [pBool_true, show q.1.1.1 = 1 by linarith]⟩
      · exact ⟨false, by rw [pBool_false, show q.1.1.1 = -1 by linarith]⟩
    · rintro ⟨i, hi⟩
      have h3 : q.1.1.1 = (pBool i).1 := congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.1) hi
      cases i
      · rw [pBool_false] at h3
        rw [h3]
        norm_num
      · rw [pBool_true] at h3
        rw [h3]
        norm_num
  locallyEuclidean q hq hi ht := by
    rw [eq_pt_of_mem_rect hq] at hi
    have hx : q.1.1.1 ^ 2 < 1 := (axis_mem_interior_unitBall _).1 hi
    exact exists_chart_rect (a := -1) (b := 1) Ioo_subset_Icc_self Ioo_subset_Icc_self
      ⟨by nlinarith, by nlinarith⟩ ht
  sideChart q hq hi ht := by
    rw [eq_pt_of_mem_rect hq] at hi
    have hx : ¬ q.1.1.1 ^ 2 < 1 := fun h => hi ((axis_mem_interior_unitBall _).2 h)
    have h1 := hq.2.2.1.1
    have h2 := hq.2.2.1.2
    have h3 : (q.1.1.1 - 1) * (q.1.1.1 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · refine exists_sideChart_rect (-1) 1 (by norm_num) Ioo_subset_Icc_self ?_
        (by linarith) ht
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h5, h6⟩, h7⟩
        constructor <;> linarith
      · rintro ⟨h5, h6⟩
        refine ⟨⟨?_, ?_⟩, h6⟩ <;> linarith
    · refine exists_sideChart_rect 1 (-1) one_ne_zero Ioo_subset_Icc_self ?_
        (by linarith) ht
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h5, h6⟩, h7⟩
        constructor <;> linarith
      · rintro ⟨h5, h6⟩
        refine ⟨⟨?_, ?_⟩, h6⟩ <;> linarith
  orientation := orientation (convex_Icc _ _) (convex_Icc _ _)
    (fun x _ => by
      by_cases h : x = 0
      · exact ⟨1, by norm_num, by rw [h]; norm_num⟩
      · exact ⟨0, by norm_num, fun h' => h h'.symm⟩)
    (fun t _ => by
      by_cases h : t = 0
      · exact ⟨1, by norm_num, by rw [h]; norm_num⟩
      · exact ⟨0, by norm_num, fun h' => h h'.symm⟩)
  orientation_boundary q L x hL hqx w hw hw0 := by
    obtain rfl : L = axisTangle := by
      rcases hL with h | h <;> exact h.1
    obtain ⟨t, u, rfl⟩ : ∃ t u, x = .inl ⟨t, u⟩ := by
      rcases x with ⟨t, u⟩ | ⟨j, -⟩
      · exact ⟨t, u, rfl⟩
      · exact j.elim0
    have he : axisTangle.emb (.inl ⟨t, u⟩) = (((-1 : ℝ) + (u : ℝ) * 2, 0), 0) :=
      line_axis _ _ _
    rw [he] at hw
    have hS : ∀ v ∈ axisTangle.emb '' axisTangle.N.forwardArc (.inl ⟨t, u⟩),
        (-1 + (u : ℝ) * 2) ≤ v.1.1 ∧ v.1.2 = 0 ∧ v.2 = 0 := by
      rintro _ ⟨_, ⟨u', huu', rfl⟩, rfl⟩
      have he' : axisTangle.emb (.inl ⟨t, u'⟩) = (((-1 : ℝ) + (u' : ℝ) * 2, 0), 0) :=
        line_axis _ _ _
      rw [he']
      have huu'' : (u : ℝ) ≤ u' := huu'
      exact ⟨by show (-1 : ℝ) + (u : ℝ) * 2 ≤ -1 + (u' : ℝ) * 2; linarith, rfl, rfl⟩
    obtain ⟨h1, h2, h3⟩ := of_mem_posTangentConeAt hS hw
    have h1' : 0 < w.1.1 := lt_of_le_of_ne h1 fun h => hw0 (Prod.ext (Prod.ext h.symm h2) h3)
    exact exists_frame_eq h1' h2 h3

/-- The empty family of points of the unit circle. -/
def pEmpty : Empty ↪ ℝ × ℝ := Function.Embedding.ofIsEmpty

instance : IsEmpty emptyObj.space :=
  ⟨fun x => by
    rcases x with ⟨t, -⟩ | ⟨j, -⟩
    · rcases t with t | t
      · exact isEmptyElim (α := (OrientedZeroManifold.std 0).Pt) t.1
      · exact t.1.elim
    · exact j.elim0⟩

/-- The empty tangle: the oriented tangle without components in the ball without marked
points. -/
def emptyTangle : BallTangle pEmpty sEmpty sEmpty_balanced where
  onCircle i := i.elim
  N := emptyObj
  emb := isEmptyElim
  isEmbedding := .of_subsingleton _
  boundary i := i.elim
  interior x := isEmptyElim x
  regular := ⟨fun t => isEmptyElim (α := emptyObj.space) (.inl ⟨t, 0⟩), fun j => j.elim0⟩

/-- The torus of `CliffordTorus.torus`, a closed surface in the interior of the solid cylinder,
as a tangle cobordism from the empty tangle to itself. -/
noncomputable def torusSurface : TangleCobordism emptyTangle emptyTangle where
  carrier := CliffordTorus.torus
  isCompact := CliffordTorus.isCompact_torus
  subset q hq := by
    obtain ⟨h1, h2, h3, h4⟩ := CliffordTorus.abs_le_of_mem_torus hq
    rw [abs_le] at h4
    refine ⟨?_, by linarith [h4.1], by linarith [h4.2]⟩
    show q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + q.1.2 ^ 2 ≤ 1
    nlinarith [hq.1, hq.2, sq_nonneg (q.2 - 1 / 2)]
  collar := by
    refine ⟨1 / 8, by norm_num, fun q => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    · refine ⟨fun hq => ?_, fun hq => isEmptyElim (α := emptyObj.space) hq.choose⟩
      have h4 := (CliffordTorus.abs_le_of_mem_torus hq).2.2.2
      rw [abs_le] at h4
      linarith [h.1, h.2, h4.1, h4.2]
  side q hq := by
    have hi : q.1 ∈ interior unitBall := by
      have h : interior unitBall = {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} :=
        interior_ball
      rw [h]
      show q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + q.1.2 ^ 2 < 1
      nlinarith [hq.1, hq.2, sq_nonneg (q.2 - 1 / 2)]
    exact ⟨fun h => absurd hi h, fun h => h.choose.elim⟩
  locallyEuclidean q hq _ _ := CliffordTorus.exists_chart_torus hq
  sideChart q hq hi _ := by
    refine absurd ?_ hi
    have h : interior unitBall = {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} :=
      interior_ball
    rw [h]
    show q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + q.1.2 ^ 2 < 1
    nlinarith [hq.1, hq.2, sq_nonneg (q.2 - 1 / 2)]
  orientation := CliffordTorus.orientation
  orientation_boundary q L x hL := by
    have h4 := (CliffordTorus.abs_le_of_mem_torus q.2).2.2.2
    rw [abs_le] at h4
    rcases hL with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith [h4.1, h4.2]

/-- The empty surface, as a tangle cobordism from the empty tangle to itself. -/
def emptySurface : TangleCobordism emptyTangle emptyTangle where
  carrier := ∅
  isCompact := isCompact_empty
  subset := empty_subset _
  collar := ⟨1, one_pos, fun _ =>
    ⟨fun _ => ⟨fun hq => hq.elim, fun hq => isEmptyElim (α := emptyObj.space) hq.choose⟩,
      fun _ => ⟨fun hq => hq.elim, fun hq => isEmptyElim (α := emptyObj.space) hq.choose⟩⟩⟩
  side _ hq := hq.elim
  locallyEuclidean _ hq := hq.elim
  sideChart _ hq := hq.elim
  orientation :=
    { toFun := fun p => p.2.elim
      continuous_toFun := continuous_of_discreteTopology
      exists_frame := fun p => p.2.elim
      locally_graph := fun p => p.2.elim }
  orientation_boundary q := q.2.elim

/-! ### Tests of `BallTangle` -/


/-- Example. There is an oriented tangle with the boundary `((1, 0), (-1, 0))`, oriented
`(1, -1)`, that passes through the centre of the ball: the diameter. -/
theorem exists_ballTangle_through_centre :
    ∃ L : BallTangle pBool sBool sBool_balanced, (((0, 0), 0) : (ℝ × ℝ) × ℝ) ∈ range L.emb := by
  refine ⟨axisTangle, ?_⟩
  rw [range_axisTangle_emb]
  exact ⟨rfl, rfl, by norm_num, by norm_num⟩

/-- Example. The arc of the diameter runs from the minus point `false` to the plus point
`true`, in the direction of the first axis: the part of the diameter in front of its point with
the parameter `u` is the part of the first axis from `2 u - 1` to `1`. -/
theorem axisTangle_forwardArc (t : Tail (OrientedZeroManifold.std 0)
    (zeroManifold sBool sBool_balanced)) (u : unitInterval) :
    axisTangle.emb '' axisTangle.N.forwardArc (.inl ⟨t, u⟩)
      = {v | v.1.2 = 0 ∧ v.2 = 0 ∧ v.1.1 ∈ Icc (2 * (u : ℝ) - 1) 1} := by
  ext v
  constructor
  · rintro ⟨_, ⟨u', huu', rfl⟩, rfl⟩
    have he : axisTangle.emb (.inl ⟨t, u'⟩) = (((-1 : ℝ) + (u' : ℝ) * 2, 0), 0) :=
      line_axis _ _ _
    have huu'' : (u : ℝ) ≤ u' := huu'
    rw [he]
    exact ⟨rfl, rfl, by show 2 * (u : ℝ) - 1 ≤ -1 + (u' : ℝ) * 2; linarith,
      by show (-1 : ℝ) + (u' : ℝ) * 2 ≤ 1; linarith [u'.2.2]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨.inl ⟨t, ⟨(v.1.1 + 1) / 2, by linarith [u.2.1], by linarith⟩⟩,
      ⟨_, ?_, rfl⟩, ?_⟩
    · show (u : ℝ) ≤ (v.1.1 + 1) / 2
      linarith
    · have he : axisTangle.emb (.inl ⟨t, ⟨(v.1.1 + 1) / 2, by linarith [u.2.1], by linarith⟩⟩)
          = (((-1 : ℝ) + (v.1.1 + 1) / 2 * 2, 0), 0) := line_axis _ _ _
      rw [he]
      exact Prod.ext (Prod.ext (by show (-1 : ℝ) + (v.1.1 + 1) / 2 * 2 = v.1.1; ring) h1.symm)
        h2.symm

/-- Property. An oriented tangle in the ball lies in the closed unit ball. -/
theorem BallTangle.range_emb_subset_unitBall (L : BallTangle p s hs) :
    range L.emb ⊆ unitBall := by
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ range L.N.boundary
  · obtain ⟨y | i, rfl⟩ := hx
    · exact isEmptyElim (α := (OrientedZeroManifold.std 0).Pt) y
    · rw [L.boundary i]
      show (p i).1 ^ 2 + (p i).2 ^ 2 + (0 : ℝ) ^ 2 ≤ 1
      rw [L.onCircle i]
      norm_num
  · exact le_of_lt (L.interior x hx)

/-- Property. An oriented tangle in the ball meets the sphere that bounds the ball exactly in
its end points, which are the points of `I`. -/
theorem BallTangle.emb_notMem_interior_iff (L : BallTangle p s hs) (x : L.N.space) :
    L.emb x ∉ interior unitBall ↔ ∃ i, L.emb x = (p i, 0) := by
  have h : interior unitBall = {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} :=
    interior_ball
  rw [h]
  constructor
  · intro hx
    by_contra hne
    refine hx (L.interior x fun hx' => hne ?_)
    obtain ⟨y | i, rfl⟩ := hx'
    · exact isEmptyElim (α := (OrientedZeroManifold.std 0).Pt) y
    · exact ⟨i, L.boundary i⟩
  · rintro ⟨i, hi⟩ hx
    rw [hi] at hx
    have hx' : (p i).1 ^ 2 + (p i).2 ^ 2 + (0 : ℝ) ^ 2 < 1 := hx
    rw [L.onCircle i] at hx'
    norm_num at hx'

/-- Property. Every point of `I` is an end point of an oriented tangle with the boundary
`(I, s)`. -/
theorem BallTangle.endpoint_mem_range (L : BallTangle p s hs) (i : I) :
    ((p i, 0) : (ℝ × ℝ) × ℝ) ∈ range L.emb :=
  ⟨_, L.boundary i⟩

/-- Property. The arc of an oriented tangle with the boundary `((1, 0), (-1, 0))`, oriented
`(1, -1)`, starts at the minus point `(-1, 0)` and ends at the plus point `(1, 0)`. -/
theorem BallTangle.arc_endpoints (L : BallTangle pBool sBool sBool_balanced)
    (t : Tail (OrientedZeroManifold.std 0) (zeroManifold sBool sBool_balanced)) :
    L.emb (.inl ⟨t, 0⟩) = ((-1, 0), 0) ∧ L.emb (.inl ⟨t, 1⟩) = ((1, 0), 0) := by
  rw [tail_sBool t]
  constructor
  · have h := L.boundary false
    rw [boundary_inr_of_not_isPlus L.N (y := (false : Bool)) (by decide)] at h
    exact h
  · have h := L.boundary true
    rw [boundary_inr_of_isPlus L.N (y := (true : Bool)) (by decide),
      tail_sBool (L.N.arc.symm _)] at h
    exact h

/-- The four points `(± 3 / 5, ± 4 / 5)` of the unit circle: the plus points `(a, true)` on the
right and the minus points `(a, false)` on the left, the points `(true, b)` above and the points
`(false, b)` below. -/
noncomputable def pQuad : Bool × Bool ↪ ℝ × ℝ where
  toFun i := (if i.2 then 3 / 5 else -3 / 5, if i.1 then 4 / 5 else -4 / 5)
  inj' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    cases a <;> cases a' <;> cases b <;> cases b' <;> simp [Prod.ext_iff] at h ⊢ <;> linarith

/-- The row of an arc on the four points: the first coordinate of the minus point at which it
starts. -/
def tailRow (t : Tail (OrientedZeroManifold.std 0) (zeroManifold sQuad sQuad_balanced)) : Bool :=
  t.elim (fun x => isEmptyElim x.1) fun y => y.1.1

/-- The two parallel chords of the unit disc from `(-3 / 5, ± 4 / 5)` to `(3 / 5, ± 4 / 5)`: an
oriented tangle on the source `N₀` of the saddle, with the arcs `x₄ → x₁` above and `x₂ → x₃`
below. -/
noncomputable def chordTangle : BallTangle pQuad sQuad sQuad_balanced where
  onCircle i := by
    rcases i with ⟨a, b⟩
    cases a <;> cases b <;> norm_num [pQuad]
  N := parallelObj
  emb := arcMap parallelObj
    (fun t u => line ((-3 / 5, if tailRow t then 4 / 5 else -4 / 5), 0) ((6 / 5, 0), 0) u) 0
  isEmbedding := isEmbedding_arcMap parallelObj rfl _ _
    (fun _ => (contDiff_line _ _).continuous.comp continuous_subtype_val) (by
      intro t t' u u' h
      rw [line_horizontal, line_horizontal] at h
      have h1 : (-3 / 5 : ℝ) + (u : ℝ) * (6 / 5) = -3 / 5 + (u' : ℝ) * (6 / 5) :=
        congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.1) h
      have h2 : (if tailRow t then (4 / 5 : ℝ) else -4 / 5) =
          if tailRow t' then 4 / 5 else -4 / 5 :=
        congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.2) h
      refine ⟨?_, Subtype.ext (by linarith)⟩
      rcases t with x | ⟨⟨a, b⟩, hb⟩
      · exact isEmptyElim x.1
      rcases t' with x | ⟨⟨a', b'⟩, hb'⟩
      · exact isEmptyElim x.1
      cases b
      · cases b'
        · cases a <;> cases a' <;> simp [tailRow] at h2 ⊢ <;> linarith
        · cases a' <;> exact absurd hb' (by decide)
      · cases a <;> exact absurd hb (by decide))
  boundary i := by
    rcases i with ⟨a, b⟩
    cases b
    · refine (congrArg _ (boundary_inr_of_not_isPlus parallelObj
        (y := ((a, false) : Bool × Bool)) rfl)).trans ?_
      rw [arcMap_inl, line_horizontal]
      cases a <;> norm_num [pQuad, tailRow]
    · have ht : tailRow (parallelObj.arc.symm (.inr ⟨(a, true), rfl⟩)) = a := by
        cases a <;> rfl
      refine (congrArg _ (boundary_inr_of_isPlus parallelObj
        (y := ((a, true) : Bool × Bool)) rfl)).trans ?_
      rw [arcMap_inl, line_horizontal, ht]
      cases a <;> norm_num [pQuad]
  interior x hx := by
    obtain ⟨t, u, rfl, h0, h1⟩ := exists_of_notMem_range_boundary parallelObj rfl hx
    rw [arcMap_inl, line_horizontal]
    split_ifs <;> nlinarith
  regular := ⟨fun t => ⟨line ((-3 / 5, if tailRow t then 4 / 5 else -4 / 5), 0) ((6 / 5, 0), 0),
    contDiff_line _ _, fun u => by
      rw [deriv_line]
      simp, fun _ => rfl⟩, fun j => j.elim0⟩

/-- Example. The source `N₀` of the saddle is the object of an oriented tangle in the ball: the
two parallel chords, which are the parts `-3 / 5 ≤ x ≤ 3 / 5` of the lines `y = ± 4 / 5` of the
plane `z = 0`. -/
theorem range_chordTangle_emb :
    chordTangle.N = parallelObj ∧
      range chordTangle.emb =
        {v | v.2 = 0 ∧ (v.1.2 = 4 / 5 ∨ v.1.2 = -4 / 5) ∧ v.1.1 ∈ Icc (-3 / 5 : ℝ) (3 / 5)} := by
  refine ⟨rfl, ?_⟩
  ext v
  constructor
  · rintro ⟨⟨t, u⟩ | ⟨j, -⟩, rfl⟩
    · have he : chordTangle.emb (.inl ⟨t, u⟩)
          = ((-3 / 5 + (u : ℝ) * (6 / 5), if tailRow t then 4 / 5 else -4 / 5), 0) :=
        line_horizontal _ _ _ _
      rw [he]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · show (if tailRow t then (4 / 5 : ℝ) else -4 / 5) = 4 / 5 ∨
          (if tailRow t then (4 / 5 : ℝ) else -4 / 5) = -4 / 5
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      · show (-3 / 5 : ℝ) ≤ -3 / 5 + (u : ℝ) * (6 / 5)
        linarith [u.2.1]
      · show (-3 / 5 : ℝ) + (u : ℝ) * (6 / 5) ≤ 3 / 5
        linarith [u.2.2]
    · exact j.elim0
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨a, ha⟩ : ∃ a : Bool, v.1.2 = if a then 4 / 5 else -4 / 5 := by
      rcases h2 with h2 | h2
      · exact ⟨true, h2⟩
      · exact ⟨false, h2⟩
    refine ⟨.inl ⟨.inr ⟨(a, false), rfl⟩,
      ⟨(v.1.1 + 3 / 5) * (5 / 6), by linarith, by linarith⟩⟩, ?_⟩
    have he : chordTangle.emb (.inl ⟨.inr ⟨(a, false), rfl⟩,
        ⟨(v.1.1 + 3 / 5) * (5 / 6), by linarith, by linarith⟩⟩)
        = ((-3 / 5 + (v.1.1 + 3 / 5) * (5 / 6) * (6 / 5), if a then 4 / 5 else -4 / 5), 0) :=
      line_horizontal _ _ _ _
    rw [he]
    exact Prod.ext (Prod.ext
      (by show (-3 / 5 : ℝ) + (v.1.1 + 3 / 5) * (5 / 6) * (6 / 5) = v.1.1; ring)
      ha.symm) h1.symm

/-- Example. The arcs of the two parallel chords run from left to right: the part of a chord in
front of its point with the parameter `u` is the part of the chord from the abscissa
`-3 / 5 + 6 u / 5` to `3 / 5`, at the height `4 / 5` for the arc that starts at the upper minus
point and at the height `-4 / 5` for the other one. -/
theorem chordTangle_forwardArc (t : Tail (OrientedZeroManifold.std 0)
    (zeroManifold sQuad sQuad_balanced)) (u : unitInterval) :
    chordTangle.emb '' chordTangle.N.forwardArc (.inl ⟨t, u⟩)
      = {v | v.1.2 = (if tailRow t then 4 / 5 else -4 / 5) ∧ v.2 = 0 ∧
          v.1.1 ∈ Icc (-3 / 5 + (u : ℝ) * (6 / 5)) (3 / 5)} := by
  have he : ∀ u' : unitInterval, chordTangle.emb (.inl ⟨t, u'⟩) =
      ((-3 / 5 + (u' : ℝ) * (6 / 5), if tailRow t then 4 / 5 else -4 / 5), 0) :=
    fun u' => line_horizontal _ _ _ _
  ext v
  constructor
  · rintro ⟨_, ⟨u', huu', rfl⟩, rfl⟩
    have huu'' : (u : ℝ) ≤ u' := huu'
    rw [he]
    exact ⟨rfl, rfl, by show -3 / 5 + (u : ℝ) * (6 / 5) ≤ -3 / 5 + (u' : ℝ) * (6 / 5); linarith,
      by show (-3 / 5 : ℝ) + (u' : ℝ) * (6 / 5) ≤ 3 / 5; linarith [u'.2.2]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨.inl ⟨t, ⟨(v.1.1 + 3 / 5) / (6 / 5), by linarith [u.2.1], by linarith⟩⟩,
      ⟨_, ?_, rfl⟩, ?_⟩
    · show (u : ℝ) ≤ (v.1.1 + 3 / 5) / (6 / 5)
      linarith
    · rw [he]
      exact Prod.ext (Prod.ext (by
        show (-3 / 5 : ℝ) + (v.1.1 + 3 / 5) / (6 / 5) * (6 / 5) = v.1.1
        ring) h1.symm) h2.symm

/-- The two points `(1 / 2, 0)`, for `true`, and `(-1 / 2, 0)`, for `false`, inside the unit
circle. -/
noncomputable def pHalf : Bool ↪ ℝ × ℝ where
  toFun b := if b then (1 / 2, 0) else (-1 / 2, 0)
  inj' := by
    intro b b' h
    cases b <;> cases b' <;> simp [Prod.ext_iff] at h ⊢ <;> linarith

theorem pHalf_true : pHalf true = (1 / 2, 0) := rfl

theorem pHalf_false : pHalf false = (-1 / 2, 0) := rfl

/-- Non-example. No oriented tangle in the ball has its end points at `(1 / 2, 0)` and
`(-1 / 2, 0)`: the end points of a tangle lie on the great circle. -/
theorem isEmpty_ballTangle_pHalf : IsEmpty (BallTangle pHalf sBool sBool_balanced) := by
  refine ⟨fun L => ?_⟩
  have h := L.onCircle true
  rw [pHalf_true] at h
  norm_num at h

/-- The circle of radius `1 / 2` about the centre in the plane of the first two coordinates: an
oriented tangle without end points, with one closed component. -/
noncomputable def circleTangle : BallTangle pEmpty sEmpty sEmpty_balanced where
  onCircle i := i.elim
  N := circleObj
  emb := Sum.elim (fun x => isEmptyElim x.1) fun x => CircleCorner.circlePoint x.2
  isEmbedding := by
    refine (Continuous.isClosedEmbedding (Continuous.sumElim (continuous_sigma fun t =>
      isEmptyElim t) (continuous_sigma fun _ => CircleCorner.continuous_circlePoint))
      ?_).isEmbedding
    rintro (⟨t, -⟩ | ⟨j, θ⟩) (⟨t', -⟩ | ⟨j', θ'⟩) h
    · exact isEmptyElim t
    · exact isEmptyElim t
    · exact isEmptyElim t'
    · have hj : ∀ a b : Fin 1, a = b := fun a b => Subsingleton.elim a b
      obtain rfl : j = j' := hj j j'
      have h' : CircleCorner.circlePoint θ = CircleCorner.circlePoint θ' := h
      rw [CircleCorner.circlePoint_injective h']
  boundary i := i.elim
  interior x _ := by
    rcases x with ⟨t, -⟩ | ⟨j, θ⟩
    · exact isEmptyElim t
    · have h := CircleCorner.circlePoint_sq θ
      show (CircleCorner.circlePoint θ).1.1 ^ 2 + (CircleCorner.circlePoint θ).1.2 ^ 2 +
        (0 : ℝ) ^ 2 < 1
      rw [h]
      norm_num
  regular := ⟨fun t => isEmptyElim t, fun _ => ⟨CircleCorner.circlePath,
    CircleCorner.contDiff_circlePath, CircleCorner.deriv_circlePath_ne,
    fun θ => CircleCorner.circlePoint_coe θ⟩⟩

/-- The circle tangle is the circle of radius `1 / 2` about the centre in the plane of the first
two coordinates. -/
theorem range_circleTangle_emb :
    range circleTangle.emb = {v | v.1.1 ^ 2 + v.1.2 ^ 2 = 1 / 4 ∧ v.2 = 0} := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    rcases x with ⟨t, -⟩ | ⟨j, θ⟩
    · exact isEmptyElim t
    · exact ⟨CircleCorner.circlePoint_sq θ, rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨θ, hθ⟩ := CircleCorner.exists_circlePoint_eq h1 h2
    exact ⟨.inr ⟨(0 : Fin 1), θ⟩, hθ⟩

/-- Example. There is an oriented tangle with a closed component: the circle of radius `1 / 2`
about the centre in the plane of the first two coordinates is an oriented tangle without end
points. -/
theorem exists_ballTangle_circle :
    ∃ L : BallTangle pEmpty sEmpty sEmpty_balanced, L.N.circles = 1 ∧
      range L.emb = {v | v.1.1 ^ 2 + v.1.2 ^ 2 = 1 / 4 ∧ v.2 = 0} :=
  ⟨circleTangle, rfl, range_circleTangle_emb⟩

/-- Property. The closed components of an oriented tangle lie in the open ball. -/
theorem BallTangle.circle_mem_interior (L : BallTangle p s hs) (j : Fin L.N.circles)
    (θ : AddCircle (1 : ℝ)) : L.emb (.inr ⟨j, θ⟩) ∈ interior unitBall := by
  have h : interior unitBall = {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} :=
    interior_ball
  rw [h]
  refine L.interior _ ?_
  rintro ⟨y | i, hy⟩
  · exact isEmptyElim (α := (OrientedZeroManifold.std 0).Pt) y
  · by_cases hi : (zeroManifold s hs).isPlus i = true
    · rw [boundary_inr_of_isPlus _ hi] at hy
      exact Sum.inl_ne_inr hy
    · rw [boundary_inr_of_not_isPlus _ (Bool.eq_false_of_not_eq_true hi)] at hy
      exact Sum.inl_ne_inr hy

/-- Property. Every closed component of an oriented tangle is an embedded circle. -/
theorem BallTangle.isEmbedding_circle (L : BallTangle p s hs) (j : Fin L.N.circles) :
    Topology.IsEmbedding fun θ : AddCircle (1 : ℝ) => L.emb (.inr ⟨j, θ⟩) :=
  L.isEmbedding.comp (Topology.IsEmbedding.inr.comp Topology.IsEmbedding.sigmaMk)

/-- Non-example. Two arcs that cross are not a tangle: the two diameters of the unit disc through
the four points `pQuad` cross at the centre, and no oriented tangle with these end points has
their union as its image. -/
theorem not_exists_ballTangle_crossed :
    ¬ ∃ L : BallTangle pQuad sQuad sQuad_balanced,
      range L.emb = segment ℝ (((-3 / 5, -4 / 5), 0) : (ℝ × ℝ) × ℝ) ((3 / 5, 4 / 5), 0) ∪
        segment ℝ (((-3 / 5, 4 / 5), 0) : (ℝ × ℝ) × ℝ) ((3 / 5, -4 / 5), 0) := by
  rintro ⟨L, hL⟩
  have hconn : IsPreconnected (range L.emb) := by
    rw [hL]
    refine IsPreconnected.union (((0, 0), 0) : (ℝ × ℝ) × ℝ) ?_ ?_
      (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected
    · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp <;> norm_num
    · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp <;> norm_num
  rw [← image_univ, L.isEmbedding.isInducing.isPreconnected_image] at hconn
  have hf : Continuous (Sum.elim (fun x => tailRow x.1) fun _ => false : L.N.space → Bool) :=
    Continuous.sumElim (continuous_sigma fun t =>
      (continuous_const : Continuous fun _ : unitInterval => tailRow t)) continuous_const
  have h := hconn.constant hf.continuousOn
    (mem_univ (.inl ⟨.inr ⟨(true, false), by decide⟩, 0⟩))
    (mem_univ (.inl ⟨.inr ⟨(false, false), by decide⟩, 0⟩))
  exact Bool.noConfusion h

/-- Non-example. A curve with a corner is not a tangle: no oriented tangle with the end points
`(1, 0)` and `(-1, 0)` has as its image the union of the segments from `(-1, 0, 0)` to
`(0, 1 / 2, 0)` and from there to `(1, 0, 0)`. -/
theorem not_exists_ballTangle_corner :
    ¬ ∃ L : BallTangle pBool sBool sBool_balanced,
      range L.emb = segment ℝ (((-1, 0), 0) : (ℝ × ℝ) × ℝ) ((0, 1 / 2), 0) ∪
        segment ℝ (((0, 1 / 2), 0) : (ℝ × ℝ) × ℝ) ((1, 0), 0) := by
  rintro ⟨L, hL⟩
  have hmem : ∀ x, L.emb x ∈ segment ℝ (((-1, 0), 0) : (ℝ × ℝ) × ℝ) ((0, 1 / 2), 0) ∪
      segment ℝ (((0, 1 / 2), 0) : (ℝ × ℝ) × ℝ) ((1, 0), 0) := fun x => hL ▸ mem_range_self x
  obtain ⟨x, hx⟩ : (((0, 1 / 2), 0) : (ℝ × ℝ) × ℝ) ∈ range L.emb := by
    rw [hL]
    exact Or.inl (right_mem_segment ℝ _ _)
  have hxb : x ∉ range L.N.boundary := by
    rintro ⟨y | i, rfl⟩
    · exact isEmptyElim (α := (OrientedZeroManifold.std 0).Pt) y
    · rw [L.boundary i] at hx
      have h2 : (pBool i).2 = 1 / 2 := congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.2) hx
      cases i <;> simp [pBool_true, pBool_false] at h2
  rcases x with ⟨t, u⟩ | ⟨j, θ⟩
  · obtain ⟨γ, hγ, hne, hγu⟩ := L.regular.1 t
    have h0 : (0 : ℝ) < u := lt_of_le_of_ne u.2.1 fun h => hxb (by
      obtain rfl : u = 0 := Subtype.ext h.symm
      exact inl_zero_mem_range_boundary _ t)
    have h1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h => hxb (by
      obtain rfl : u = 1 := Subtype.ext h
      exact inl_one_mem_range_boundary _ t)
    refine hne u (CircleCorner.deriv_eq_zero_of_corner hγ ?_ ((hγu u).symm.trans hx))
    filter_upwards [Icc_mem_nhds h0 h1] with u' hu'
    rw [← hγu ⟨u', hu'⟩]
    exact hmem _
  · obtain ⟨γ, hγ, hne, hγθ⟩ := L.regular.2 j
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
    refine hne r (CircleCorner.deriv_eq_zero_of_corner hγ
      (Filter.Eventually.of_forall fun r' => ?_) ((hγθ r).symm.trans hx))
    rw [← hγθ r']
    exact hmem _

/-! ### Tests of `unitBall` and `TangleCobordism` -/

/-- Property. The unit ball lies in the cube with the sides `[-1, 1]`. -/
theorem unitBall_subset_cube :
    unitBall ⊆ {v | |v.1.1| ≤ 1 ∧ |v.1.2| ≤ 1 ∧ |v.2| ≤ 1} := by
  intro v hv
  have hv' : v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 ≤ 1 := hv
  refine ⟨abs_le_one_iff_mul_self_le_one.2 ?_, abs_le_one_iff_mul_self_le_one.2 ?_,
    abs_le_one_iff_mul_self_le_one.2 ?_⟩ <;> nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2,
      sq_nonneg v.2]

/-- Example. The centre lies in the unit ball, the point `(1, 0, 0)` on its boundary, and the
point `(1, 1, 0)` outside. -/
theorem mem_unitBall_examples :
    (((0, 0), 0) : (ℝ × ℝ) × ℝ) ∈ interior unitBall ∧
      (((1, 0), 0) : (ℝ × ℝ) × ℝ) ∈ unitBall \ interior unitBall ∧
      (((1, 1), 0) : (ℝ × ℝ) × ℝ) ∉ unitBall := by
  refine ⟨(axis_mem_interior_unitBall 0).2 (by norm_num), ⟨?_, fun h => ?_⟩, fun h => ?_⟩
  · show (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ 1
    norm_num
  · have := (axis_mem_interior_unitBall 1).1 h
    norm_num at this
  · have h' : (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ 1 := h
    norm_num at h'

variable {L₀ L₁ : BallTangle p s hs}

/-- Example. The flat strip over the diameter is the product of the diameter and the
interval. -/
theorem axisStrip_carrier : axisStrip.carrier = range axisTangle.emb ×ˢ Icc (0 : ℝ) 1 := by
  rw [range_axisTangle_emb]
  ext q
  exact ⟨fun hq => ⟨⟨hq.1, hq.2.1, hq.2.2.1⟩, hq.2.2.2⟩,
    fun hq => ⟨hq.1.1, hq.1.2.1, hq.1.2.2, hq.2⟩⟩

/-- Property. The surface of a tangle cobordism is closed. -/
theorem TangleCobordism.isClosed_carrier (S : TangleCobordism L₀ L₁) : IsClosed S.carrier :=
  S.isCompact.isClosed

/-- Property. The surface of a tangle cobordism lies in the box `[-1, 1]³ × [0, 1]`. -/
theorem TangleCobordism.carrier_subset_box (S : TangleCobordism L₀ L₁) :
    S.carrier ⊆
      {q | |q.1.1.1| ≤ 1 ∧ |q.1.1.2| ≤ 1 ∧ |q.1.2| ≤ 1 ∧ q.2 ∈ Icc (0 : ℝ) 1} := by
  intro q hq
  have h := unitBall_subset_cube (S.subset hq).1
  exact ⟨h.1, h.2.1, h.2.2, (S.subset hq).2⟩

/-- Property. A tangle cobordism from `L₀` to `L₁` meets the bottom of the cylinder in `L₀` and
its top in `L₁`. -/
theorem TangleCobordism.bottom_top (S : TangleCobordism L₀ L₁) :
    {v | (v, (0 : ℝ)) ∈ S.carrier} = range L₀.emb ∧
      {v | (v, (1 : ℝ)) ∈ S.carrier} = range L₁.emb := by
  obtain ⟨ε, hε, h⟩ := S.collar
  constructor
  · ext v
    exact (h (v, 0)).1 ⟨le_refl _, hε.le⟩
  · ext v
    exact (h (v, 1)).2 ⟨by show (1 : ℝ) - ε ≤ 1; linarith, le_refl _⟩

/-- Property. The surface of a tangle cobordism meets the side of the cylinder, the product of
the sphere and the interval, only over the points of `I`. -/
theorem TangleCobordism.eq_of_mem_sphere (S : TangleCobordism L₀ L₁)
    {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ S.carrier)
    (h : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + q.1.2 ^ 2 = 1) : ∃ i, q.1 = (p i, 0) := by
  refine (S.side q hq).1 fun hi => ?_
  have h' : interior unitBall = {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} :=
    interior_ball
  rw [h'] at hi
  exact absurd h (ne_of_lt hi)

/-- Non-example. The lower half of the flat strip over the diameter is not a tangle cobordism
from the diameter to itself: it does not reach the top of the cylinder. -/
theorem not_exists_tangleCobordism_half :
    ¬ ∃ S : TangleCobordism axisTangle axisTangle,
      S.carrier = rect (Icc (-1) 1) (Icc 0 (1 / 2)) := by
  rintro ⟨S, hS⟩
  have h := (TangleCobordism.bottom_top S).2
  have h0 : (((0, 0), 0) : (ℝ × ℝ) × ℝ) ∈ range axisTangle.emb := by
    rw [range_axisTangle_emb]
    exact ⟨rfl, rfl, by norm_num, by norm_num⟩
  rw [← h, mem_ofPred_eq, hS] at h0
  have h1 : (1 : ℝ) ≤ 1 / 2 := h0.2.2.2.2
  norm_num at h1

/-- Non-example. A surface with an extra point is not a tangle cobordism: the flat strip over
the diameter together with the point `(0, 1 / 2, 0, 1 / 2)` off the strip is not the surface of
a tangle cobordism from the diameter to itself, because this point has no neighbourhood in it
that is homeomorphic to the plane. -/
theorem not_exists_tangleCobordism_extra_point :
    ¬ ∃ S : TangleCobordism axisTangle axisTangle,
      S.carrier = rect (Icc (-1) 1) (Icc 0 1) ∪ {(((0, 1 / 2), 0), 1 / 2)} := by
  rintro ⟨S, hS⟩
  have hq : ((((0, 1 / 2), 0), 1 / 2) : ((ℝ × ℝ) × ℝ) × ℝ) ∈ S.carrier := by
    rw [hS]
    exact Or.inr rfl
  have hint : (((0, 1 / 2), 0) : (ℝ × ℝ) × ℝ) ∈ interior unitBall := by
    have h : interior unitBall = {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} :=
      interior_ball
    rw [h]
    show (0 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1
    norm_num
  obtain ⟨V, -, hqV, ⟨e⟩⟩ := S.locallyEuclidean _ hq hint ⟨by norm_num, by norm_num⟩
  have hopen : IsOpen ({⟨_, hq, hqV⟩} : Set (S.carrier ∩ V : Set _)) := by
    have h : ({⟨_, hq, hqV⟩} : Set (S.carrier ∩ V : Set _)) =
        (fun x : (S.carrier ∩ V : Set _) => x.1.1.1.2) ⁻¹' Ioi (1 / 4) := by
      ext x
      constructor
      · rintro rfl
        show (1 / 4 : ℝ) < 1 / 2
        norm_num
      · intro hx
        have hx' : (1 / 4 : ℝ) < x.1.1.1.2 := hx
        rcases hS.subset x.2.1 with h | h
        · have h0 : x.1.1.1.2 = 0 := h.1
          linarith
        · exact Subtype.ext h
    rw [h]
    exact isOpen_Ioi.preimage (by fun_prop)
  have h2 : IsOpen ({e ⟨_, hq, hqV⟩} : Set (ℝ × ℝ)) := by
    have h := e.isOpenMap _ hopen
    rwa [image_singleton] at h
  rcases isClopen_iff.1 (⟨isClosed_singleton, h2⟩ : IsClopen ({e ⟨_, hq, hqV⟩} : Set (ℝ × ℝ)))
    with h | h
  · exact singleton_ne_empty _ h
  · have h0 : ((0 : ℝ), (0 : ℝ)) ∈ ({e ⟨_, hq, hqV⟩} : Set (ℝ × ℝ)) := h ▸ mem_univ _
    have h1 : ((1 : ℝ), (0 : ℝ)) ∈ ({e ⟨_, hq, hqV⟩} : Set (ℝ × ℝ)) := h ▸ mem_univ _
    have h3 : ((0 : ℝ), (0 : ℝ)) = ((1 : ℝ), (0 : ℝ)) := h0.trans h1.symm
    exact absurd (congrArg Prod.fst h3) (by norm_num)

/-- Non-example. A surface with a third sheet is not a tangle cobordism: the flat strip over the
diameter together with a fin, the rectangle `x = z = 0`, `0 ≤ y ≤ 1 / 2`, `1 / 4 ≤ t ≤ 3 / 4`
glued to it along a segment, is not the surface of a tangle cobordism from the diameter to
itself, because at the point `(0, 0, 0, 1 / 2)` of this segment its tangent directions span a
space of dimension three, so that no orientation has a frame there. -/
theorem not_exists_tangleCobordism_fin :
    ¬ ∃ S : TangleCobordism axisTangle axisTangle,
      S.carrier = rect (Icc (-1) 1) (Icc 0 1) ∪
        {q | q.1.1.1 = 0 ∧ q.1.2 = 0 ∧ q.1.1.2 ∈ Icc 0 (1 / 2) ∧ q.2 ∈ Icc (1 / 4) (3 / 4)} := by
  rintro ⟨S, hS⟩
  have hq : ((((0, 0), 0), 1 / 2) : ((ℝ × ℝ) × ℝ) × ℝ) ∈ S.carrier := by
    rw [hS]
    exact Or.inl ⟨rfl, rfl, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨u, v, hspan, -, -⟩ := S.orientation.exists_frame ⟨_, hq⟩
  have key : ∀ w : ((ℝ × ℝ) × ℝ) × ℝ,
      (∀ θ ∈ Icc (0 : ℝ) 1, ((((0, 0), 0), 1 / 2) : ((ℝ × ℝ) × ℝ) × ℝ) + θ • w ∈ S.carrier) →
      ∃ a b : ℝ, a • u + b • v = w := by
    intro w hw
    have hseg : segment ℝ ((((0, 0), 0), 1 / 2) : ((ℝ × ℝ) × ℝ) × ℝ)
        ((((0, 0), 0), 1 / 2) + w) ⊆ S.carrier := by
      rw [segment_eq_image']
      rintro _ ⟨θ, hθ, rfl⟩
      rw [add_sub_cancel_left]
      exact hw θ hθ
    have h := mem_tangentConeAt_of_segment_subset hseg
    rw [add_sub_cancel_left] at h
    exact Submodule.mem_span_pair.1 (hspan ▸ Submodule.subset_span h)
  obtain ⟨a₁, b₁, h₁⟩ := key (((1 / 2, 0), 0), 0) fun θ hθ => by
    rw [hS]
    refine Or.inl ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith [hθ.1, hθ.2]
  obtain ⟨a₂, b₂, h₂⟩ := key (((0, 1 / 2), 0), 0) fun θ hθ => by
    rw [hS]
    refine Or.inr ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith [hθ.1, hθ.2]
  obtain ⟨a₃, b₃, h₃⟩ := key (((0, 0), 0), 1 / 4) fun θ hθ => by
    rw [hS]
    refine Or.inl ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> linarith [hθ.1, hθ.2]
  have h1x : a₁ * u.1.1.1 + b₁ * v.1.1.1 = 1 / 2 := congrArg (fun w => w.1.1.1) h₁
  have h1y : a₁ * u.1.1.2 + b₁ * v.1.1.2 = 0 := congrArg (fun w => w.1.1.2) h₁
  have h1t : a₁ * u.2 + b₁ * v.2 = 0 := congrArg (fun w => w.2) h₁
  have h2x : a₂ * u.1.1.1 + b₂ * v.1.1.1 = 0 := congrArg (fun w => w.1.1.1) h₂
  have h2y : a₂ * u.1.1.2 + b₂ * v.1.1.2 = 1 / 2 := congrArg (fun w => w.1.1.2) h₂
  have h2t : a₂ * u.2 + b₂ * v.2 = 0 := congrArg (fun w => w.2) h₂
  have h3t : a₃ * u.2 + b₃ * v.2 = 1 / 4 := congrArg (fun w => w.2) h₃
  have h12 : (a₁ * b₂ - a₂ * b₁) * (u.1.1.1 * v.1.1.2 - u.1.1.2 * v.1.1.1) = 1 / 4 := by
    linear_combination (a₂ * u.1.1.2 + b₂ * v.1.1.2) * h1x + (1 / 2) * h2y -
      (a₂ * u.1.1.1 + b₂ * v.1.1.1) * h1y
  have hc : (a₁ * b₂ - a₂ * b₁) * (1 / 4) = 0 := by
    linear_combination -(a₂ * b₃ - a₃ * b₂) * h1t - (a₃ * b₁ - a₁ * b₃) * h2t -
      (a₁ * b₂ - a₂ * b₁) * h3t
  have h0 : a₁ * b₂ - a₂ * b₁ = 0 := by linarith
  rw [h0, zero_mul] at h12
  norm_num at h12

/-- Example. The flat strip over the diameter is oriented by the direction of the diameter
followed by the direction of the time. -/
theorem exists_tangleCobordism_orientation_pos :
    ∃ S : TangleCobordism axisTangle axisTangle, ∀ q, 0 < S.orientation.toFun q 0 3 :=
  ⟨axisStrip, fun _ => by
    show 0 < frame 0 3
    rw [frame_zero_three]
    exact one_pos⟩

/-- Property. Every tangle cobordism from the diameter is oriented, at the points of its bottom
other than the end of the diameter, by the direction of the diameter followed by the direction
of the time. -/
theorem TangleCobordism.orientation_bottom_pos (S : TangleCobordism axisTangle axisTangle)
    (q : S.carrier) {x : ℝ} (hx : x ∈ Ico (-1 : ℝ) 1) (hq : q.1 = pt x 0) :
    0 < S.orientation.toFun q 0 3 := by
  let u : unitInterval := ⟨(x + 1) / 2, by linarith [hx.1], by linarith [hx.2]⟩
  let t : Tail (OrientedZeroManifold.std 0) (zeroManifold sBool sBool_balanced) :=
    .inr ⟨false, by decide⟩
  have he : axisTangle.emb (.inl ⟨t, u⟩) = (((-1 : ℝ) + (x + 1) / 2 * 2, 0), 0) :=
    line_axis _ _ _
  have he' : axisTangle.emb (.inl ⟨t, u⟩) = ((x, 0), 0) := by
    rw [he]
    exact Prod.ext (Prod.ext (by show (-1 : ℝ) + (x + 1) / 2 * 2 = x; ring) rfl) rfl
  have hw : (((1 - x, 0), 0) : (ℝ × ℝ) × ℝ) ∈ posTangentConeAt
      (axisTangle.emb '' axisTangle.N.forwardArc (.inl ⟨t, u⟩)) (axisTangle.emb (.inl ⟨t, u⟩)) := by
    refine mem_posTangentConeAt_of_segment_subset ?_
    rw [axisTangle_forwardArc, he']
    have hc : Convex ℝ {v : (ℝ × ℝ) × ℝ | v.1.2 = 0 ∧ v.2 = 0 ∧
        v.1.1 ∈ Icc (2 * ((x + 1) / 2) - 1) 1} := by
      intro v hv v' hv' a b ha hb hab
      refine ⟨?_, ?_, ?_⟩
      · show a * v.1.2 + b * v'.1.2 = 0
        rw [hv.1, hv'.1, mul_zero, mul_zero, add_zero]
      · show a * v.2 + b * v'.2 = 0
        rw [hv.2.1, hv'.2.1, mul_zero, mul_zero, add_zero]
      · exact convex_Icc _ _ hv.2.2 hv'.2.2 ha hb hab
    refine hc.segment_subset ⟨rfl, rfl, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
    · show 2 * ((x + 1) / 2) - 1 ≤ x
      linarith
    · exact hx.2.le
    · show (0 : ℝ) + 0 = 0
      norm_num
    · show (0 : ℝ) + 0 = 0
      norm_num
    · show 2 * ((x + 1) / 2) - 1 ≤ x + (1 - x)
      linarith [hx.2]
    · show x + (1 - x) ≤ 1
      linarith
  obtain ⟨c, hc, h⟩ := S.orientation_boundary q axisTangle (.inl ⟨t, u⟩)
    (Or.inl ⟨rfl, by rw [hq]; rfl⟩) (by rw [hq, he']; rfl) _ hw (by
      intro h0
      have : (1 - x : ℝ) = 0 := congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.1) h0
      linarith [hx.2])
  rw [h]
  show 0 < c * ((1 - x) * 1 - 0 * 0)
  rw [mul_one, mul_zero, sub_zero]
  exact mul_pos hc (by linarith [hx.2])

/-- Example. A closed surface in the interior of the solid cylinder is a tangle cobordism from
the empty tangle to itself: there is such a cobordism on a torus. -/
theorem exists_tangleCobordism_closed :
    ∃ S : TangleCobordism emptyTangle emptyTangle, S.carrier.Nonempty ∧
      S.carrier ⊆ interior unitBall ×ˢ Ioo (0 : ℝ) 1 ∧
      ∀ q ∈ S.carrier, ∃ V, IsOpen V ∧ q ∈ V ∧ Nonempty ((S.carrier ∩ V : Set _) ≃ₜ ℝ × ℝ) := by
  refine ⟨torusSurface, ⟨(((1 / 2, 0), 1 / 4), 1 / 2), by norm_num, by norm_num⟩, fun q hq => ?_,
    fun q hq => CliffordTorus.exists_chart_torus hq⟩
  have h : interior unitBall = {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} :=
    interior_ball
  have h4 := (CliffordTorus.abs_le_of_mem_torus hq).2.2.2
  rw [abs_le] at h4
  rw [h]
  refine ⟨?_, by linarith [h4.1], by linarith [h4.2]⟩
  show q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + q.1.2 ^ 2 < 1
  nlinarith [hq.1, hq.2, sq_nonneg (q.2 - 1 / 2)]

/-! ### Tests of `TangleCobordism.IsIsotopic` -/

/-- The solid cylinder, the product of the unit ball and the interval, is convex. -/
theorem convex_cylinder : Convex ℝ (unitBall ×ˢ Icc (0 : ℝ) 1) := by
  refine Convex.prod (fun v hv v' hv' a b ha hb hab => ?_) (convex_Icc _ _)
  have key : ∀ x x' : ℝ, (a * x + b * x') ^ 2 ≤ a * x ^ 2 + b * x' ^ 2 := by
    intro x x'
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - x'))]
  have hv1 : v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 ≤ 1 := hv
  have hv2 : v'.1.1 ^ 2 + v'.1.2 ^ 2 + v'.2 ^ 2 ≤ 1 := hv'
  show (a * v.1.1 + b * v'.1.1) ^ 2 + (a * v.1.2 + b * v'.1.2) ^ 2 + (a * v.2 + b * v'.2) ^ 2 ≤ 1
  nlinarith [key v.1.1 v'.1.1, key v.1.2 v'.1.2, key v.2 v'.2, mul_le_mul_of_nonneg_left hv1 ha,
    mul_le_mul_of_nonneg_left hv2 hb]

/-- The solid cylinder has unique derivatives. -/
theorem uniqueDiffOn_cylinder : UniqueDiffOn ℝ (unitBall ×ˢ Icc (0 : ℝ) 1) := by
  refine uniqueDiffOn_convex convex_cylinder ⟨(((0, 0), 0), 1 / 2), ?_⟩
  rw [interior_prod_eq, interior_Icc]
  exact ⟨(axis_mem_interior_unitBall 0).2 (by norm_num), by norm_num, by norm_num⟩

/-- The solid cylinder is compact. -/
theorem isCompact_cylinder : IsCompact (unitBall ×ˢ Icc (0 : ℝ) 1) := by
  refine IsCompact.prod (IsCompact.of_isClosed_subset
    (isCompact_Icc (a := (((-1 : ℝ), (-1 : ℝ)), (-1 : ℝ))) (b := ((1, 1), 1))) ?_ fun v hv => ?_)
    isCompact_Icc
  · exact isClosed_le (by fun_prop) continuous_const
  · obtain ⟨h1, h2, h3⟩ := unitBall_subset_cube hv
    exact ⟨⟨⟨(abs_le.1 h1).1, (abs_le.1 h2).1⟩, (abs_le.1 h3).1⟩,
      ⟨⟨(abs_le.1 h1).2, (abs_le.1 h2).2⟩, (abs_le.1 h3).2⟩⟩

/-- The open solid cylinder, outside of which an isotopy moves no point, lies in the solid
cylinder. -/
theorem open_cylinder_subset :
    interior unitBall ×ˢ Ioo (0 : ℝ) 1 ⊆ unitBall ×ˢ Icc (0 : ℝ) 1 :=
  prod_mono interior_subset Ioo_subset_Icc_self

/-- Example. Every tangle cobordism is isotopic to itself, by the isotopy that does not
move. -/
theorem TangleCobordism.isIsotopic_refl (S : TangleCobordism L₀ L₁) : S.IsIsotopic S := by
  have hd : ∀ q ∈ (univ : Set unitInterval) ×ˢ (unitBall ×ˢ Icc (0 : ℝ) 1),
      fderivWithin ℝ (fun x : ((ℝ × ℝ) × ℝ) × ℝ => x) (unitBall ×ˢ Icc (0 : ℝ) 1) q.2
        = ContinuousLinearMap.id ℝ _ :=
    fun q hq => fderivWithin_fun_id (uniqueDiffOn_cylinder _ hq.2)
  refine ⟨fun _ => Homeomorph.refl _, continuous_snd, fun _ => ⟨contDiffOn_id, contDiffOn_id⟩,
    ⟨continuousOn_const.congr hd, continuousOn_const.congr hd⟩, fun _ => rfl, fun _ _ _ => rfl,
    image_id _, ?_⟩
  intro q q' hqq' e c
  obtain rfl : q' = q := Subtype.ext hqq'
  refine ⟨1, one_pos, ?_⟩
  have h := hd (0, q'.1) ⟨mem_univ _, S.subset q'.2⟩
  funext a b
  show S.orientation.toFun q' a b = 1 * ∑ i, ∑ j,
    c (fderivWithin ℝ (fun x : ((ℝ × ℝ) × ℝ) × ℝ => x) (unitBall ×ˢ Icc (0 : ℝ) 1) q'.1 (e i)) a *
      S.orientation.toFun q' i j *
      c (fderivWithin ℝ (fun x : ((ℝ × ℝ) × ℝ) × ℝ => x) (unitBall ×ˢ Icc (0 : ℝ) 1) q'.1 (e j)) b
  rw [h]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four, e, c]

/-- Property. Isotopy of tangle cobordisms is symmetric: the inverses of the homeomorphisms of an
isotopy from `S` to `S'` make up an isotopy from `S'` to `S`. The inverses are jointly continuous
because the isotopy moves no point outside the compact cylinder, they are differentiable on the
cylinder with continuous derivatives by the definition, and the derivative of the inverse of the
end carries the orientation back. -/
theorem TangleCobordism.IsIsotopic.symm {S S' : TangleCobordism L₀ L₁} (h : S.IsIsotopic S') :
    S'.IsIsotopic S := by
  obtain ⟨H, hc, hd, ⟨hf, hf'⟩, h0, hfix, him, hor⟩ := h
  refine ⟨fun t => (H t).symm, ?_, fun t => ⟨(hd t).2, (hd t).1⟩, ⟨hf', hf⟩, fun q => ?_,
    fun t => IsotopyCalculus.symm_fixes (H t).toEquiv (hfix t), ?_, ?_⟩
  · exact IsotopyCalculus.continuous_symm_of_fixes H hc (isOpen_interior.prod isOpen_Ioo)
      isCompact_cylinder open_cylinder_subset hfix
  · exact (H 0).symm_apply_eq.2 (h0 q).symm
  · rw [← him]
    exact (H 1).symm_image_image _
  · intro q' q hq e c
    have hq' : q'.1 = H 1 q.1 := by rw [hq, Homeomorph.apply_symm_apply]
    obtain ⟨r, hr, horr⟩ := hor q q' hq'
    refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
    have hB : q.1 ∈ unitBall ×ˢ Icc (0 : ℝ) 1 := S.subset q.2
    have hm : MapsTo (H 1) (unitBall ×ˢ Icc (0 : ℝ) 1) (unitBall ×ˢ Icc (0 : ℝ) 1) :=
      IsotopyCalculus.mapsTo_of_fixes (H 1).toEquiv open_cylinder_subset (hfix 1)
    have hcomp : (fderivWithin ℝ (H 1).symm (unitBall ×ˢ Icc (0 : ℝ) 1) q'.1).comp
        (fderivWithin ℝ (H 1) (unitBall ×ˢ Icc (0 : ℝ) 1) q.1) = ContinuousLinearMap.id ℝ _ := by
      rw [hq', ← fderivWithin_comp q.1 (((hd 1).2.differentiableOn one_ne_zero) _ (hm hB))
        (((hd 1).1.differentiableOn one_ne_zero) _ hB) hm (uniqueDiffOn_cylinder _ hB),
        (H 1).symm_comp_self]
      exact fderivWithin_id (uniqueDiffOn_cylinder _ hB)
    have horr' : S'.orientation.toFun q' = fun a b => r * IsotopyCalculus.push
        (fderivWithin ℝ (H 1) (unitBall ×ˢ Icc (0 : ℝ) 1) q.1) (S.orientation.toFun q) a b := horr
    show S.orientation.toFun q = fun a b => r⁻¹ * IsotopyCalculus.push
      (fderivWithin ℝ (H 1).symm (unitBall ×ˢ Icc (0 : ℝ) 1) q'.1) (S'.orientation.toFun q') a b
    rw [horr', IsotopyCalculus.push_smul, ← IsotopyCalculus.push_comp, hcomp,
      IsotopyCalculus.push_id]
    funext a b
    rw [inv_mul_cancel_left₀ hr.ne']

/-- Property. Isotopy of tangle cobordisms is transitive: the composites of the homeomorphisms of
an isotopy from `S` to `S'` with those of an isotopy from `S'` to `S''` make up an isotopy from
`S` to `S''`, by the chain rule on the cylinder, which every homeomorphism of an isotopy maps
into itself. -/
theorem TangleCobordism.IsIsotopic.trans {S S' S'' : TangleCobordism L₀ L₁}
    (h : S.IsIsotopic S') (h' : S'.IsIsotopic S'') : S.IsIsotopic S'' := by
  obtain ⟨H, hc, hd, ⟨hf, hfs⟩, h0, hfix, him, hor⟩ := h
  obtain ⟨H', hc', hd', ⟨hf', hfs'⟩, h0', hfix', him', hor'⟩ := h'
  have hm : ∀ t, MapsTo (H t) (unitBall ×ˢ Icc (0 : ℝ) 1) (unitBall ×ˢ Icc (0 : ℝ) 1) :=
    fun t => IsotopyCalculus.mapsTo_of_fixes (H t).toEquiv open_cylinder_subset (hfix t)
  have hms' : ∀ t, MapsTo (H' t).symm (unitBall ×ˢ Icc (0 : ℝ) 1) (unitBall ×ˢ Icc (0 : ℝ) 1) :=
    fun t => IsotopyCalculus.mapsTo_of_fixes (H' t).symm.toEquiv open_cylinder_subset
      (IsotopyCalculus.symm_fixes (H' t).toEquiv (hfix' t))
  have hcs' : Continuous fun q : unitInterval × (((ℝ × ℝ) × ℝ) × ℝ) => (H' q.1).symm q.2 :=
    IsotopyCalculus.continuous_symm_of_fixes H' hc' (isOpen_interior.prod isOpen_Ioo)
      isCompact_cylinder open_cylinder_subset hfix'
  have hD : ∀ (t : unitInterval) (q : ((ℝ × ℝ) × ℝ) × ℝ), q ∈ unitBall ×ˢ Icc (0 : ℝ) 1 →
      fderivWithin ℝ ((H t).trans (H' t)) (unitBall ×ˢ Icc (0 : ℝ) 1) q =
        (fderivWithin ℝ (H' t) (unitBall ×ˢ Icc (0 : ℝ) 1) (H t q)).comp
          (fderivWithin ℝ (H t) (unitBall ×ˢ Icc (0 : ℝ) 1) q) := fun t q hq =>
    fderivWithin_comp q (((hd' t).1.differentiableOn one_ne_zero) _ (hm t hq))
      (((hd t).1.differentiableOn one_ne_zero) _ hq) (hm t) (uniqueDiffOn_cylinder _ hq)
  have hDs : ∀ (t : unitInterval) (q : ((ℝ × ℝ) × ℝ) × ℝ), q ∈ unitBall ×ˢ Icc (0 : ℝ) 1 →
      fderivWithin ℝ ((H t).trans (H' t)).symm (unitBall ×ˢ Icc (0 : ℝ) 1) q =
        (fderivWithin ℝ (H t).symm (unitBall ×ˢ Icc (0 : ℝ) 1) ((H' t).symm q)).comp
          (fderivWithin ℝ (H' t).symm (unitBall ×ˢ Icc (0 : ℝ) 1) q) := fun t q hq =>
    fderivWithin_comp q (((hd t).2.differentiableOn one_ne_zero) _ (hms' t hq))
      (((hd' t).2.differentiableOn one_ne_zero) _ hq) (hms' t) (uniqueDiffOn_cylinder _ hq)
  refine ⟨fun t => (H t).trans (H' t), hc'.comp (continuous_fst.prodMk hc),
    fun t => ⟨(hd' t).1.comp (hd t).1 (hm t), (hd t).2.comp (hd' t).2 (hms' t)⟩, ⟨?_, ?_⟩,
    fun q => ?_, fun t q hq => ?_, ?_, ?_⟩
  · exact ((hf'.comp (continuous_fst.prodMk hc).continuousOn
      fun q hq => ⟨mem_univ _, hm q.1 hq.2⟩).clm_comp hf).congr fun q hq => hD q.1 q.2 hq.2
  · exact ((hfs.comp (continuous_fst.prodMk hcs').continuousOn
      fun q hq => ⟨mem_univ _, hms' q.1 hq.2⟩).clm_comp hfs').congr fun q hq => hDs q.1 q.2 hq.2
  · show H' 0 (H 0 q) = q
    rw [h0, h0']
  · show H' t (H t q) = q
    rw [hfix t q hq, hfix' t q hq]
  · show (fun q => H' 1 (H 1 q)) '' S.carrier = S''.carrier
    rw [← him', ← him, image_image]
  · intro q q'' hq e c
    have hq1 : H 1 q.1 ∈ S'.carrier := him ▸ mem_image_of_mem _ q.2
    obtain ⟨r, hr, horr⟩ := hor q ⟨H 1 q.1, hq1⟩ rfl
    obtain ⟨r', hr', horr'⟩ := hor' ⟨H 1 q.1, hq1⟩ q'' hq
    refine ⟨r' * r, mul_pos hr' hr, ?_⟩
    have horr1 : S'.orientation.toFun ⟨H 1 q.1, hq1⟩ = fun a b => r * IsotopyCalculus.push
        (fderivWithin ℝ (H 1) (unitBall ×ˢ Icc (0 : ℝ) 1) q.1) (S.orientation.toFun q) a b := horr
    have horr2 : S''.orientation.toFun q'' = fun a b => r' * IsotopyCalculus.push
        (fderivWithin ℝ (H' 1) (unitBall ×ˢ Icc (0 : ℝ) 1) (H 1 q.1))
        (S'.orientation.toFun ⟨H 1 q.1, hq1⟩) a b := horr'
    show S''.orientation.toFun q'' = fun a b => r' * r * IsotopyCalculus.push
      (fderivWithin ℝ ((H 1).trans (H' 1)) (unitBall ×ˢ Icc (0 : ℝ) 1) q.1)
      (S.orientation.toFun q) a b
    rw [hD 1 q.1 (S.subset q.2), IsotopyCalculus.push_comp, horr2, horr1,
      IsotopyCalculus.push_smul]
    funext a b
    rw [mul_assoc]

/-- Property. Isotopy is an equivalence relation on the tangle cobordisms from `L₀` to `L₁`, so
that they fall into classes under isotopy. -/
theorem equivalence_isIsotopic :
    Equivalence (TangleCobordism.IsIsotopic (L₀ := L₀) (L₁ := L₁)) :=
  ⟨TangleCobordism.isIsotopic_refl, TangleCobordism.IsIsotopic.symm,
    TangleCobordism.IsIsotopic.trans⟩

/-- The tangle cobordisms from `L₀` to `L₁` under isotopy. -/
def isotopySetoid (L₀ L₁ : BallTangle p s hs) : Setoid (TangleCobordism L₀ L₁) :=
  ⟨TangleCobordism.IsIsotopic, equivalence_isIsotopic⟩

/-- Example. There are isotopic tangle cobordisms from the diameter to itself: the flat strip
over the diameter is isotopic to itself. -/
theorem exists_isIsotopic_axisTangle :
    ∃ S S' : TangleCobordism axisTangle axisTangle, S.IsIsotopic S' :=
  ⟨axisStrip, axisStrip, TangleCobordism.isIsotopic_refl axisStrip⟩

/-- Property. Isotopic tangle cobordisms have homeomorphic surfaces. -/
theorem TangleCobordism.IsIsotopic.nonempty_homeomorph {S S' : TangleCobordism L₀ L₁}
    (h : S.IsIsotopic S') : Nonempty (S.carrier ≃ₜ S'.carrier) := by
  obtain ⟨H, -, -, -, -, -, hH, -⟩ := h
  exact ⟨((H 1).image S.carrier).trans (Homeomorph.setCongr hH)⟩

/-- Property. An isotopy between tangle cobordisms moves no point of the boundary of the solid
cylinder: its end carries the points of the first surface on the boundary to themselves. -/
theorem TangleCobordism.IsIsotopic.exists_forall_eq {S S' : TangleCobordism L₀ L₁}
    (h : S.IsIsotopic S') : ∃ f : ((ℝ × ℝ) × ℝ) × ℝ ≃ₜ ((ℝ × ℝ) × ℝ) × ℝ,
      f '' S.carrier = S'.carrier ∧ ∀ q, q.2 = 0 ∨ q.2 = 1 ∨ q.1 ∉ interior unitBall → f q = q := by
  obtain ⟨H, -, -, -, -, hfix, hH, -⟩ := h
  refine ⟨H 1, hH, fun q hq => hfix 1 q fun hq' => ?_⟩
  rcases hq with hq | hq | hq
  · exact absurd hq (ne_of_gt hq'.2.1)
  · exact absurd hq (ne_of_lt hq'.2.2)
  · exact hq hq'.1

/-- Non-example. Tangle cobordisms between the same tangles need not be isotopic: the empty
surface is not isotopic to the torus. -/
theorem not_isIsotopic_emptySurface_torusSurface : ¬ emptySurface.IsIsotopic torusSurface := by
  intro h
  obtain ⟨e⟩ := TangleCobordism.IsIsotopic.nonempty_homeomorph h
  exact (e.symm ⟨(((1 / 2, 0), 1 / 4), 1 / 2), by norm_num, by norm_num⟩).2.elim

/-- The torus turned by a quarter in the plane of the first and the third coordinate, a closed
surface in the interior of the solid cylinder, as a tangle cobordism from the empty tangle to
itself. -/
noncomputable def rotTorusSurface : TangleCobordism emptyTangle emptyTangle where
  carrier := TorusTwist.rotTorus
  isCompact := TorusTwist.isCompact_rotTorus
  subset q hq := by
    obtain ⟨h1, h2, h3, h4⟩ := TorusTwist.abs_le_of_mem_rotTorus hq
    rw [abs_le] at h4
    refine ⟨?_, by linarith [h4.1], by linarith [h4.2]⟩
    show q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + q.1.2 ^ 2 ≤ 1
    nlinarith [hq.1, hq.2, sq_nonneg (q.2 - 1 / 2)]
  collar := by
    refine ⟨1 / 8, by norm_num, fun q => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    · refine ⟨fun hq => ?_, fun hq => isEmptyElim (α := emptyObj.space) hq.choose⟩
      have h4 := (TorusTwist.abs_le_of_mem_rotTorus hq).2.2.2
      rw [abs_le] at h4
      linarith [h.1, h.2, h4.1, h4.2]
  side q hq := by
    have hi : q.1 ∈ interior unitBall := by
      have h : interior unitBall = {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} :=
        interior_ball
      rw [h]
      show q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + q.1.2 ^ 2 < 1
      nlinarith [hq.1, hq.2, sq_nonneg (q.2 - 1 / 2)]
    exact ⟨fun h => absurd hi h, fun h => h.choose.elim⟩
  locallyEuclidean q hq _ _ := TorusTwist.exists_chart_rotTorus hq
  sideChart q hq hi _ := by
    refine absurd ?_ hi
    have h : interior unitBall = {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} :=
      interior_ball
    rw [h]
    show q.1.1.1 ^ 2 + q.1.1.2 ^ 2 + q.1.2 ^ 2 < 1
    nlinarith [hq.1, hq.2, sq_nonneg (q.2 - 1 / 2)]
  orientation := TorusTwist.rotOrientation
  orientation_boundary q L x hL := by
    have h4 := (TorusTwist.abs_le_of_mem_rotTorus q.2).2.2.2
    rw [abs_le] at h4
    rcases hL with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith [h4.1, h4.2]

/-- The torus and the torus turned by a quarter are different surfaces: the point
`(1 / 2, 0, 1 / 4, 1 / 2)` lies on the first and not on the second. -/
theorem torusSurface_carrier_ne : torusSurface.carrier ≠ rotTorusSurface.carrier := by
  intro h
  have h1 : ((((1 / 2, 0), 1 / 4), 1 / 2) : ((ℝ × ℝ) × ℝ) × ℝ) ∈ torusSurface.carrier :=
    ⟨by norm_num, by norm_num⟩
  rw [h] at h1
  have h2 : (1 / 4 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 / 4 := h1.1
  norm_num at h2

/-- A point outside the open solid cylinder satisfies the condition under which the twist does
not move it. -/
theorem cutoff_eq_zero_of_notMem {q : ((ℝ × ℝ) × ℝ) × ℝ}
    (hq : q ∉ interior unitBall ×ˢ Ioo (0 : ℝ) 1) : TorusTwist.cutoff q = 0 := by
  have h : interior unitBall = {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} :=
    interior_ball
  rw [h] at hq
  refine TorusTwist.cutoff_eq_zero ?_
  by_contra hc
  rw [not_or, not_or, not_le, not_le, not_le] at hc
  exact hq ⟨hc.1, hc.2.1, hc.2.2⟩

/-- Example. The torus is isotopic to the torus turned by a quarter, by the twists of parameter
`t`: they turn the plane of the first and the third coordinate by an angle that grows from `0`
to a quarter turn near the tori and vanishes near the boundary of the solid cylinder. -/
theorem isIsotopic_torusSurface_rotTorusSurface : torusSurface.IsIsotopic rotTorusSurface := by
  have hdiff : ∀ (s : ℝ) (q : ((ℝ × ℝ) × ℝ) × ℝ), q ∈ unitBall ×ˢ Icc (0 : ℝ) 1 →
      fderivWithin ℝ (TorusTwist.twist s) (unitBall ×ˢ Icc (0 : ℝ) 1) q =
        fderiv ℝ (TorusTwist.twist s) q := fun s q hq =>
    (((TorusTwist.contDiff_twist_left s).differentiable one_ne_zero) q).fderivWithin
      (uniqueDiffOn_cylinder q hq)
  refine ⟨fun t => TorusTwist.twistHomeo (t : ℝ), ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact TorusTwist.continuous_twist.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · exact fun t => ⟨(TorusTwist.contDiff_twist_left _).contDiffOn,
      (TorusTwist.contDiff_twist_left _).contDiffOn⟩
  · exact (TorusTwist.continuous_fderiv_twist.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).continuousOn.congr
        fun q hq => hdiff _ _ hq.2
  · exact (TorusTwist.continuous_fderiv_twist.comp
      ((continuous_subtype_val.comp continuous_fst).neg.prodMk continuous_snd)).continuousOn.congr
        fun q hq => hdiff _ _ hq.2
  · exact fun q => TorusTwist.twist_zero q
  · exact fun t q hq => TorusTwist.twist_of_cutoff_eq_zero (cutoff_eq_zero_of_notMem hq) _
  · show TorusTwist.twist 1 '' CliffordTorus.torus = TorusTwist.rotTorus
    rw [← TorusTwist.quarter_image_torus]
    exact image_congr fun q hq => TorusTwist.twist_one_of_cutoff_eq_one
      (TorusTwist.cutoff_eq_one (TorusTwist.torus_subset_nearTori hq))
  · intro q q' hqq' e c
    refine ⟨1, one_pos, ?_⟩
    have hD : fderivWithin ℝ (TorusTwist.twist 1) (unitBall ×ˢ Icc (0 : ℝ) 1) q.1 =
        (TorusTwist.quarter : ((ℝ × ℝ) × ℝ) × ℝ →L[ℝ] ((ℝ × ℝ) × ℝ) × ℝ) := by
      rw [hdiff 1 q.1 (torusSurface.subset q.2)]
      exact TorusTwist.fderiv_twist_one (TorusTwist.torus_subset_nearTori q.2)
    have hb : TorusTwist.back q' = q := by
      refine Subtype.ext ?_
      show TorusTwist.quarter.symm q'.1 = q.1
      have h1 : q'.1 = TorusTwist.twist 1 q.1 := hqq'
      rw [h1, TorusTwist.twist_one_of_cutoff_eq_one
        (TorusTwist.cutoff_eq_one (TorusTwist.torus_subset_nearTori q.2)),
        ContinuousLinearEquiv.symm_apply_apply]
    funext a b
    show TorusTwist.sgn a * TorusTwist.sgn b *
        CliffordTorus.orientation.toFun (TorusTwist.back q') (TorusTwist.perm a)
          (TorusTwist.perm b) = 1 * ∑ i, ∑ j,
      c (fderivWithin ℝ (TorusTwist.twist 1) (unitBall ×ˢ Icc (0 : ℝ) 1) q.1 (e i)) a *
        CliffordTorus.orientation.toFun q i j *
        c (fderivWithin ℝ (TorusTwist.twist 1) (unitBall ×ˢ Icc (0 : ℝ) 1) q.1 (e j)) b
    rw [hD, hb]
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_four, e, c, TorusTwist.sgn, TorusTwist.perm, TorusTwist.quarter_apply]

/-- Example. The torus turned by a quarter is isotopic to the torus, by the twists of parameter
`-t`, which turn the other way. -/
theorem isIsotopic_rotTorusSurface_torusSurface : rotTorusSurface.IsIsotopic torusSurface := by
  have hdiff : ∀ (s : ℝ) (q : ((ℝ × ℝ) × ℝ) × ℝ), q ∈ unitBall ×ˢ Icc (0 : ℝ) 1 →
      fderivWithin ℝ (TorusTwist.twist s) (unitBall ×ˢ Icc (0 : ℝ) 1) q =
        fderiv ℝ (TorusTwist.twist s) q := fun s q hq =>
    (((TorusTwist.contDiff_twist_left s).differentiable one_ne_zero) q).fderivWithin
      (uniqueDiffOn_cylinder q hq)
  refine ⟨fun t => TorusTwist.twistHomeo (-(t : ℝ)), ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact TorusTwist.continuous_twist.comp
      ((continuous_subtype_val.comp continuous_fst).neg.prodMk continuous_snd)
  · exact fun t => ⟨(TorusTwist.contDiff_twist_left _).contDiffOn,
      (TorusTwist.contDiff_twist_left _).contDiffOn⟩
  · exact (TorusTwist.continuous_fderiv_twist.comp
      ((continuous_subtype_val.comp continuous_fst).neg.prodMk continuous_snd)).continuousOn.congr
        fun q hq => hdiff _ _ hq.2
  · exact (TorusTwist.continuous_fderiv_twist.comp
      ((continuous_subtype_val.comp continuous_fst).neg.neg.prodMk
        continuous_snd)).continuousOn.congr fun q hq => hdiff _ _ hq.2
  · intro q
    show TorusTwist.twist (-(0 : ℝ)) q = q
    rw [neg_zero]
    exact TorusTwist.twist_zero q
  · exact fun t q hq => TorusTwist.twist_of_cutoff_eq_zero (cutoff_eq_zero_of_notMem hq) _
  · show TorusTwist.twist (-1) '' TorusTwist.rotTorus = CliffordTorus.torus
    rw [← TorusTwist.quarter_symm_image_rotTorus]
    exact image_congr fun q hq => TorusTwist.twist_neg_one_of_cutoff_eq_one
      (TorusTwist.cutoff_eq_one (TorusTwist.rotTorus_subset_nearTori hq))
  · intro q q' hqq' e c
    refine ⟨1, one_pos, ?_⟩
    have hD : fderivWithin ℝ (TorusTwist.twist (-1)) (unitBall ×ˢ Icc (0 : ℝ) 1) q.1 =
        (TorusTwist.quarter.symm : ((ℝ × ℝ) × ℝ) × ℝ →L[ℝ] ((ℝ × ℝ) × ℝ) × ℝ) := by
      rw [hdiff (-1) q.1 (rotTorusSurface.subset q.2)]
      exact TorusTwist.fderiv_twist_neg_one (TorusTwist.rotTorus_subset_nearTori q.2)
    have hb : TorusTwist.back q = q' := by
      refine Subtype.ext ?_
      show TorusTwist.quarter.symm q.1 = q'.1
      have h1 : q'.1 = TorusTwist.twist (-1) q.1 := hqq'
      rw [h1, TorusTwist.twist_neg_one_of_cutoff_eq_one
        (TorusTwist.cutoff_eq_one (TorusTwist.rotTorus_subset_nearTori q.2))]
    funext a b
    show CliffordTorus.orientation.toFun q' a b = 1 * ∑ i, ∑ j,
      c (fderivWithin ℝ (TorusTwist.twist (-1)) (unitBall ×ˢ Icc (0 : ℝ) 1) q.1 (e i)) a *
        (TorusTwist.sgn i * TorusTwist.sgn j *
          CliffordTorus.orientation.toFun (TorusTwist.back q) (TorusTwist.perm i)
            (TorusTwist.perm j)) *
        c (fderivWithin ℝ (TorusTwist.twist (-1)) (unitBall ×ˢ Icc (0 : ℝ) 1) q.1 (e j)) b
    rw [hD, hb]
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_four, e, c, TorusTwist.sgn, TorusTwist.perm,
        TorusTwist.quarter_symm_apply]

/-- Example. Isotopy is more than equality, and here it goes both ways: the torus and the torus
turned by a quarter are different surfaces, and each is isotopic to the other. -/
theorem exists_isIsotopic_carrier_ne :
    ∃ S S' : TangleCobordism emptyTangle emptyTangle,
      S.carrier ≠ S'.carrier ∧ S.IsIsotopic S' ∧ S'.IsIsotopic S :=
  ⟨torusSurface, rotTorusSurface, torusSurface_carrier_ne,
    isIsotopic_torusSurface_rotTorusSurface, isIsotopic_rotTorusSurface_torusSurface⟩

/-- Example. Among the classes under isotopy of the tangle cobordisms from the empty tangle to
itself, the torus and the torus turned by a quarter give the same class, and the empty surface
gives another. -/
theorem quotient_isotopySetoid_emptyTangle :
    (Quotient.mk (isotopySetoid emptyTangle emptyTangle) torusSurface =
        Quotient.mk (isotopySetoid emptyTangle emptyTangle) rotTorusSurface) ∧
      Quotient.mk (isotopySetoid emptyTangle emptyTangle) emptySurface ≠
        Quotient.mk (isotopySetoid emptyTangle emptyTangle) torusSurface :=
  ⟨Quotient.sound isIsotopic_torusSurface_rotTorusSurface,
    fun h => not_isIsotopic_emptySurface_torusSurface (Quotient.exact h)⟩

end Tangle

end KhovanovRozansky.CobordismSanity
