/-
Tests for the quantum invariant of a coloured link.
-/
import Canon.QuantumInvariant.ColouredLink
import Canon.QuantumInvariant.Knot.Sanity
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.LinkValueExists

/-!
# Tests for `Canon.QuantumInvariant.ColouredLink`

The invariant `⟨L⟩` of `QuantumInvariant.IsColouredLinkValue` is the invariant of framed links
with the framing divided out, and the tests say so in both directions: a value `y` of the
invariant of framed links on a framing of `L` with the framing numbers `f` gives the value
`(∏ θ_c ^ (-f c)) y`, and a value `x` of `⟨L⟩` gives, for every framing `f` of `L`, the value
`(∏ θ_c ^ (f c)) x` of the invariant of framed links, where `θ_c` is the twist scalar of the
colour of the component `c`. In particular the values are those of the framing `0`.

The invariant is well defined and an invariant: a coloured link has at most one value, isotopic
links have the same values, and there is a value, then exactly one, if and only if the Cartan
datum is simple, `s` is not a root of unity and every colour is dominant. For a knot and a
simple Cartan datum it is the invariant `QuantumInvariant.IsKnotValue`.

The Lie algebra is simple. For the Cartan datum of `sl₂ × sl₂`, which is semisimple, and for the
datum of `sl₂` whose root has the square length `4`, the invariant of framed links has values,
and no coloured link has a value.

Values, for `sl₂`, with `v = s ^ 2` and `q = s ^ 4`:

* the empty link has the value `1`;
* the unknot coloured by the module of dimension `2` has the value `v + v⁻¹`, and coloured by
  the module of dimension `k + 1` the quantum integer `v ^ (-k) + v ^ (-k + 2) + ⋯ + v ^ k`;
* the left trefoil has `(v + v⁻¹) (q + q ^ 3 - q ^ 4)` and the right trefoil the same with `q⁻¹`
  for `q`, both computed from diagrams of writhe `∓3`;
* the positive Hopf link, both components coloured by the module of dimension `2`, has
  `v³ + v + v⁻¹ + v⁻³`, and `v + v⁻¹` when one component carries the trivial module;
* two unlinked unknots, presented with the framings `1` and `0`, one coloured by the module of
  dimension `2` and the other by the trivial module, have `v + v⁻¹`, whichever of the two
  carries the module of dimension `2`: the twist of each colour is taken to the power of the
  framing number of its own component.

Over `ℚ` at `s = 2` the unknot has the value `17 / 4` only: neither `34`, the value of the
invariant of framed links on the unknot with the framing `1`, nor `-261052`, the value of the
left trefoil, is a value of the unknot.
-/

namespace QuantumInvariant

namespace IsColouredLinkValue

namespace Sanity

open QuantumGroup QuantumGroup.CartanDatum

open scoped Manifold

/-- The formula of the source, for a simple Cartan datum. If `L'` is a framing of the link `L`,
with the framing numbers `f c`, and `y` is a value of the invariant of framed links on `L'` with
the colours `wt`, then `(∏ c, θ_c ^ (-f c)) y` is a value of the invariant of the coloured link
`L`; here `θ_c = s ^ (D (λ, λ + 2ρ))`, for `λ = wt c`, is the twist scalar of the colour of the
component `c`. -/
theorem isColouredLinkValue_of_isLinkValue {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (C : CartanDatum I) (hC : C.IsSimple) (s : Kˣ) {m : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (hL : L'.toLink.IsotopicB L.toSphere) (wt : Fin m → I → ℤ) (y : K)
    (hy : IsLinkValue C s L' wt y) :
    IsColouredLinkValue C s L wt
      (((∏ c, (s ^ IsKnotValue.scaledCasimir C (wt c)) ^ (-(L'.framing c)) : Kˣ) : K) * y) := by
  refine ⟨hC, L', y, hL, hy, ?_⟩
  congr 2
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← zpow_mul]
  congr 1
  ring

/-- The invariant of framed links is recovered from the invariant of coloured links, for every
framing: `x` is a value of the coloured link `L` if and only if the Cartan datum is simple and,
for the framing of `L` with the framing numbers `fr c`, the invariant of framed links has the
value `(∏ c, θ_c ^ (fr c)) x`, where `θ_c` is the twist scalar of the colour of the component
`c`. So one more full twist on the component `c` multiplies the invariant of framed links by
`θ_c`, and the invariant of the coloured link does not depend on the framing. -/
theorem isColouredLinkValue_iff_isLinkValue_framing {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] (C : CartanDatum I) (s : Kˣ) {m : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (wt : Fin m → I → ℤ) (fr : Fin m → ℤ)
    (x : K) :
    IsColouredLinkValue C s L wt x ↔
      C.IsSimple ∧ IsLinkValue C s
        (⟨L.toSphere, fr⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) wt
        (((∏ c, (s ^ IsKnotValue.scaledCasimir C (wt c)) ^ fr c : Kˣ) : K) * x) := by
  constructor
  · rintro ⟨hC, L', y, hL, hy, rfl⟩
    refine ⟨hC, ?_⟩
    have h1 : IsLinkValue C s
        (⟨L.toSphere, L'.framing⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) wt y :=
      IsLinkValue.Sanity.isLinkValue_of_isotopic C s L' ⟨L.toSphere, L'.framing⟩ hL.symm rfl wt
        y hy
    have h2 := h1.of_framing fr
    convert h2 using 1
    rw [← mul_assoc, ← Units.val_mul, ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1
    ring
  · rintro ⟨hC, h⟩
    have h1 := isColouredLinkValue_of_isLinkValue C hC s L ⟨L.toSphere, fr⟩
      (Knot.Link.IsotopicB.refl _) wt _ h
    convert h1 using 1
    rw [← mul_assoc, ← Units.val_mul, ← Finset.prod_mul_distrib]
    have h2 : ∏ c, (s ^ IsKnotValue.scaledCasimir C (wt c)) ^ (-fr c) *
        (s ^ IsKnotValue.scaledCasimir C (wt c)) ^ fr c = 1 :=
      Finset.prod_eq_one fun c _ => by rw [← zpow_add, neg_add_cancel, zpow_zero]
    rw [h2, Units.val_one, one_mul]

/-- For a simple Cartan datum the values of the invariant of a coloured link are the values of
the invariant of framed links on the link with the framing `0` on every component: for the
framing `0` nothing is divided out. -/
theorem isColouredLinkValue_iff_isLinkValue_zero {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] (C : CartanDatum I) (s : Kˣ) {m : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (wt : Fin m → I → ℤ) (x : K) :
    IsColouredLinkValue C s L wt x ↔
      C.IsSimple ∧ IsLinkValue C s
        (⟨L.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) wt x := by
  rw [isColouredLinkValue_iff_isLinkValue_framing C s L wt (fun _ => 0) x]
  simp

/-- The invariant of a coloured link is well defined: a coloured link has at most one value,
whatever the framing, the closed braid, the modules and the reduced word of the longest element
of the Weyl group it is computed from. -/
theorem eq_of_isColouredLinkValue {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (wt : Fin m → I → ℤ) (x x' : K) (hx : IsColouredLinkValue C s L wt x)
    (hx' : IsColouredLinkValue C s L wt x') : x = x' :=
  ((isColouredLinkValue_iff_isLinkValue_zero C s L wt x).1 hx).2.unique
    ((isColouredLinkValue_iff_isLinkValue_zero C s L wt x').1 hx').2

/-- The invariant is an invariant of oriented links with numbered components: isotopic links,
with the same colours, have the same values. -/
theorem isColouredLinkValue_of_isotopicB {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (C : CartanDatum I) (s : Kˣ) {m : ℕ}
    (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (h : L.IsotopicB L')
    (wt : Fin m → I → ℤ) (x : K) (hx : IsColouredLinkValue C s L wt x) :
    IsColouredLinkValue C s L' wt x := by
  obtain ⟨hC, L₁, y, hL, hy, rfl⟩ := hx
  exact ⟨hC, L₁, y, hL.trans (Knot.Link.IsotopicB.toSphere h), hy, rfl⟩

/-- A coloured link has a value of the invariant if and only if the Cartan datum is simple, the
Cartan datum of a simple Lie algebra, the unit `s` is not a root of unity, and every colour is a
dominant weight, the highest weight of an irreducible representation of finite dimension. -/
theorem exists_isColouredLinkValue_iff {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (C : CartanDatum I) (s : Kˣ) {m : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (wt : Fin m → I → ℤ) :
    (∃ x : K, IsColouredLinkValue C s L wt x) ↔
      C.IsSimple ∧ ¬ IsOfFinOrder s ∧ ∀ c, C.IsDominant (wt c) := by
  constructor
  · rintro ⟨x, hC, L', y, -, hy, -⟩
    exact ⟨hC, hy.1, IsLinkValue.Sanity.isDominant_of_isLinkValue C s L' wt y hy⟩
  · rintro ⟨hC, hs, hwt⟩
    obtain ⟨x, hx⟩ := exists_isLinkValue C s hC.1 hs
      (⟨L.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) wt hwt
    exact ⟨x, (isColouredLinkValue_iff_isLinkValue_zero C s L wt x).2 ⟨hC, hx⟩⟩

/-- For a simple Cartan datum, a unit `s` that is not a root of unity and dominant colours,
every link of `ℝ³` has exactly one value: the invariant is a function of coloured links. -/
theorem existsUnique_isColouredLinkValue {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (C : CartanDatum I) (hC : C.IsSimple) (s : Kˣ) (hs : ¬ IsOfFinOrder s) {m : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (wt : Fin m → I → ℤ)
    (hwt : ∀ c, C.IsDominant (wt c)) : ∃! x : K, IsColouredLinkValue C s L wt x := by
  obtain ⟨x, hx⟩ := (exists_isColouredLinkValue_iff C s L wt).2 ⟨hC, hs, hwt⟩
  exact ⟨x, hx, fun y hy => eq_of_isColouredLinkValue C s L wt y x hy hx⟩

/-- For a knot and a simple Cartan datum the invariant is the quantum invariant of knots
`QuantumInvariant.IsKnotValue`: the product over the one component is the deframing factor
`q ^ (-c w / 2)` of a knot. -/
theorem isColouredLinkValue_knot_iff {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (C : CartanDatum I) (s : Kˣ) (wt : I → ℤ)
    (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x : K) :
    IsColouredLinkValue C s κ (fun _ => wt) x ↔ C.IsSimple ∧ IsKnotValue C s wt κ x := by
  unfold IsColouredLinkValue IsKnotValue IsKnotValue.deframe
  simp only [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero]

/-- The empty link has the value `1`, and no other value, for every simple Cartan datum and
every unit `s` that is not a root of unity: the number of components may be zero. -/
theorem isColouredLinkValue_empty_iff {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (C : CartanDatum I) (hC : C.IsSimple) (s : Kˣ) (hs : ¬ IsOfFinOrder s)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (wt : Fin 0 → I → ℤ) (x : K) :
    IsColouredLinkValue C s L wt x ↔ x = 1 := by
  rw [isColouredLinkValue_iff_isLinkValue_zero, and_iff_right hC,
    IsLinkValue.Sanity.isLinkValue_empty_iff C hC.1 s hs]

/-- A unit that is not a root of unity has no positive power equal to `1`. -/
theorem pow_ne_one_of_not_isOfFinOrder {K : Type*} [Field K] (s : Kˣ) (hs : ¬ IsOfFinOrder s)
    (n : ℕ) (hn : n ≠ 0) : s ^ n ≠ 1 := fun h =>
  hs (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)

/-- The unknot for `sl₂` and its standard representation. The Cartan datum `typeA 1` has the
Cartan matrix `(2)`, the unknot is the round circle, and for a unit `s` that is not a root of
unity the unknot coloured by the module of highest weight `1`, of dimension `2`, has the value
`v + v⁻¹` with `v = s ^ 2`, the quantum dimension of the module, and no other value. -/
theorem isColouredLinkValue_unknot_typeA_one_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (x : K) :
    (typeA 1).cartan = !![2] ∧ (∀ t, Knot.unknot 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      (IsColouredLinkValue (typeA 1) s Knot.unknot (fun _ _ => 1) x ↔
        x = ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  refine ⟨by decide, fun t => rfl, ?_⟩
  rw [isColouredLinkValue_knot_iff, and_iff_right WeightFormSanity.isSimple_typeA1]
  exact IsKnotValue.Sanity.isKnotValue_unknot_typeA_one_standard_iff s
    (pow_ne_one_of_not_isOfFinOrder s hs) x

/-- Every colour of `sl₂`: the unknot coloured by the module `V_k`, of dimension `k + 1`, has
the quantum integer `[k + 1] = v ^ (-k) + v ^ (-k + 2) + ⋯ + v ^ k`, with `v = s ^ 2`, as its
only value, for a unit `s` that is not a root of unity. -/
theorem isColouredLinkValue_unknot_typeA_one_colour_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (k : ℕ) (x : K) :
    IsColouredLinkValue (typeA 1) s Knot.unknot (fun _ _ => (k : ℤ)) x ↔
      x = ∑ j ∈ Finset.range (k + 1), ((s ^ (2 * (2 * (j : ℤ) - k)) : Kˣ) : K) := by
  rw [isColouredLinkValue_iff_isLinkValue_zero, and_iff_right WeightFormSanity.isSimple_typeA1]
  exact IsLinkValue.Sanity.isLinkValue_unknot_typeA_one_colour_iff s hs k x

/-- Rank two: the unknot coloured by the vector representation of `sl₃`, of highest weight the
first fundamental weight, has the value `v² + 1 + v⁻²` with `v = s ^ 3`, and no other value,
for a unit `s` that is not a root of unity. -/
theorem isColouredLinkValue_unknot_typeA_two_vector_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (x : K) :
    IsColouredLinkValue (typeA 2) s Knot.unknot (fun _ => ![1, 0]) x ↔
      x = ((s ^ (6 : ℤ) : Kˣ) : K) + 1 + ((s ^ (-6 : ℤ) : Kˣ) : K) := by
  rw [isColouredLinkValue_iff_isLinkValue_zero, and_iff_right WeightFormSanity.isSimple_typeA2]
  exact IsLinkValue.Sanity.isLinkValue_unknot_typeA_two_vector_iff s hs x

/-- The left trefoil for `sl₂` and its standard representation: the only value is
`(v + v⁻¹) (q + q ^ 3 - q ^ 4)` with `v = s ^ 2` and `q = s ^ 4`, the value of the unknot times
the Jones polynomial `t⁻¹ + t⁻³ - t⁻⁴` of the left trefoil at `t = q⁻¹`. It comes from a diagram
of writhe `-3`, on which the invariant of framed links is divided by `θ ^ (-3)`. -/
theorem isColouredLinkValue_leftTrefoil_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (x : K) :
    IsColouredLinkValue (typeA 1) s Knot.leftTrefoil (fun _ _ => 1) x ↔
      x = (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) *
        ((s : K) ^ 4 + ((s : K) ^ 4) ^ 3 - ((s : K) ^ 4) ^ 4) := by
  rw [isColouredLinkValue_knot_iff, and_iff_right WeightFormSanity.isSimple_typeA1]
  exact IsKnotValue.Sanity.isKnotValue_leftTrefoil_iff s (pow_ne_one_of_not_isOfFinOrder s hs) x

/-- The right trefoil, the mirror image of the left trefoil: the only value is the value of the
left trefoil with `q⁻¹` for `q`. -/
theorem isColouredLinkValue_rightTrefoil_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (x : K) :
    IsColouredLinkValue (typeA 1) s Knot.rightTrefoil (fun _ _ => 1) x ↔
      x = (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) *
        (((s : K)⁻¹) ^ 4 + (((s : K)⁻¹) ^ 4) ^ 3 - (((s : K)⁻¹) ^ 4) ^ 4) := by
  rw [isColouredLinkValue_knot_iff, and_iff_right WeightFormSanity.isSimple_typeA1]
  exact IsKnotValue.Sanity.isKnotValue_rightTrefoil_iff s (pow_ne_one_of_not_isOfFinOrder s hs) x

/-- Two components. The positive Hopf link, the closed braid of the word `σ₀ σ₀` on two
strands, with both components coloured by the module of dimension `2` of `sl₂`, has the value
`s⁶ + s² + s⁻² + s⁻⁶ = v³ + v + v⁻¹ + v⁻³`, with `v = s ^ 2`, and no other value, for a unit `s`
that is not a root of unity: it is not the product `(v + v⁻¹)²` of the values of the
components. -/
theorem isColouredLinkValue_hopf_typeA_one_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (x : K) :
    ∃ hf : ∀ k : Fin 2, ∃! c : Fin 2,
        (Braid.strandPerm ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))).SameCycle
          ((id : Fin 2 → Fin 2) c) k,
      (IsColouredLinkValue (typeA 1) s
          (Braid.ClosedBraid.closedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) id
            hf) (fun _ _ => 1) x ↔
        x = ((s ^ (6 : ℤ) : Kˣ) : K) + ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) +
          ((s ^ (-6 : ℤ) : Kˣ) : K)) := by
  obtain ⟨hf, h⟩ := IsLinkValue.Sanity.isLinkValue_hopf_typeA_one_iff s hs x
  exact ⟨hf, by
    rw [isColouredLinkValue_iff_isLinkValue_zero, and_iff_right WeightFormSanity.isSimple_typeA1]
    exact h⟩

/-- Two colours. The positive Hopf link with the first component coloured by the module of
dimension `2` of `sl₂` and the second by the trivial module has the value `v + v⁻¹`, with
`v = s ^ 2`, the value of the first component alone, and no other value, for a unit `s` that is
not a root of unity. -/
theorem isColouredLinkValue_hopf_typeA_one_two_colours_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (x : K) :
    ∃ hf : ∀ k : Fin 2, ∃! c : Fin 2,
        (Braid.strandPerm ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))).SameCycle
          ((id : Fin 2 → Fin 2) c) k,
      (IsColouredLinkValue (typeA 1) s
          (Braid.ClosedBraid.closedBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) id
            hf) ![fun _ => 1, fun _ => 0] x ↔
        x = ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  obtain ⟨hf, h⟩ := IsLinkValue.Sanity.isLinkValue_hopf_typeA_one_two_colours_iff s hs x
  exact ⟨hf, by
    rw [isColouredLinkValue_iff_isLinkValue_zero, and_iff_right WeightFormSanity.isSimple_typeA1]
    exact h⟩

/-- Each twist goes with the framing of its own component. Two unlinked unknots, the closed
braid of the word `σ₀` on three strands: the first component, through the slots `0` and `1`,
has the framing number `1` in this diagram and the second, through the slot `2`, the framing
number `0`. For a unit `s` that is not a root of unity and `v = s ^ 2`: with the module of
dimension `2` of `sl₂` on the first component and the trivial module on the second, the only
value is `v + v⁻¹`, the invariant `s³ (v + v⁻¹)` of the framed diagram divided by the twist
scalar `s³` of the module; with the colours exchanged the only value is again `v + v⁻¹`, where
nothing is divided out. -/
theorem isColouredLinkValue_kink_typeA_one_two_colours_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) (x : K) :
    ∃ hf : ∀ k : Fin 3, ∃! c : Fin 2,
        (Braid.strandPerm ([(0, true)] : List (Fin (3 - 1) × Bool))).SameCycle
          ((![0, 2] : Fin 2 → Fin 3) c) k,
      (IsColouredLinkValue (typeA 1) s
          (Braid.ClosedBraid.closedBraid ([(0, true)] : List (Fin (3 - 1) × Bool)) ![0, 2] hf)
          ![fun _ => 1, fun _ => 0] x ↔
        x = ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) ∧
      (IsColouredLinkValue (typeA 1) s
          (Braid.ClosedBraid.closedBraid ([(0, true)] : List (Fin (3 - 1) × Bool)) ![0, 2] hf)
          ![fun _ => 0, fun _ => 1] x ↔
        x = ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  have h3 : IsKnotValue.scaledCasimir (typeA 1) (fun _ => 1) = 3 :=
    IsKnotValue.Sanity.scaledCasimir_typeA_one_standard
  have h0 : IsKnotValue.scaledCasimir (typeA 1) (fun _ => 0) = 0 :=
    IsKnotValue.Sanity.scaledCasimir_zero (typeA 1)
  have e : ((s ^ (5 : ℤ) : Kˣ) : K) + (s : K) =
      ((s ^ (3 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
    rw [mul_add, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    norm_num
  obtain ⟨hf, h1, -⟩ := IsLinkValue.Sanity.isLinkValue_kink_typeA_one_two_colours_iff s hs
    (((s ^ (3 : ℤ) : Kˣ) : K) * x)
  obtain ⟨_, -, h2⟩ := IsLinkValue.Sanity.isLinkValue_kink_typeA_one_two_colours_iff s hs x
  refine ⟨hf, ?_, ?_⟩
  · rw [isColouredLinkValue_iff_isLinkValue_framing _ _ _ _ ![1, 0],
      and_iff_right WeightFormSanity.isSimple_typeA1]
    have hp : ∏ c : Fin 2, (s ^ IsKnotValue.scaledCasimir (typeA 1)
        ((![fun _ => 1, fun _ => 0] : Fin 2 → Fin 1 → ℤ) c)) ^ (![1, 0] : Fin 2 → ℤ) c =
        s ^ (3 : ℤ) := by
      simp [Fin.prod_univ_two, h3, h0]
    rw [hp, h1, e]
    exact ⟨fun h => mul_left_cancel₀ (Units.ne_zero _) h, fun h => by rw [h]⟩
  · rw [isColouredLinkValue_iff_isLinkValue_framing _ _ _ _ ![1, 0],
      and_iff_right WeightFormSanity.isSimple_typeA1]
    have hp : ∏ c : Fin 2, (s ^ IsKnotValue.scaledCasimir (typeA 1)
        ((![fun _ => 0, fun _ => 1] : Fin 2 → Fin 1 → ℤ) c)) ^ (![1, 0] : Fin 2 → ℤ) c = 1 := by
      simp [Fin.prod_univ_two, h3, h0]
    rw [hp, Units.val_one, one_mul]
    exact h2

/-- The trivial colour: for a simple Cartan datum and a unit `s` that is not a root of unity,
the unknot coloured by the trivial representation, of highest weight `0`, has the value `1`,
the quantum dimension of the trivial module, and no other value. -/
theorem isColouredLinkValue_unknot_zero_iff {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (C : CartanDatum I) (hC : C.IsSimple) (s : Kˣ) (hs : ¬ IsOfFinOrder s)
    (x : K) : IsColouredLinkValue C s Knot.unknot (fun _ => 0) x ↔ x = 1 := by
  rw [isColouredLinkValue_iff_isLinkValue_zero, and_iff_right hC]
  exact ⟨fun h => h.unique (IsLinkValue.Sanity.isLinkValue_unknot_zero C hC.1 s hs),
    fun h => h ▸ IsLinkValue.Sanity.isLinkValue_unknot_zero C hC.1 s hs⟩

/-- Over `ℚ` at `s = 2`, for `sl₂` and its standard representation, the only value of the
unknot is `17 / 4`. The number `34 = s³ (v + v⁻¹)`, the value of the invariant of framed links
on the unknot with the framing `1`, is not a value of the unknot: the framing is divided out. -/
theorem not_isColouredLinkValue_unknot_kink_value :
    IsLinkValue (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero)
        (⟨Knot.unknot.toSphere, fun _ => 1⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => 1) 34 ∧
      IsColouredLinkValue (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero) Knot.unknot (fun _ _ => 1)
        (17 / 4) ∧
      ¬ IsColouredLinkValue (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero) Knot.unknot (fun _ _ => 1)
        34 := by
  have hs : ¬ IsOfFinOrder (Units.mk0 (2 : ℚ) two_ne_zero) := fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact IsKnotValue.Sanity.two_pow_ne_one n hn.ne' h1
  refine ⟨?_, ?_, ?_⟩
  · have h := ((isColouredLinkValue_iff_isLinkValue_framing (typeA 1)
      (Units.mk0 (2 : ℚ) two_ne_zero) Knot.unknot (fun _ _ => 1) (fun _ => 1) (17 / 4)).1
      ((isColouredLinkValue_unknot_typeA_one_iff _ hs _).2.2.2 (by norm_num [zpow_neg]))).2
    convert h using 1
    simp [IsKnotValue.Sanity.scaledCasimir_typeA_one_standard]
    norm_num
  · exact (isColouredLinkValue_unknot_typeA_one_iff _ hs _).2.2.2 (by norm_num [zpow_neg])
  · rw [(isColouredLinkValue_unknot_typeA_one_iff _ hs _).2.2]
    norm_num [zpow_neg]

/-- Over `ℚ` at `s = 2`, for `sl₂` and its standard representation, the value `-261052` of the
left trefoil is not a value of the unknot: the invariant of a link is computed from the framed
links isotopic to it and from no others. -/
theorem not_isColouredLinkValue_unknot_leftTrefoil_value :
    IsColouredLinkValue (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero) Knot.leftTrefoil
        (fun _ _ => 1) (-261052) ∧
      ¬ IsColouredLinkValue (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero) Knot.unknot (fun _ _ => 1)
        (-261052) := by
  have hs : ¬ IsOfFinOrder (Units.mk0 (2 : ℚ) two_ne_zero) := fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact IsKnotValue.Sanity.two_pow_ne_one n hn.ne' h1
  constructor
  · rw [isColouredLinkValue_leftTrefoil_iff _ hs]
    norm_num [zpow_neg]
  · rw [(isColouredLinkValue_unknot_typeA_one_iff _ hs _).2.2]
    norm_num [zpow_neg]

/-- No value outside the domain of the source: for the affine Cartan datum `A₁⁽¹⁾`, with the
Cartan matrix `(2, -2; -2, 2)`, which is not the Cartan datum of a Lie algebra of finite
dimension, no coloured link has a value; and for `sl₂` the unknot coloured by the weight `-1`,
which is not dominant, has no value. -/
theorem not_isColouredLinkValue_affineA1 {K : Type*} [Field K] (s : Kˣ) {m : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (wt : Fin m → Fin 2 → ℤ) (x : K) :
    affineA1.cartan = !![2, -2; -2, 2] ∧ ¬ IsColouredLinkValue affineA1 s L wt x ∧
      ¬ IsColouredLinkValue (typeA 1) s Knot.unknot (fun _ _ => -1) x := by
  refine ⟨by decide, fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨-, L', y, -, hy, -⟩ := hx
    exact (IsLinkValue.Sanity.not_isLinkValue_affineA1 s L' wt y).2 hy
  · have h := ((exists_isColouredLinkValue_iff (typeA 1) s Knot.unknot (fun _ _ => -1)).1
      ⟨x, hx⟩).2.2 0 0
    norm_num at h

/-- Semisimple is not enough. The Cartan datum of `sl₂ × sl₂`, with the Cartan matrix
`(2, 0; 0, 2)` and the symmetrizers `1`, is of finite type, and for a unit `s` that is not a
root of unity the invariant of framed links has values for it: the unknot with the framing `0`
and the trivial colour has the value `1`. The Lie algebra is not simple, and no coloured link
has a value. -/
theorem not_isColouredLinkValue_typeA_one_prod {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) :
    ∃ C : CartanDatum (Fin 2), C.cartan = !![2, 0; 0, 2] ∧ (∀ i, C.d i = 1) ∧
      IsLinkValue C s
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ => 0) (1 : K) ∧
      ∀ {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (wt : Fin m → Fin 2 → ℤ)
        (x : K), ¬ IsColouredLinkValue C s L wt x := by
  refine ⟨ofSymm !![2, 0; 0, 2] (by decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide)
    (by decide), rfl, fun _ => rfl, ?_, fun L wt x hx => ?_⟩
  · exact IsLinkValue.Sanity.isLinkValue_unknot_zero _ (isFiniteType_of_fin_two _ (by decide)) s
      hs
  · exact WeightFormSanity.not_isSimple_of_cartan_eq_zero _ rfl hx.1

/-- The form is normalised. The Cartan datum of `sl₂` with the symmetrizer `2`, for which the
root has the square length `4` and the quantum group has the parameter `v²` in the place of
`v`, is of finite type and indecomposable, and for a unit `s` that is not a root of unity the
invariant of framed links has values for it: the unknot with the framing `0` and the trivial
colour has the value `1`. The short roots do not have the square length `2`, and no coloured
link has a value. -/
theorem not_isColouredLinkValue_of_d_eq_two {K : Type*} [Field K] (s : Kˣ)
    (hs : ¬ IsOfFinOrder s) :
    ∃ C : CartanDatum (Fin 1), C.cartan = !![2] ∧ C.d 0 = 2 ∧ C.IsIndecomposable ∧
      IsLinkValue C s
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ => 0) (1 : K) ∧
      ∀ {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (wt : Fin m → Fin 1 → ℤ)
        (x : K), ¬ IsColouredLinkValue C s L wt x := by
  refine ⟨⟨!![2], ![2], by decide, fun i j h => absurd (Subsingleton.elim i j) h, by decide,
    by decide⟩, rfl, rfl, ?_, ?_, fun L wt x hx => ?_⟩
  · decide
  · exact IsLinkValue.Sanity.isLinkValue_unknot_zero _ (isFiniteType_of_fin_one _) s hs
  · exact WeightFormSanity.not_isSimple_of_d_eq_two _ rfl hx.1

/-- At a root of unity nothing is a value: if some positive power of `s` is `1`, no coloured
link has a value. The invariant is that of the quantum group at an indeterminate. -/
theorem not_isColouredLinkValue_of_pow_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] (C : CartanDatum I) (s : Kˣ) (n : ℕ) (hn : n ≠ 0) (hs : s ^ n = 1)
    {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (wt : Fin m → I → ℤ) (x : K) :
    ¬ IsColouredLinkValue C s L wt x := fun hx =>
  ((exists_isColouredLinkValue_iff C s L wt).1 ⟨x, hx⟩).2.1
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, hs⟩)

end Sanity

end IsColouredLinkValue

end QuantumInvariant
