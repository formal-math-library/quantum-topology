/-
Tests for the quantum `(g, V)` invariant of a link.
-/
import Canon.QuantumInvariant.EnhancedValue
import Canon.QuantumInvariant.Knot.Sanity
import Canon.Lemmas.QuantumInvariant.EnhancedValue
import Canon.Lemmas.Braid.ClosedBraid.SigmaUnknot

/-!
# Tests for the quantum `(g, V)` invariant of a link

The relation `QuantumInvariant.IsEnhancedValue C s wt L x` is a function of the link: a link has
exactly one value when the Cartan datum is of finite type, the weight dominant and `s` not a
root of unity, and none otherwise; equivalent links have the same value. For `sl_2` and its
module of dimension two the values of the unknot and of the two trefoils are those of the Jones
polynomial, `v + v⁻¹` and `(v + v⁻¹) (q^{±1} + q^{±3} - q^{±4})` with `v = s ^ 2`, `q = s ^ 4`;
for the trivial module the unknot has the value `1`. The values agree with those of the quantum
invariant `θ` of `QuantumInvariant.IsKnotValue`, which is defined through framed links and a
state sum.
-/

namespace QuantumInvariant

namespace IsEnhancedValue

namespace Sanity

open QuantumGroup QuantumGroup.CartanDatum

open scoped Manifold

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : ℂˣ) (wt : I → ℤ)
  {m : ℕ}

/-- The quantum `(g, V)` invariant is a function of the link, defined exactly for a semisimple
Lie algebra, a dominant highest weight and a parameter that is not a root of unity: a link has
exactly one value when the Cartan datum is of finite type, the weight is dominant and `s` is not
a root of unity, and no value otherwise. -/
theorem existsUnique_iff_isDominant (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    (∃! x : ℂ, IsEnhancedValue C s wt L x) ↔
      C.IsFiniteType ∧ ¬ IsOfFinOrder s ∧ C.IsDominant wt :=
  existsUnique_iff L

/-- A link has at most one value: the value does not depend on the module, on the reduced word
of the longest element of the Weyl group, on the enhanced Yang–Baxter operator or on the
braid. -/
theorem eq_of_isEnhancedValue {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {x y : ℂ}
    (h : IsEnhancedValue C s wt L x) (h' : IsEnhancedValue C s wt L y) : x = y :=
  h.unique h'

/-- The quantum `(g, V)` invariant is an isotopy invariant: isotopic links have the same
value. -/
theorem eq_of_isotopic {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {x y : ℂ}
    (hL : L.IsotopicB L') (h : IsEnhancedValue C s wt L x) (h' : IsEnhancedValue C s wt L' y) :
    x = y :=
  (h.of_isotopic hL).unique h'

/-- The value does not depend on the numbering of the components of the link. -/
theorem reindex_iff (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (σ : Equiv.Perm (Fin m))
    (x : ℂ) : IsEnhancedValue C s wt (L.reindex σ) x ↔ IsEnhancedValue C s wt L x :=
  ⟨fun h => h.of_equivalent ⟨σ⁻¹, by
      rw [Knot.Link.reindex_reindex]
      simpa using Knot.Link.IsotopicB.refl L⟩,
    fun h => h.of_equivalent ⟨σ, Knot.Link.IsotopicB.refl _⟩⟩

/-- A value exists only for a dominant weight, the highest weight of a module of finite
dimension. -/
theorem isDominant_of_isEnhancedValue {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {x : ℂ} (h : IsEnhancedValue C s wt L x) : C.IsDominant wt :=
  h.isDominant

/-- At a root of unity there is no value. -/
theorem not_isEnhancedValue_of_pow_eq_one (n : ℕ) (hn : n ≠ 0) (hs : s ^ n = 1)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (x : ℂ) :
    ¬ IsEnhancedValue C s wt L x := fun h =>
  h.not_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, hs⟩)

/-- Link with the quantum invariant `θ` of a knot, defined by framed links and a state sum: for
a knot `κ` that closes a braid word `u`, the values of the quantum `(g, V)` invariant of `κ` are
the values of `θ` on a knot that closes the word read backwards. -/
theorem iff_isKnotValue_reverse {κ κ' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {n : ℕ}
    (u : List (Fin (n - 1) × Bool))
    (hu : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk u)) κ)
    (hu' : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk u.reverse)) κ') (x : ℂ) :
    IsEnhancedValue C s wt κ x ↔ IsKnotValue C s wt κ' x :=
  iff_isKnotValue u hu hu'

/-- Link with the quantum invariant `θ` of a knot: on a knot that closes a braid word that reads
the same backwards, the two invariants have the same values. -/
theorem iff_isKnotValue_of_reverse_eq {κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {n : ℕ}
    (u : List (Fin (n - 1) × Bool)) (hrev : u.reverse = u)
    (hu : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk u)) κ) (x : ℂ) :
    IsEnhancedValue C s wt κ x ↔ IsKnotValue C s wt κ x :=
  iff_isKnotValue u hu (hrev.symm ▸ hu)

end General

/-- The unknot is a closure of the empty word on one strand. -/
theorem isClosure_nil_unknot :
    Braid.IsClosure (Braid.BraidGroup.mk 1 (FreeGroup.mk ([] : List (Fin (1 - 1) × Bool))))
      Knot.unknot := by
  have h : Braid.BraidGroup.mk 1 (FreeGroup.mk ([] : List (Fin (1 - 1) × Bool))) = 1 := map_one _
  rw [h]
  exact Braid.ClosedBraid.isClosure_one_unknot

/-- The left trefoil is a closure of the word `σ₀⁻¹ σ₀⁻¹ σ₀⁻¹` on two strands. -/
theorem isClosure_word_leftTrefoil :
    Braid.IsClosure (Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)])) Knot.leftTrefoil := by
  have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)] :
      FreeGroup (Fin (2 - 1))) = (FreeGroup.of 0)⁻¹ ^ 3 := rfl
  rw [h1, map_pow, map_inv, Braid.BraidGroup.mk_of]
  exact Braid.ClosedBraid.isClosure_leftTrefoil

/-- The right trefoil is a closure of the word `σ₀ σ₀ σ₀` on two strands. -/
theorem isClosure_word_rightTrefoil :
    Braid.IsClosure (Braid.BraidGroup.mk 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)])) Knot.rightTrefoil := by
  have h1 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
      FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
  rw [h1, map_pow, Braid.BraidGroup.mk_of]
  exact Braid.ClosedBraid.isClosure_rightTrefoil

/-- The example of the source for `g = sl_2` and `V = V_2`, on the unknot. The Cartan datum
`typeA 1` has the Cartan matrix `(2)`, and the unknot is the round circle; for a unit `s` that
is not a root of unity the quantum `(sl_2, V_2)` invariant of the unknot has the value
`v + v⁻¹` with `v = s ^ 2`, which is `q ^ (1 / 2) + q ^ (-1 / 2)` for `q = v ^ 2`. -/
theorem unknot_typeA_one_standard (s : ℂˣ) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) :
    (typeA 1).cartan = !![2] ∧ (∀ t, Knot.unknot 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      IsEnhancedValue (typeA 1) s (fun _ => 1) Knot.unknot
        (((s ^ (2 : ℤ) : ℂˣ) : ℂ) + ((s ^ (-2 : ℤ) : ℂˣ) : ℂ)) :=
  ⟨by decide, fun _ => rfl,
    (iff_isKnotValue_of_reverse_eq _ s _ [] rfl isClosure_nil_unknot _).2
      (IsKnotValue.Sanity.isKnotValue_unknot_typeA_one_standard s hs).2.2.2⟩

/-- The unknot has exactly one value for `sl_2` and `V_2`: a complex number is a value if and
only if it is `v + v⁻¹` with `v = s ^ 2`. -/
theorem unknot_typeA_one_standard_iff (s : ℂˣ) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) (x : ℂ) :
    IsEnhancedValue (typeA 1) s (fun _ => 1) Knot.unknot x ↔
      x = ((s ^ (2 : ℤ) : ℂˣ) : ℂ) + ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) :=
  ⟨fun h => h.unique (unknot_typeA_one_standard s hs).2.2,
    fun h => h ▸ (unknot_typeA_one_standard s hs).2.2⟩

/-- The quantum `(sl_2, V_2)` invariant of the left trefoil, the curve
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`: the value is
`(v + v⁻¹) (q + q ^ 3 - q ^ 4)` with `v = s ^ 2` and `q = s ^ 4`, the value of the unknot times
the Jones polynomial `t⁻¹ + t⁻³ - t⁻⁴` of the left trefoil at `t = q⁻¹`. -/
theorem leftTrefoil_typeA_one_standard (s : ℂˣ) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) :
    (∀ t, Knot.leftTrefoil 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
      (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)]) ∧
      IsEnhancedValue (typeA 1) s (fun _ => 1) Knot.leftTrefoil
        ((((s ^ (2 : ℤ) : ℂˣ) : ℂ) + ((s ^ (-2 : ℤ) : ℂˣ) : ℂ)) *
          ((s : ℂ) ^ 4 + ((s : ℂ) ^ 4) ^ 3 - ((s : ℂ) ^ 4) ^ 4)) :=
  ⟨fun _ => rfl,
    (iff_isKnotValue_of_reverse_eq _ s _ _ rfl isClosure_word_leftTrefoil _).2
      (IsKnotValue.Sanity.isKnotValue_leftTrefoil s hs).2⟩

/-- The quantum `(sl_2, V_2)` invariant of the right trefoil, the mirror image of the left
trefoil: the value is `(v + v⁻¹) (q⁻¹ + q⁻³ - q⁻⁴)` with `v = s ^ 2` and `q = s ^ 4`, the value
of the left trefoil with `q` replaced by `q⁻¹`. -/
theorem rightTrefoil_typeA_one_standard (s : ℂˣ) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) :
    (∀ t, Knot.rightTrefoil 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
      (2 + Real.cos (3 * t)) * Real.sin (2 * t), -Real.sin (3 * t)]) ∧
      IsEnhancedValue (typeA 1) s (fun _ => 1) Knot.rightTrefoil
        ((((s ^ (2 : ℤ) : ℂˣ) : ℂ) + ((s ^ (-2 : ℤ) : ℂˣ) : ℂ)) *
          (((s : ℂ)⁻¹) ^ 4 + (((s : ℂ)⁻¹) ^ 4) ^ 3 - (((s : ℂ)⁻¹) ^ 4) ^ 4)) :=
  ⟨fun _ => rfl,
    (iff_isKnotValue_of_reverse_eq _ s _ _ rfl isClosure_word_rightTrefoil _).2
      (IsKnotValue.Sanity.isKnotValue_rightTrefoil s hs).2⟩

/-- For the trivial module, of highest weight `0`, of a Cartan datum of finite type, the unknot
has the value `1`. -/
theorem unknot_zero {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : ℂˣ)
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) (hC : C.IsFiniteType) :
    IsEnhancedValue C s 0 Knot.unknot 1 :=
  (iff_isKnotValue_of_reverse_eq _ s _ [] rfl isClosure_nil_unknot _).2
    (IsKnotValue.Sanity.isKnotValue_unknot_zero C s hs hC.exists_isLongestWord)

/-- The example of the source for `g = sl_2` and `V = V_N`, on the unknot: for the module of
highest weight `k`, of dimension `N = k + 1`, the unknot has the value
`v ^ (-k) + v ^ (-k + 2) + ⋯ + v ^ k` with `v = s ^ 2`, the quantum integer `[N]`, which is the
value of the coloured Jones polynomial `J_N` of the unknot without normalisation. -/
theorem unknot_typeA_one_colour (s : ℂˣ) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) (k : ℕ) :
    IsEnhancedValue (typeA 1) s (fun _ => (k : ℤ)) Knot.unknot
      (∑ j ∈ Finset.range (k + 1), ((s ^ (2 * (2 * (j : ℤ) - k)) : ℂˣ) : ℂ)) :=
  (iff_isKnotValue_of_reverse_eq _ s _ [] rfl isClosure_nil_unknot _).2
    (IsKnotValue.Sanity.of_isLinkValue_of_framing_eq_zero (typeA 1) s _ Knot.unknot
      ⟨Knot.unknot.toSphere, fun _ => 0⟩ (Knot.Link.IsotopicB.refl _) rfl
      (isLinkValue_unknot_typeA_one_colour s
        (IsKnotValue.Sanity.not_isOfFinOrder_of_pow_ne_one s hs) isLongestWord_typeA_one k))

/-- The example of the source for `g = sl_2` and `V = V_2`: the quantum `(sl_2, V_2)` invariant
is a version of the Jones polynomial. On the unknot and the two trefoils its value is the value
at `t = s` of the coloured Jones function of the knot at the colour `2`: the Jones polynomial in
the variable `t ^ (-4) = q⁻¹` times `t ^ 2 + t ^ (-2)`. -/
theorem eval₂_isJonesFunction (s : ℂˣ) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1)
    (J : ℤ → LaurentPolynomial ℤ) :
    (ColoredJones.IsJonesFunction Knot.unknot.toSphere J →
      IsEnhancedValue (typeA 1) s (fun _ => 1) Knot.unknot
        (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s (J 2))) ∧
    (ColoredJones.IsJonesFunction Knot.leftTrefoil.toSphere J →
      IsEnhancedValue (typeA 1) s (fun _ => 1) Knot.leftTrefoil
        (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s (J 2))) ∧
    (ColoredJones.IsJonesFunction Knot.rightTrefoil.toSphere J →
      IsEnhancedValue (typeA 1) s (fun _ => 1) Knot.rightTrefoil
        (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s (J 2))) :=
  ⟨fun h => (iff_isKnotValue_of_reverse_eq _ s _ [] rfl isClosure_nil_unknot _).2
      ((IsKnotValue.Sanity.isKnotValue_eval₂_isJonesFunction s hs J).1 h),
    fun h => (iff_isKnotValue_of_reverse_eq _ s _ _ rfl isClosure_word_leftTrefoil _).2
      ((IsKnotValue.Sanity.isKnotValue_eval₂_isJonesFunction s hs J).2.1 h),
    fun h => (iff_isKnotValue_of_reverse_eq _ s _ _ rfl isClosure_word_rightTrefoil _).2
      ((IsKnotValue.Sanity.isKnotValue_eval₂_isJonesFunction s hs J).2.2 h)⟩

/-- A link with several components: the unlink. There is a link with two components that closes
the trivial braid on two strands, and every link that closes the trivial braid on `n` strands
has the value `(v + v⁻¹) ^ n` of the quantum `(sl_2, V_2)` invariant, the `n`-th power of the
value of the unknot. -/
theorem unlink_typeA_one_standard (s : ℂˣ) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) :
    (∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
        Braid.IsClosure (1 : Braid.BraidGroup 2) L) ∧
      ∀ {n m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
        Braid.IsClosure (1 : Braid.BraidGroup n) L →
        IsEnhancedValue (typeA 1) s (fun _ => 1) L
          ((((s ^ (2 : ℤ) : ℂˣ) : ℂ) + ((s ^ (-2 : ℤ) : ℂˣ) : ℂ)) ^ n) := by
  refine ⟨?_, fun L hL => of_isClosure_one_typeA_one s
    (IsKnotValue.Sanity.not_isOfFinOrder_of_pow_ne_one s hs) hL⟩
  obtain ⟨L, hL⟩ := Braid.ClosedBraid.exists_isClosedBraid ([] : List (Fin (2 - 1) × Bool))
  have h : Braid.ClosedBraid.numCycles
      (Braid.strandPerm ([] : List (Fin (2 - 1) × Bool))) = 2 := by decide
  revert L
  rw [h]
  exact fun L hL => ⟨L, [], L, map_one _, hL, Knot.Link.IsotopicB.refl _⟩

/-- A link with two linked components: the Hopf link. There is a link with two components that
closes the braid `σ₀²` on two strands, and every link that closes this braid has the value
`1 + q⁻¹ + q⁻² + q⁻³` of the quantum `(sl_2, V_2)` invariant, with `q = s ^ 4`. -/
theorem hopfLink_typeA_one_standard (s : ℂˣ) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) :
    (∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
        Braid.IsClosure (Braid.BraidGroup.σ 0 ^ 2 : Braid.BraidGroup 2) L) ∧
      ∀ {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
        Braid.IsClosure (Braid.BraidGroup.σ 0 ^ 2 : Braid.BraidGroup 2) L →
        IsEnhancedValue (typeA 1) s (fun _ => 1) L
          (1 + ((s ^ (-4 : ℤ) : ℂˣ) : ℂ) + ((s ^ (-8 : ℤ) : ℂˣ) : ℂ) +
            ((s ^ (-12 : ℤ) : ℂˣ) : ℂ)) := by
  have h1 : Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)]) =
      Braid.BraidGroup.σ 0 ^ 2 := by
    have h2 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)] : FreeGroup (Fin (2 - 1))) =
        FreeGroup.of 0 ^ 2 := rfl
    rw [h2, map_pow, Braid.BraidGroup.mk_of]
  refine ⟨?_, fun L hL => of_isClosure_sq_typeA_one s
    (IsKnotValue.Sanity.not_isOfFinOrder_of_pow_ne_one s hs) (h1 ▸ hL)⟩
  obtain ⟨L, hL⟩ := Braid.ClosedBraid.exists_isClosedBraid
    [((0 : Fin (2 - 1)), true), (0, true)]
  have h : Braid.ClosedBraid.numCycles
      (Braid.strandPerm [((0 : Fin (2 - 1)), true), (0, true)]) = 2 := by decide
  revert L
  rw [h]
  exact fun L hL => ⟨L, _, L, h1, hL, Knot.Link.IsotopicB.refl _⟩

/-- No positive power of the complex number `2`, as a unit, is `1`. -/
theorem two_pow_ne_one (n : ℕ) (hn : n ≠ 0) : Units.mk0 (2 : ℂ) two_ne_zero ^ n ≠ 1 := by
  intro h
  have h2 : (2 : ℂ) ^ n = 1 := by
    have := congrArg Units.val h
    simpa using this
  have h3 : (2 : ℝ) ^ n = 1 := by
    have := congrArg (fun z : ℂ => ‖z‖) h2
    simpa using this
  have := (pow_eq_one_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn).1 h3
  norm_num at this

/-- At `s = 2`, for `sl_2` and `V_2`, the only value of the unknot is `17 / 4`. The number
`34 = s ^ 3 (v + v⁻¹)`, the trace on the braid `σ₀` on two strands without the factor
`a ^ (-w(β))`, is not a value of the unknot: the invariant does not depend on the braid. -/
theorem not_isEnhancedValue_unknot_kink_value :
    ¬ IsEnhancedValue (typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero) (fun _ => 1) Knot.unknot 34 := by
  rw [unknot_typeA_one_standard_iff _ two_pow_ne_one]
  norm_num [zpow_neg]

/-- The invariant tells the left trefoil from its mirror image: at `s = 2`, for `sl_2` and
`V_2`, the value `-261052` of the left trefoil is not a value of the right trefoil. -/
theorem leftTrefoil_value_not_rightTrefoil :
    IsEnhancedValue (typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero) (fun _ => 1) Knot.leftTrefoil
        (-261052) ∧
      ¬ IsEnhancedValue (typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero) (fun _ => 1) Knot.rightTrefoil
        (-261052) := by
  constructor
  · convert (leftTrefoil_typeA_one_standard _ two_pow_ne_one).2 using 1
    norm_num [zpow_neg]
  · intro h
    have h2 := h.unique (rightTrefoil_typeA_one_standard _ two_pow_ne_one).2
    norm_num [zpow_neg] at h2

/-- The invariant tells the Hopf link from the unlink with two components: at `s = 2`, for
`sl_2` and `V_2`, the value `289 / 16 = (17 / 4) ^ 2` of the unlink is not a value of a link that
closes the braid `σ₀²`, whose value is `4369 / 4096`. -/
theorem not_isEnhancedValue_hopfLink_unlink_value {m : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : Braid.IsClosure (Braid.BraidGroup.σ 0 ^ 2 : Braid.BraidGroup 2) L) :
    IsEnhancedValue (typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero) (fun _ => 1) L (4369 / 4096) ∧
      ¬ IsEnhancedValue (typeA 1) (Units.mk0 (2 : ℂ) two_ne_zero) (fun _ => 1) L (289 / 16) := by
  have h := (hopfLink_typeA_one_standard _ two_pow_ne_one).2 L hL
  constructor
  · convert h using 1
    norm_num [zpow_neg]
  · intro h'
    have h2 := h'.unique h
    norm_num [zpow_neg] at h2

/-- For `sl_2` a negative weight has no value: `-1` is not the highest weight of a module of
finite dimension. -/
theorem not_isEnhancedValue_typeA_one_neg (s : ℂˣ) {m : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (x : ℂ) :
    ¬ IsEnhancedValue (typeA 1) s (fun _ => -1) L x := fun h => by
  have h0 := h.isDominant 0
  norm_num at h0

/-- For the affine Cartan datum `A₁⁽¹⁾`, with the Cartan matrix of rows `(2, -2)` and `(-2, 2)`,
no link has a value: the Lie algebra is not of finite dimension. -/
theorem not_isEnhancedValue_affineA1 (s : ℂˣ) (wt : Fin 2 → ℤ) {m : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (x : ℂ) :
    affineA1.cartan = !![2, -2; -2, 2] ∧ ¬ IsEnhancedValue affineA1 s wt L x :=
  ⟨rfl, fun h => ReducedWordSanity.affineA1_no_longest h.isFiniteType.exists_isLongestWord⟩

end Sanity

end IsEnhancedValue

end QuantumInvariant
