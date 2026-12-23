/-
Tests for the coloured Jones function of a knot for a simple Lie algebra.
-/
import Canon.QuantumInvariant.ColoredJonesFunction
import Canon.ColoredJones.KnotFunction.Sanity
import Canon.QuantumInvariant.Knot
import Canon.QuantumInvariant.LinkValue.Sanity
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.QHolonomic.SimpleLie.Endgame
import Canon.Lemmas.QuantumInvariant.ColoredJonesValues
import Canon.Lemmas.QuantumInvariant.LinkValueExists
import Canon.Lemmas.QuantumInvariant.Modules

/-!
# Tests for `QuantumInvariant.IsColoredJonesFunction`

The variable `T` stands for `q ^ (1 / (2 D))`; for `sl₂` the determinant `D` of the Cartan matrix
is `2`, so `T = q ^ (1 / 4)`, and for `sl₃` it is `3`.

* Well defined: a knot has at most one coloured Jones function for a Cartan datum, and exactly one
  when the datum is that of a simple Lie algebra; isotopic knots have the same one.
* The unknot for `sl₂`: a function is its coloured Jones function exactly when its value at the
  colour `n`, the module of dimension `n + 1`, is
  `T ^ (-2 n) + T ^ (-2 n + 4) + ⋯ + T ^ (2 n)`, the quantum integer `[n + 1]` in `q ^ (1 / 2)`.
* The left trefoil for `sl₂`, at the module of dimension two: `T² + T⁶ + T¹⁰ - T¹⁸`, which is
  `(q ^ (1 / 2) + q ^ (-1 / 2)) (q + q³ - q⁴)`, the value of the unknot times the Jones
  polynomial, and not the value `T ^ (-7) + T ^ (-3) + T - T ^ 9` of the blackboard framing of the
  closed braid.
* The trivial module: the unknot has the value `1` at the colour `0`, for every Cartan datum of a
  simple Lie algebra.
* Rank two: the unknot for `sl₃` has the value `T⁶ + 1 + T ^ (-6)` at the first fundamental
  weight, the quantum dimension `q + 1 + q⁻¹` of the vector module.
* The value at `T = 1` is the dimension of the module: for `sl₂`, every knot and every colour `n`
  it is `n + 1`.
* The coloured Jones function `ColoredJones.IsJonesFunction` of `sl₂`, whose colours are the
  dimensions: the value here at the colour `n` is its value at `n + 1`, for the unknot and every
  `n`, and for the left trefoil at the module of dimension two.
* Each value is the value of the quantum invariant `QuantumInvariant.IsKnotValue` of the knot;
  and any function that gives, in `ℚ(X)`, the values of the quantum invariant of the knot with
  the framing zero is the coloured Jones function read at `T = X`.
* Non-examples: for the datum of rank zero, for a rescaled datum of `sl₂` and for the affine
  datum `A₁⁽¹⁾` no function is a coloured Jones function; the constant function `1` is not the
  coloured Jones function of the unknot for `sl₂`; the coloured
  Jones function of the unknot for `sl₂` is not that of the left trefoil.
-/

namespace QuantumInvariant

namespace IsColoredJonesFunction

namespace Sanity

open QuantumGroup QuantumGroup.CartanDatum LaurentPolynomial

open scoped Manifold

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {J J' : (I → ℕ) → ℤ[T;T⁻¹]}

/-- A knot has at most one coloured Jones function for a Cartan datum: the quantum invariant of
a coloured framed knot has at most one value, and a Laurent polynomial is determined by its
value at `T = X`. -/
theorem eq_of_isColoredJonesFunction (h : IsColoredJonesFunction C K J)
    (h' : IsColoredJonesFunction C K J') : J = J' :=
  funext fun n => eval₂_ratFuncX_injective ((h.2 n).unique (h'.2 n))

/-- For the Cartan datum of a simple Lie algebra every knot of `ℝ³` has exactly one coloured
Jones function: the quantum invariant exists for every dominant weight, and its value is a
Laurent polynomial with integer coefficients. -/
theorem existsUnique_isColoredJonesFunction (hC : C.IsSimple)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃! J : (I → ℕ) → ℤ[T;T⁻¹], IsColoredJonesFunction C K J := by
  have h : ∀ n : I → ℕ, ∃ p : ℤ[T;T⁻¹],
      IsLinkValue C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (⟨K.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ i => (n i : ℤ))
        (eval₂ (Int.castRingHom (RatFunc ℚ))
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) p) := fun n => by
    obtain ⟨x, hx⟩ := exists_isLinkValue C
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) hC.1 not_isOfFinOrder_ratFuncX
      (⟨K.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ i => (n i : ℤ)) (fun _ i => Int.natCast_nonneg (n i))
    obtain ⟨p, hp⟩ := hx.exists_eval₂_eq hC
    exact ⟨p, hp ▸ hx⟩
  choose J hJ using h
  exact ⟨J, ⟨hC, hJ⟩, fun J' hJ' => eq_of_isColoredJonesFunction hJ' ⟨hC, hJ⟩⟩

/-- Isotopic knots have the same coloured Jones function. -/
theorem of_isotopic (hK : K'.IsotopicB K) (h : IsColoredJonesFunction C K J) :
    IsColoredJonesFunction C K' J :=
  ⟨h.1, fun n =>
  IsLinkValue.Sanity.isLinkValue_of_isotopic C _ ⟨K.toSphere, fun _ => 0⟩ ⟨K'.toSphere, fun _ => 0⟩ hK.toSphere rfl _
    _ (h.2 n)⟩

/-- The trivial module: for the Cartan datum of a simple Lie algebra the coloured Jones function
of the unknot has the value `1` at the colour `0`. -/
theorem unknot_zero (hC : C.IsSimple) (h : IsColoredJonesFunction C Knot.unknot J) : J 0 = 1 := by
  have h1 := IsLinkValue.Sanity.isLinkValue_unknot_zero C hC.1 (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
    not_isOfFinOrder_ratFuncX
  have h0 : (fun (_ : Fin 1) (i : I) => (((0 : I → ℕ) i : ℕ) : ℤ)) = fun _ => 0 := by
    funext _ i
    simp
  have h2 := h.2 0
  rw [h0] at h2
  exact eval₂_ratFuncX_injective ((h2.unique h1).trans (map_one _).symm)

/-- Each value of the coloured Jones function, read at `T = X`, is a value of the quantum
invariant `QuantumInvariant.IsKnotValue` of the knot for the module of that highest weight. -/
theorem isKnotValue (h : IsColoredJonesFunction C K J) (n : I → ℕ) :
    IsKnotValue C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (fun i => (n i : ℤ)) K
      (eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (J n)) :=
  ⟨⟨K.toSphere, fun _ => 0⟩, _, Knot.Link.IsotopicB.refl _, h.2 n, by
    simp [IsKnotValue.deframe]⟩

/-- A function with values in `ℚ(X)` that gives, for every colour, a value of the quantum
invariant of the knot with the framing zero is the coloured Jones function read at `T = X`. -/
theorem eq_eval₂_of_forall_isLinkValue (h : IsColoredJonesFunction C K J)
    (F : (I → ℕ) → RatFunc ℚ)
    (hF : ∀ n : I → ℕ, IsLinkValue C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (⟨K.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ i => (n i : ℤ)) (F n)) (n : I → ℕ) :
    F n = eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (J n) :=
  (hF n).unique (h.2 n)

end General

/-! ### Quantum `sl₂` -/

/-- The unknot for `sl₂`: a function is the coloured Jones function of the unknot exactly when
its value at the colour `n`, the module of dimension `n + 1`, is the quantum integer
`T ^ (-2 n) + T ^ (-2 n + 4) + ⋯ + T ^ (2 n)`. -/
theorem isColoredJonesFunction_unknot_typeA_one_iff (J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]) :
    IsColoredJonesFunction (typeA 1) Knot.unknot J ↔
      ∀ n : Fin 1 → ℕ, J n = ∑ j ∈ Finset.range (n 0 + 1), T (2 * (2 * (j : ℤ) - n 0)) := by
  have key : ∀ n : Fin 1 → ℕ,
      IsLinkValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ i => (n i : ℤ))
        (eval₂ (Int.castRingHom (RatFunc ℚ))
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (∑ j ∈ Finset.range (n 0 + 1), T (2 * (2 * (j : ℤ) - n 0)))) := fun n => by
    have h := isLinkValue_unknot_typeA_one_eval₂ (n 0) 0
    rw [zero_mul, T_zero, one_mul] at h
    have hn : (fun (_ : Fin 1) (i : Fin 1) => (n i : ℤ)) = fun _ _ => (n 0 : ℤ) := by
      funext _ i
      rw [Subsingleton.elim i 0]
    rw [hn]
    exact h
  constructor
  · exact fun h n => eval₂_ratFuncX_injective ((h.2 n).unique (key n))
  · intro h
    refine ⟨isSimple_typeA_one, fun n => ?_⟩
    rw [h n]
    exact key n

/-- The coloured Jones function of the unknot for `sl₂`, at the module of dimension two, has the
value `T² + T ^ (-2)`, that is `q ^ (1 / 2) + q ^ (-1 / 2)`. -/
theorem unknot_typeA_one_one {J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction (typeA 1) Knot.unknot J) :
    J (fun _ => 1) = T (-2) + T 2 := by
  rw [(isColoredJonesFunction_unknot_typeA_one_iff J).1 h]
  simp [Finset.sum_range_succ]

/-- The constant function `1` is not the coloured Jones function of the unknot for `sl₂`. -/
theorem not_isColoredJonesFunction_unknot_const_one :
    ¬ IsColoredJonesFunction (typeA 1) Knot.unknot fun _ => 1 := fun h => by
  have h1 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero))
    (unknot_typeA_one_one h)
  norm_num [zpow_neg] at h1

/-- The left trefoil for `sl₂`, at the module of dimension two: the coloured Jones function has
the value `T² + T⁶ + T¹⁰ - T¹⁸`, that is `(q ^ (1 / 2) + q ^ (-1 / 2)) (q + q³ - q⁴)` with
`T = q ^ (1 / 4)`. -/
theorem leftTrefoil_typeA_one_one {J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction (typeA 1) Knot.leftTrefoil J) :
    J (fun _ => 1) = T 2 + T 6 + T 10 - T 18 := by
  have h1 := ((IsLinkValue.Sanity.isLinkValue_leftTrefoil_typeA_one
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) not_isOfFinOrder_ratFuncX).2).update_framing
    0 3
  have hf : Function.update (fun _ : Fin 1 => (-3 : ℤ)) 0 (-3 + 3) = fun _ => 0 := by
    funext c
    rw [Subsingleton.elim c 0, Function.update_self]
    norm_num
  simp only [hf] at h1
  have h2 := h.2 fun _ => 1
  have hc : (fun (_ : Fin 1) (i : Fin 1) => (((fun _ => 1 : Fin 1 → ℕ) i : ℕ) : ℤ)) =
      fun _ _ => 1 := by
    funext _ i
    simp
  rw [hc] at h2
  refine eval₂_ratFuncX_injective ((h2.unique h1).trans ?_)
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [scaledCasimir_typeA_one]
  simp only [map_add, map_sub, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  norm_num [zpow_neg]
  field_simp

/-- The value of the left trefoil is the value of the unknot times the Jones polynomial
`q + q³ - q⁴` of the left trefoil, with `q = T⁴`. -/
theorem leftTrefoil_eq_unknot_mul {J J' : (Fin 1 → ℕ) → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction (typeA 1) Knot.leftTrefoil J)
    (h' : IsColoredJonesFunction (typeA 1) Knot.unknot J') :
    J (fun _ => 1) = J' (fun _ => 1) * (T 4 + T 12 - T 16) := by
  rw [leftTrefoil_typeA_one_one h, unknot_typeA_one_one h']
  simp only [add_mul, mul_add, mul_sub, ← T_add]
  norm_num
  ring

/-- The coloured Jones function of the unknot for `sl₂` is not that of the left trefoil. -/
theorem not_isColoredJonesFunction_leftTrefoil_of_unknot {J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction (typeA 1) Knot.unknot J) :
    ¬ IsColoredJonesFunction (typeA 1) Knot.leftTrefoil J := fun h' => by
  have h1 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero))
    ((unknot_typeA_one_one h).symm.trans (leftTrefoil_typeA_one_one h'))
  norm_num [zpow_neg] at h1

/-- The value at `T = 1` is the dimension of the module: for `sl₂`, every knot of `ℝ³` and every
colour `n`, the coloured Jones function has the value `n + 1` at `T = 1`. -/
theorem eval₂_one_typeA_one {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]} (h : IsColoredJonesFunction (typeA 1) K J) (n : Fin 1 → ℕ) :
    eval₂ (Int.castRingHom ℚ) 1 (J n) = (n 0 : ℚ) + 1 := by
  have h1 := IsLinkValue.eval_one_typeA_one _ _ _ (h.2 n)
  rw [(eval₂_mem_laurentRing_and_eval_one (J n)).2] at h1
  simpa using h1

/-! ### Rank two and a datum that is not of finite type -/

/-- Rank two: the coloured Jones function of the unknot for `sl₃` has the value
`T⁶ + 1 + T ^ (-6)` at the first fundamental weight, the quantum dimension `q + 1 + q⁻¹` of the
vector module, with `T = q ^ (1 / 6)`. -/
theorem unknot_typeA_two_vector {J : (Fin 2 → ℕ) → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction (typeA 2) Knot.unknot J) : J ![1, 0] = T 6 + 1 + T (-6) := by
  have h1 := (IsLinkValue.Sanity.isLinkValue_unknot_typeA_two_vector
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) not_isOfFinOrder_ratFuncX).2.2
  have h2 := h.2 ![1, 0]
  have hc : (fun (_ : Fin 1) (i : Fin 2) => (((![1, 0] : Fin 2 → ℕ) i : ℕ) : ℤ)) =
      fun _ => ![1, 0] := by
    funext _ i
    fin_cases i <;> simp
  rw [hc] at h2
  refine eval₂_ratFuncX_injective ((h2.unique h1).trans ?_)
  simp only [map_add, map_one, eval₂_T]

/-- For the affine datum `A₁⁽¹⁾`, which is not the Cartan datum of a simple Lie algebra, no
function is a coloured Jones function of any knot. -/
theorem not_isColoredJonesFunction_affineA1 (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (J : (Fin 2 → ℕ) → ℤ[T;T⁻¹]) : ¬ IsColoredJonesFunction affineA1 K J := fun h =>
  (IsLinkValue.Sanity.not_isLinkValue_affineA1 _ _ _ _).2 (h.2 0)

/-- The rank zero datum, that of the Lie algebra `0`, which is not simple, has no coloured Jones
function, although it is of finite type and its quantum invariant exists. -/
theorem not_isColoredJonesFunction_rankZero (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (J : (Fin 0 → ℕ) → ℤ[T;T⁻¹]) : ¬ IsColoredJonesFunction (typeA 0) K J := fun h =>
  h.1.2.1.1.elim Fin.elim0

/-- Rescaling the invariant form is not allowed: the datum of `sl₂` with the symmetrizer `2`,
for which `q` would be replaced by `q²`, has no coloured Jones function. -/
theorem not_isColoredJonesFunction_of_two_le (C : CartanDatum (Fin 1)) (hd : 2 ≤ C.d 0)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]) :
    ¬ IsColoredJonesFunction C K J := fun h => by
  obtain ⟨i, hi⟩ := h.1.2.2
  rw [Subsingleton.elim i 0] at hi
  omega

/-! ### The coloured Jones function of `sl₂` with the dimensions as colours -/

/-- The quantum integer: `(T² - T ^ (-2)) (T ^ (-2 k) + T ^ (-2 k + 4) + ⋯ + T ^ (2 k))` is
`T ^ (2 (k + 1)) - T ^ (-2 (k + 1))`. -/
theorem sub_mul_sum_T (k : ℕ) :
    (T 2 - T (-2) : ℤ[T;T⁻¹]) * ∑ j ∈ Finset.range (k + 1), T (2 * (2 * (j : ℤ) - k)) =
      T (2 * ((k : ℤ) + 1)) - T (-(2 * ((k : ℤ) + 1))) := by
  have h := Finset.sum_range_sub (fun j : ℕ => (T (4 * (j : ℤ) - 2 * k - 2) : ℤ[T;T⁻¹])) (k + 1)
  rw [Finset.mul_sum]
  have h1 : ∀ j ∈ Finset.range (k + 1),
      (T 2 - T (-2) : ℤ[T;T⁻¹]) * T (2 * (2 * (j : ℤ) - k)) =
        T (4 * ((j + 1 : ℕ) : ℤ) - 2 * k - 2) - T (4 * (j : ℤ) - 2 * k - 2) := fun j _ => by
    rw [sub_mul, ← T_add, ← T_add]
    congr 2 <;> push_cast <;> ring
  rw [Finset.sum_congr rfl h1, h]
  congr 2 <;> push_cast <;> ring

/-- The colour `n` is the module of dimension `n + 1`: for `sl₂` the coloured Jones function of
the unknot at the colour `n` is the value at the colour `n + 1` of the coloured Jones function
`ColoredJones.IsJonesFunction` of the unknot, whose colours are the dimensions, with `T` for
its variable `t`. -/
theorem unknot_eq_isJonesFunction {J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]} {J' : ℤ → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction (typeA 1) Knot.unknot J)
    (h' : ColoredJones.IsJonesFunction Knot.unknot.toSphere J') (n : Fin 1 → ℕ) :
    J n = J' ((n 0 : ℤ) + 1) := by
  have h1 := ColoredJones.KnotFunctionSanity.isJonesFunction_unknot_apply h' ((n 0 : ℤ) + 1)
  have h2 := sub_mul_sum_T (n 0)
  rw [← (isColoredJonesFunction_unknot_typeA_one_iff J).1 h n, ← h1] at h2
  have hne : (T 2 - T (-2) : ℤ[T;T⁻¹]) ≠ 0 := fun h0 => by
    have h3 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h0
    norm_num [zpow_neg] at h3
  exact mul_left_cancel₀ hne h2

/-- For `sl₂` and the left trefoil, the coloured Jones function at the module of dimension two
is the value at the colour `2` of the coloured Jones function `ColoredJones.IsJonesFunction` of
the left trefoil. -/
theorem leftTrefoil_eq_isJonesFunction {J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]} {J' : ℤ → ℤ[T;T⁻¹]}
    (h : IsColoredJonesFunction (typeA 1) Knot.leftTrefoil J)
    (h' : ColoredJones.IsJonesFunction Knot.leftTrefoil.toSphere J') :
    J (fun _ => 1) = J' 2 := by
  rw [leftTrefoil_typeA_one_one h,
    ColoredJones.KnotFunctionSanity.isJonesFunction_leftTrefoil_two h']

end Sanity

end IsColoredJonesFunction

end QuantumInvariant
