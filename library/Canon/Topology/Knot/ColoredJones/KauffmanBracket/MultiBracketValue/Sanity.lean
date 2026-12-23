import Canon.Topology.Knot.ColoredJones.KauffmanBracket.MultiBracketValue
import Canon.Models.UnknotCable

noncomputable section

namespace MultiBracketValueTests

open Set LaurentPolynomial unitInterval Real RoundUnknotModel ConcentricCirclesModel
  UnknotCableModel
open scoped Manifold TensorProduct

/-- The cable `U(zⁿ)` of the standing unknot has the bracket value `(-A² - A⁻²)ⁿ`, computed on its
diagram of `n` concentric circles (no crossing, `n` circles).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem unknot_cable_isBracketValue (n : ℕ) :
    (FramedLink.unknot.cable fun _ => n).IsBracketValue ((-T 2 - T (-2)) ^ n) :=
  ⟨_, ⟨_, ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩,
    image_id _⟩, unknot_cable_isBlackboardRibbon n⟩, concentricDiagram_kauffmanBracket⟩

/-- UNCONDITIONAL, every `n`: `⟨zⁿ⟩_U = (-A² - A⁻²)ⁿ` is a value of the multi-bracket of the
standing unknot.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem isUnknotBracketValue_X_pow (n : ℕ) :
    Kauffman.IsUnknotBracketValue (Polynomial.X ^ n) ((-T 2 - T (-2)) ^ n) :=
  (FramedLink.isMultiBracketValue_tprod_X_pow_iff (L := FramedLink.unknot) (fun _ => n) _).2
    (unknot_cable_isBracketValue n)

/-- UNCONDITIONAL: `⟨z⟩_U = -A² - A⁻²`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem isUnknotBracketValue_X :
    Kauffman.IsUnknotBracketValue Polynomial.X (-T 2 - T (-2)) := by
  simpa only [pow_one] using isUnknotBracketValue_X_pow 1

/-- UNCONDITIONAL: `⟨z²⟩_U = (-A² - A⁻²)²`, two parallel round circles.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem isUnknotBracketValue_X_sq :
    Kauffman.IsUnknotBracketValue (Polynomial.X ^ 2) ((-T 2 - T (-2)) ^ 2) :=
  isUnknotBracketValue_X_pow 2

/-- UNCONDITIONAL, exact: `⟨1⟩_U = c` holds for `c = 1` and for no other `c` (the cable `U(z⁰)` has
no component; its only bracket value is `1`).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem isUnknotBracketValue_one_iff (c : ℤ[T;T⁻¹]) :
    Kauffman.IsUnknotBracketValue 1 c ↔ c = 1 := by
  have h := FramedLink.isMultiBracketValue_tprod_X_pow_iff (L := FramedLink.unknot)
    (fun _ => 0) c
  simp only [pow_zero] at h
  rw [Kauffman.IsUnknotBracketValue, h]
  exact isBracketValue_iff_of_isEmpty (FramedLink.unknot.cable fun _ => 0)
    ⟨fun x => Fin.elim0 x.2⟩ c

/-- A non-example: `⟨1⟩_U` is not `-A² - A⁻²` (the reading that takes `1 = z⁰` for one
strand of the core, not for the empty link).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem not_isUnknotBracketValue_one_circle :
    ¬ Kauffman.IsUnknotBracketValue 1 (-T 2 - T (-2)) := by
  rw [isUnknotBracketValue_one_iff]
  intro h
  have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
    (Units.mk0 (2 : ℚ) two_ne_zero)) h
  simp only [map_sub, map_neg, map_one, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    Units.val_mk0] at key
  norm_num at key

/-- WRONG VALUES REFUTED ON THE DIAGRAM of the cable `U(z²)` (two concentric circles): its bracket
is neither `-A² - A⁻²` (the cable read as the unknot itself) nor `2(-A² - A⁻²)` (the cable read
additively, `⟨z²⟩ = 2⟨z⟩`).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem unknotCableDiagram_two_ne :
    (unknotCableDiagram 2).kauffmanBracket ≠ -T 2 - T (-2) ∧
      (unknotCableDiagram 2).kauffmanBracket ≠ 2 * (-T 2 - T (-2)) := by
  rw [unknotCableDiagram, concentricDiagram_kauffmanBracket]
  constructor
  · intro h
    have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
      (Units.mk0 (2 : ℚ) two_ne_zero)) h
    simp only [map_pow, map_sub, map_neg, LaurentPolynomial.eval₂_T,
      Units.val_zpow_eq_zpow_val, Units.val_mk0] at key
    norm_num at key
  · intro h
    have key := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
      (Units.mk0 (2 : ℚ) two_ne_zero)) h
    simp only [map_pow, map_mul, map_sub, map_neg, map_ofNat, LaurentPolynomial.eval₂_T,
      Units.val_zpow_eq_zpow_val, Units.val_mk0] at key
    norm_num at key

/-- LINEARITY IN EARNEST, a sum: `⟨z + z²⟩_U = ⟨z⟩_U + ⟨z²⟩_U = (-A² - A⁻²) + (-A² - A⁻²)²`
(the supports `{1}` and `{2}` are disjoint, so no uniqueness is needed).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem unknot_isMultiBracketValue_X_add_X_sq :
    FramedLink.unknot.IsMultiBracketValue
      ((⨂ₜ[ℤ[T;T⁻¹]] _, Polynomial.X ^ 1) + (⨂ₜ[ℤ[T;T⁻¹]] _, Polynomial.X ^ 2))
      ((-T 2 - T (-2)) ^ 1 + (-T 2 - T (-2)) ^ 2) := by
  refine (isUnknotBracketValue_X_pow 1).add_of_disjoint (isUnknotBracketValue_X_pow 2) ?_
  rw [FramedLink.repr_tprod_X_pow (L := FramedLink.unknot) (fun _ => 1),
    FramedLink.repr_tprod_X_pow (L := FramedLink.unknot) (fun _ => 2),
    Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ one_ne_zero]
  rw [Finset.disjoint_singleton]
  intro h
  exact absurd (congrFun h ()) (by norm_num)

/-- LINEARITY IN EARNEST, a scalar: `⟨A · z⟩_U = A(-A² - A⁻²) = -A³ - A⁻¹`.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem unknot_isMultiBracketValue_smul_X :
    FramedLink.unknot.IsMultiBracketValue
      ((T 1 : ℤ[T;T⁻¹]) • (⨂ₜ[ℤ[T;T⁻¹]] _, (Polynomial.X ^ 1 : Polynomial ℤ[T;T⁻¹])))
      (-T 3 - T (-1)) := by
  have h := (isUnknotBracketValue_X_pow 1).smul (T 1)
  have e : (T 1 * (-T 2 - T (-2)) ^ 1 : ℤ[T;T⁻¹]) = -T 3 - T (-1) := by
    rw [pow_one, mul_sub, mul_neg, ← T_add, ← T_add]
    norm_num
  rwa [e] at h

/-- THE TIE (`Kauffman.BlackboardCableTie`) AT THE ROUND UNKNOT, `m = 2`, absolutely: the standing
unknot `U` is a blackboard link of the circle diagram `D` of radius `e^{9/20}`; the two-circle
diagram `D'` is a blackboard `2`-cable of `D`; and `D'` is a blackboard diagram of the cable
`U(z²)`, the conclusion of the tie.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem blackboardCableTie_roundUnknot_two :
    FramedLink.unknot.IsBlackboardLinkOf (circleDiagram (Real.exp (9 / 20)) (Real.exp_pos _)) ∧
      (circleDiagram (Real.exp (9 / 20)) (Real.exp_pos _)).IsBlackboardCable 2
        (unknotCableDiagram 2) ∧
      (FramedLink.unknot.cable fun _ => 2).IsBlackboardLinkOf (unknotCableDiagram 2) :=
  ⟨unknot_isBlackboardLinkOf_circle, circle_isBlackboardCable_two,
    ⟨_, ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩,
      image_id _⟩, unknot_cable_isBlackboardRibbon 2⟩⟩

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem isUnknotBracketValue_X_sq_of_cableDiagram :
    Kauffman.IsUnknotBracketValue (Polynomial.X ^ 2) (unknotCableDiagram 2).kauffmanBracket ∧
      (unknotCableDiagram 2).kauffmanBracket = (-T 2 - T (-2)) ^ 2 :=
  ⟨(FramedLink.isMultiBracketValue_tprod_X_pow_iff (L := FramedLink.unknot) (fun _ => 2) _).2
      ⟨_, blackboardCableTie_roundUnknot_two.2.2, rfl⟩,
    concentricDiagram_kauffmanBracket⟩

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem unknotBracket_X_pow_of_agrees (hA : Kauffman.BracketValueAgrees)
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (ho : euclideanChart ∈ SkeinCube.orientedCharts o)
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (Kauffman.skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ))))) (n : ℕ) :
    Kauffman.unknotBracket o (Polynomial.X ^ n) = (-T 2 - T (-2)) ^ n :=
  Kauffman.multiBracket_eq_of_isMultiBracketValue hA o ho h (isUnknotBracketValue_X_pow n)

/-- The relation and the standing `Kauffman.unknotBracket` are TOLD APART where `c ↦ c · [∅]` is
not bijective (case expected empty): there the standing `⟨1⟩` is its junk value `0`, while the
relation has the value `1` and refuses `0`, absolutely.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem unknotBracket_one_ne_of_not_bijective
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (h : ¬ Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (Kauffman.skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ))))) :
    Kauffman.unknotBracket o 1 = 0 ∧ Kauffman.IsUnknotBracketValue 1 1 ∧
      ¬ Kauffman.IsUnknotBracketValue 1 0 := by
  refine ⟨?_, (isUnknotBracketValue_one_iff 1).2 rfl, fun h0 => ?_⟩
  · rw [Kauffman.unknotBracket, Kauffman.multiBracket, LinearMap.comp_apply, Kauffman.bracket,
      dif_neg h]
    rfl
  · exact zero_ne_one ((isUnknotBracketValue_one_iff 0).1 h0)

/-- See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 5.
Catalogue: qt-def-kauffman-multi-bracket. -/
theorem isUnknotBracketValue_X_pow_iff_of_unique (hU : Kauffman.BracketValueUnique) (n : ℕ)
    (c : ℤ[T;T⁻¹]) :
    Kauffman.IsUnknotBracketValue (Polynomial.X ^ n) c ↔ c = (-T 2 - T (-2)) ^ n :=
  ⟨fun hc => Kauffman.isMultiBracketValue_unique hU hc (isUnknotBracketValue_X_pow n),
    fun hc => hc ▸ isUnknotBracketValue_X_pow n⟩

end MultiBracketValueTests
