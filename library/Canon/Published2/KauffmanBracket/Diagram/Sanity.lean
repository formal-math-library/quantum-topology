import Canon.Published2.KauffmanBracket.Diagram
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Checks.LinkPoly.Jones
import Canon.Lemmas.LinkPoly.Curl
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Lemmas.LinkPoly.JonesTransfer
import Canon.Lemmas.LinkPoly.ReidemeisterBracket
import Canon.LinkPoly.NormalisedBracket
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the Kauffman bracket at a unit and of the curl factor

* The state sum: the value is the sum over the states of the diagram, with the unit in place of the
  variable.
* The rules: the crossing rule, the circle rule and the value `1` on the empty diagram, and these
  three determine the value.
* At the variable of the Laurent polynomials the value is the bracket itself, and ring homomorphisms
  carry values to values.
* The Reidemeister moves: a positive curl multiplies the value by the curl factor, a negative one by
  its inverse, the framed moves do not change it; the curl factor is the only element with this
  property.
* At the variable of the Laurent polynomials the curl factor is `-A ^ 3`, and its powers turn the
  bracket into the normalised bracket of an oriented diagram.
* Values at `A = 2` modulo `101`, where the round circle, its diagram with a curl and the two
  trefoils are told apart, and at `A = 1` and `A = -1` over the integers.
-/

namespace Published2.KauffmanBracket.DiagramSanity

open _root_.Diagram LaurentPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### The state sum and the rules -/

/-- The value is the sum over all states of `A` to the number of `A`-smoothings, `A⁻¹` to the
number of `B`-smoothings and the value of a circle to the number of circles. -/
theorem diagramValue_eq_sum (A : Rˣ) (D : PD) :
    diagramValue A D = ∑ s : D.State,
      (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ D.numCircles s :=
  LinkPoly.eval₂_kauffmanBracket A D

/-- The value is the library's state sum at the unit. -/
theorem diagramValue_eq_bracketAt (A : Rˣ) (D : PD) :
    diagramValue A D = LinkPoly.bracketAt A D :=
  LinkPoly.eval₂_kauffmanBracket A D

/-- The crossing rule, the circle rule and the value on the empty diagram. -/
theorem diagramValue_rules (A : Rˣ) :
    (∀ (D : PD) (c : D.Crossing), diagramValue A D =
      A * diagramValue A (D.resolve c false) +
        ((A⁻¹ : Rˣ) : R) * diagramValue A (D.resolve c true)) ∧
    (∀ D : PD, diagramValue A D.addLoop =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * diagramValue A D) ∧
    diagramValue A Example.empty = 1 := by
  simp only [diagramValue_eq_bracketAt]
  obtain ⟨h1, h2, h3⟩ := Checks.LinkPoly.bracketAt_rules A
  exact ⟨h1, h2, h3 _ rfl rfl⟩

/-- A function on diagrams with the three rules is the value of the bracket. -/
theorem eq_diagramValue_of_rules (A : Rˣ) (f : PD → R)
    (hres : ∀ (D : PD) (c : D.Crossing),
      f D = A * f (D.resolve c false) + ((A⁻¹ : Rˣ) : R) * f (D.resolve c true))
    (hloop : ∀ D : PD, f D.addLoop = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * f D)
    (hempty : ∀ D : PD, D.numCrossings = 0 → D.loops = 0 → f D = 1) :
    f = diagramValue A :=
  funext fun D => (Checks.LinkPoly.eq_bracketAt_of_rules A f hres hloop hempty D).trans
    (diagramValue_eq_bracketAt A D).symm

/-! ### The variable and changes of the ring -/

/-- At the variable `A` of the Laurent polynomials the value is the Kauffman bracket. -/
theorem diagramValue_variable (D : PD) :
    diagramValue (isUnit_T (R := ℤ) 1).unit D = LinkPoly.kauffmanBracket D :=
  diagramValue_eq_bracketAt _ D

/-- A ring homomorphism carries the value at a unit to the value at the image of the unit. -/
theorem map_diagramValue (f : R →+* S) (A : Rˣ) (D : PD) :
    f (diagramValue A D) = diagramValue (Units.map (f : R →* S) A) D := by
  rw [diagramValue_eq_bracketAt, diagramValue_eq_bracketAt, LinkPoly.map_bracketAt]

/-! ### The Reidemeister moves -/

/-- A positive curl multiplies the value by the curl factor. -/
theorem diagramValue_of_addsCurl_true (A : Rˣ) {D D' : PD} (h : PD.AddsCurl true D D') :
    diagramValue A D' = curlFactor A * diagramValue A D := by
  rw [diagramValue_eq_bracketAt, diagramValue_eq_bracketAt, LinkPoly.bracketAt_of_addsCurl_true A h,
    curlFactor, Units.val_neg, Units.val_pow_eq_pow_val]

/-- A negative curl multiplies the value by the inverse of the curl factor. -/
theorem diagramValue_of_addsCurl_false (A : Rˣ) {D D' : PD} (h : PD.AddsCurl false D D') :
    diagramValue A D' = ((curlFactor A)⁻¹ : Rˣ) * diagramValue A D := by
  rw [diagramValue_eq_bracketAt, diagramValue_eq_bracketAt,
    LinkPoly.bracketAt_of_addsCurl_false A h, curlFactor, inv_neg, ← inv_pow, Units.val_neg,
    Units.val_pow_eq_pow_val]

/-- The value is an invariant of framed links: the second and the third move and the framed first
move do not change it. -/
theorem diagramValue_of_framedReidemeisterEquivalent (A : Rˣ) {D D' : PD}
    (h : D.FramedReidemeisterEquivalent D') : diagramValue A D' = diagramValue A D := by
  rw [diagramValue_eq_bracketAt, diagramValue_eq_bracketAt]
  exact LinkPoly.bracketAt_eq_of_framedReidemeisterEquivalent A h

/-- The diagram `kink` is the round circle with a positive curl. -/
theorem addsCurl_unknot_kink : PD.AddsCurl true Example.unknot Example.kink :=
  ⟨((0 : Fin 1), 0), by decide, by decide, fun x => x.elim0, fun _ => 0, by decide,
    fun x => x.elim0, by decide, fun x => x.elim0, fun x => x.elim0⟩

/-! ### The curl factor at the variable -/

/-- At the variable `A` of the Laurent polynomials the curl factor is `-A ^ 3`. -/
theorem curlFactor_variable : (curlFactor (isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = -T 3 := by
  rw [curlFactor, Units.val_neg, Units.val_pow_eq_pow_val, IsUnit.unit_spec, T_pow]
  rfl

/-- The curl factor is the only Laurent polynomial by which the bracket changes at all positive
curls. -/
theorem eq_curlFactor_variable (p : ℤ[T;T⁻¹]) (hp : ∀ D D' : PD, PD.AddsCurl true D D' →
    LinkPoly.kauffmanBracket D' = p * LinkPoly.kauffmanBracket D) :
    p = curlFactor (isUnit_T (R := ℤ) 1).unit := by
  have h0 : LinkPoly.kauffmanBracket Example.unknot ≠ 0 := by
    have h1 := (diagramValue_rules (isUnit_T (R := ℤ) 1).unit).2.1 Example.empty
    rw [(diagramValue_rules _).2.2, mul_one, diagramValue_variable] at h1
    exact fun h => LinkPoly.neg_sq_unit_T_sub_ne_zero (h1.symm.trans h)
  have h1 := diagramValue_of_addsCurl_true (isUnit_T (R := ℤ) 1).unit addsCurl_unknot_kink
  rw [diagramValue_variable, diagramValue_variable] at h1
  exact mul_right_cancel₀ h0 ((hp _ _ addsCurl_unknot_kink).symm.trans h1)

/-- The normalised bracket of an oriented diagram is the bracket times the curl factor to the power
of minus the writhe. -/
theorem normalisedKauffmanBracket_eq (D : PD) (o : D.Orientation) :
    LinkPoly.normalisedKauffmanBracket D o =
      (curlFactor (isUnit_T (R := ℤ) 1).unit ^ (-D.writhe o) : ℤ[T;T⁻¹]ˣ) *
        LinkPoly.kauffmanBracket D := by
  have h : curlFactor (isUnit_T (R := ℤ) 1).unit = -(isUnit_T (R := ℤ) 3).unit :=
    Units.ext (curlFactor_variable.trans (by rw [Units.val_neg, IsUnit.unit_spec]))
  rw [h, LinkPoly.normalisedKauffmanBracket]

/-! ### Values -/

/-- The unit `2` of the integers modulo `101`, with the inverse `51`. -/
def two : (ZMod 101)ˣ := ⟨2, 51, by decide, by decide⟩

/-- The value of the circle with a positive curl at `A = 2` modulo `101`. -/
theorem diagramValue_two_kink : diagramValue two Example.kink = -2 ^ 3 * (-2 ^ 2 - 51 ^ 2) := by
  simp only [diagramValue_eq_bracketAt]
  decide

/-- Values at `A = 2` modulo `101`: the round circle, the Hopf link and the left-handed trefoil. -/
theorem diagramValue_two :
    diagramValue two Example.unknot = -2 ^ 2 - 51 ^ 2 ∧
      diagramValue two Example.hopf = (-2 ^ 2 - 51 ^ 2) * (-2 ^ 4 - 51 ^ 4) ∧
      diagramValue two Example.trefoilLeft =
        (-2 ^ 2 - 51 ^ 2) * (2 ^ 7 - 2 ^ 3 - 51 ^ 5) := by
  simp only [diagramValue_eq_bracketAt]
  decide

/-- The value changes under the first move, and it tells the two trefoils apart. -/
theorem diagramValue_two_ne :
    diagramValue two Example.kink ≠ diagramValue two Example.unknot ∧
      diagramValue two Example.trefoilLeft ≠ diagramValue two Example.trefoilRight := by
  simp only [diagramValue_eq_bracketAt]
  decide

/-- The curl factor at `A = 2` modulo `101` is `-8`, not `8` and not its inverse. -/
theorem curlFactor_two :
    (curlFactor two : ZMod 101) = -8 ∧ (curlFactor two : ZMod 101) ≠ 8 ∧
      curlFactor two ≠ (curlFactor two)⁻¹ := by
  decide

/-- The curl factor is determined by a single curl: at `A = 2` modulo `101` it is the only element
that multiplies the value of the round circle to that of the circle with a positive curl. -/
theorem eq_curlFactor_two (c : ZMod 101)
    (h : diagramValue two Example.kink = c * diagramValue two Example.unknot) :
    c = curlFactor two := by
  simp only [diagramValue_eq_bracketAt] at h
  revert c
  decide

/-- At `A = 1` and at `A = -1` over the integers the curl factor is `-1` and `1`. -/
theorem curlFactor_one : curlFactor (1 : ℤˣ) = -1 ∧ curlFactor (-1 : ℤˣ) = 1 := by
  decide

end Published2.KauffmanBracket.DiagramSanity
