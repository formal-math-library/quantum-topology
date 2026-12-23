/-
Tests of the trace form.
-/
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Basis
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Subfactor
import Canon.PlanarAlgebra.Shaded.TemperleyLieb
import Canon.PlanarAlgebra.Shaded.TraceForm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-!
# Tests of the trace form

On the algebra of numbers the form is `x ȳ`.  It is positive on the spaces of a subfactor planar
algebra and on those of the Temperley–Lieb algebra for `δ ≥ 2`, and the empty diagram has norm
one.
-/

namespace ShadedPlanar.TraceFormSanity

open TemperleyLiebB
open scoped ComplexConjugate

/-- The algebra of numbers: a tangle multiplies its arguments and the involution conjugates. -/
noncomputable def numbers : Operations fun _ : Colour => ℂ where
  act T x := ((discs T.word).map x).prod
  star z := (starRingEnd ℂ) z

theorem numbers_mul (s : Bool) (n : ℕ) (z z' : ℂ) :
    numbers.mul (s := s) (n := n) z z' = z * z' := by
  show ((discs (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n)).map
    fun b => bif b then z' else z).prod = z * z'
  simp [discs_cons, discs_maxes, Slice.name?]

theorem numbers_rightTrace (s : Bool) (n : ℕ) (z : ℂ) :
    numbers.rightTrace (s := s) (n := n) z = z := by
  have hc : numbers.act (Picture.closeRight s n) (fun _ => z) = z := by
    show ((discs (Slice.disc 0 () :: maxes 0 n)).map fun _ => z).prod = z
    simp [discs_cons, discs_maxes, Slice.name?]
  have h : ∃! c : ℂ, c • numbers.empty s = z := ⟨z, mul_one z, fun c hc => by
    rw [← hc]; exact (mul_one c).symm⟩
  rw [Operations.rightTrace, hc, Operations.scalar, dif_pos h]
  exact h.unique h.exists.choose_spec (mul_one z)

/-- On the algebra of numbers the form is `x ȳ`: linear in the first argument, conjugate-linear in
the second. -/
theorem scalar_value (s : Bool) (n : ℕ) (x y : ℂ) :
    numbers.traceForm (s := s) (n := n) x y = x * conj y := by
  rw [Operations.traceForm, numbers_mul, numbers_rightTrace, mul_comm]
  rfl

/-- Exchanging the arguments changes the value. -/
theorem scalar_I_one :
    numbers.traceForm (s := false) (n := 1) Complex.I (1 : ℂ) = Complex.I ∧
      numbers.traceForm (s := false) (n := 1) (1 : ℂ) Complex.I = -Complex.I := by
  rw [scalar_value, scalar_value]
  simp

/-- The form of a subfactor planar algebra is positive on every non-zero element with unshaded
distinguished interval. -/
theorem isSubfactor_traceForm_pos {P : Colour → Type} [∀ c, AddCommGroup (P c)]
    [∀ c, Module ℂ (P c)] {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ) (n : ℕ)
    (x : P (false, n)) (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ O.traceForm x x = (r : ℂ) :=
  h.positive n x hx

/-- On the Temperley–Lieb algebra the form is positive for `δ ≥ 2`, on every colour. -/
theorem temperleyLieb_traceForm_pos {δ : ℝ} (hδ : 2 ≤ δ) (s : Bool) (n : ℕ)
    (x : TemperleyLiebSpace (s, n)) (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (temperleyLieb δ).traceForm x x = (r : ℂ) :=
  rightTrace_star_mul_self_pos hδ s n x hx

/-- The pairing of the two points of a strand. -/
def strand : Diagram 0 2 :=
  ⟨Sum.map _root_.id ![1, 0], by decide⟩

/-- The form is not normalised: the through strand has squared norm `δ`. -/
theorem temperleyLieb_strand (δ : ℝ) :
    (temperleyLieb δ).traceForm (s := false) (n := 1) ((temperleyLieb δ).unit false 1)
      ((temperleyLieb δ).unit false 1) = (δ : ℂ) := by
  have hu : (temperleyLieb δ).unit false 1 = Finsupp.single strand 1 := by
    refine (temperleyLieb_act_nofun_eq δ (Y := (false, 1)) _ _ (D := strand) (k := 0) ?_).trans
      (by rw [pow_zero])
    decide +kernel
  have hs : (temperleyLieb δ).star (c := (false, 1)) (Finsupp.single strand 1) =
      Finsupp.single strand 1 := by
    show Finsupp.mapRange conj (map_zero _) (mirrorLin rfl rfl (Finsupp.single strand 1)) = _
    rw [mirrorLin_single, Finsupp.mapRange_single, map_one,
      show strand.mirrorCast rfl rfl = strand by decide +kernel]
  have hm : (temperleyLieb δ).mul (s := false) (n := 1) (Finsupp.single strand 1)
      (Finsupp.single strand 1) = Finsupp.single strand 1 := by
    have hb : (fun b : Bool => bif b then (Finsupp.single strand (1 : ℂ)) else
        Finsupp.single strand 1) = fun _ => Finsupp.single strand 1 :=
      funext fun b => by cases b <;> rfl
    show (temperleyLieb δ).act (Picture.mul false 1) _ = _
    rw [hb]
    refine (temperleyLieb_act_single_eq (X := fun _ : Bool => ((false, 1) : Colour))
      (Y := (false, 1)) δ _ (fun _ => strand) (D := strand) (k := 0) ?_).trans (by rw [pow_zero])
    decide +kernel
  have hc : (temperleyLieb δ).act (Picture.closeRight false 1)
      (fun _ => Finsupp.single strand (1 : ℂ)) = (δ : ℂ) • (temperleyLieb δ).empty false := by
    refine ((temperleyLieb_act_single_eq (X := fun _ : Unit => ((false, 1) : Colour))
      (Y := (false, 0)) δ _ (fun _ => strand) (D := Diagram.id 0) (k := 1) ?_).trans
      (by rw [pow_one])).trans
        ((Finsupp.smul_single (δ : ℂ) (Diagram.id 0) (1 : ℂ)).trans
          (by rw [smul_eq_mul, mul_one])).symm
    decide +kernel
  rw [hu, Operations.traceForm, hs, hm, Operations.rightTrace, hc, Operations.scalar]
  have hne : (temperleyLieb δ).empty false ≠ 0 :=
    Finsupp.single_ne_zero.2 one_ne_zero
  have hex : ∃! c : ℂ, c • (temperleyLieb δ).empty false =
      (δ : ℂ) • (temperleyLieb δ).empty false :=
    ⟨δ, rfl, fun c hc => smul_left_injective ℂ hne hc⟩
  rw [dif_pos hex]
  exact hex.unique hex.exists.choose_spec rfl

end ShadedPlanar.TraceFormSanity
