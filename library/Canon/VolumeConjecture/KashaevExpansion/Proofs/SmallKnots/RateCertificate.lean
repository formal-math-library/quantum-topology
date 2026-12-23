/-
A test that the rate at a certified saddle is a sum of Rogers values of given flattenings.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Value
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RogersCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RogersConjugate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.RootConjugate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SaddleCertificate

/-!
# Certified rates

At a certified saddle the symbols of a sum have flattenings whose first integers are read from the
branches of their arguments and whose second integers account for the linear phase.  With a
certificate comparing them to flattenings at given fractions of the same field this gives `2π i`
times the rate as a combination of the Rogers values of the latter, modulo `π²`.

## Main definitions

* `VolumeConjecture.Expansion.RogersCertificate.rateTest`: the test.

## Main results

* `VolumeConjecture.Expansion.RogersCertificate.exists_two_pi_I_mul_rate`
* `VolumeConjecture.Expansion.RogersCertificate.exists_two_pi_I_mul_conj_rate`: the same for a
  saddle at the conjugate of the root of the fractions.
-/

noncomputable section

open Complex Finset
open scoped Real ComplexConjugate

namespace VolumeConjecture.Expansion

namespace SaddleData

variable {n : ℕ} (C : SaddleData n) (D : DilogData n)

/-- The real part of the argument of a symbol is within `1 / 2` of `m`. -/
def branchTest (j : Fin D.numTerms) (m : ℤ) : Bool :=
  decide (2 ^ argPrecision * (2 * m - 1) < (C.strandInterval D j).1 ∧
    (C.strandInterval D j).2 < 2 ^ argPrecision * (2 * m + 1))

variable {C D} {u : ℂ}

/-- The tested branch. -/
theorem abs_re_arg_sub_lt (hu : C.root.IsRoot u) (hC : C.check D = true) {j : Fin D.numTerms}
    {m : ℤ} (h : C.branchTest D j m = true) :
    |((D.term j).arg (C.point u)).re - m| < 1 / 2 := by
  obtain ⟨hlo, hhi⟩ := of_decide_eq_true h
  obtain ⟨a, b⟩ := re_arg_mem hu hC j
  have hlo' := Int.cast_lt (R := ℝ).2 hlo
  have hhi' := Int.cast_lt (R := ℝ).2 hhi
  push_cast at hlo' hhi'
  rw [pow_succ] at a b
  have hP : (0 : ℝ) < 2 ^ argPrecision := by positivity
  rw [abs_lt]
  constructor <;> nlinarith

end SaddleData

namespace RogersCertificate

variable {n k T : ℕ} (R : RogersCertificate k) (C : SaddleData n) (D : DilogData n)
  (m q : Fin D.numTerms → ℤ) (i : Fin D.numTerms → Fin k) (x : Fin T → List ℤ × List ℤ)
  (e p' q' : Fin T → ℤ) (i' : Fin T → Fin k)

/-- The combination: minus the signed symbols and the given flattenings. -/
def rateEntries : List (RogersEntry k) :=
  List.ofFn (Fin.append
    (fun j => ⟨-(D.term j).sign, i j, 2 * (m j - (D.term j).atN), q j⟩)
    fun t => ⟨e t, i' t, p' t, q' t⟩)

/-- The test of the rate. -/
def rateTest : Bool :=
  decide (∀ j, C.branchTest D j (m j) = true ∧
    R.root.eqFrac (R.point (i j)) (C.symbolFrac D j) = true ∧
    (C.root.eltBall (C.symbolFrac D j).2).neZero = true) &&
  decide (∀ t, R.root.eqFrac (R.point (i' t)) (x t) = true ∧
    (C.root.eltBall (x t).2).neZero = true) &&
  decide (∀ l, ((∑ j, (D.term j).sign * q j * (D.term j).coeff l : ℤ) : ℚ) = -2 * D.linN l) &&
  decide (6 ∣ R.sixths) && R.check (rateEntries D m q i e p' q' i')

variable {R C D m q i x e p' q' i'} {u : ℂ}

/-- **The certified rate**: modulo `π²`, `2π i` times the rate is minus the combination of the
Rogers values of the given flattenings. -/
theorem exists_two_pi_I_mul_rate (hroot : R.root = C.root) (hu : C.root.IsRoot u)
    (hC : C.check D = true) (h : R.rateTest C D m q i x e p' q' i' = true)
    {G : Fin T → FlattenedBloch.Flattening} (hz : ∀ t, (G t).z.1 = fracValue u (x t))
    (hp : ∀ t, (G t).p = p' t) (hq : ∀ t, (G t).q = q' t) :
    ∃ l : ℤ, 2 * π * I * D.rate (C.point u) =
      -∑ t, (e t : ℂ) * rogersTerm (G t) + l * (π : ℂ) ^ 2 := by
  simp only [rateTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hj, ht⟩, hlin⟩, h6⟩, hR⟩ := h
  have hu' : R.root.IsRoot u := hroot ▸ hu
  have hP : ∀ a, R.pointTest a = true := by
    have := hR
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1.1.1
  have hpt : ∀ j, fracValue u (R.point (i j)) = exp (2 * π * I * (D.term j).arg (C.point u)) :=
    fun j => (hu'.fracValue_eq_of_eqFrac (point_ne hu' (hP _)).1
      ((hu.contains_eltBall _).ne_zero (hj j).2.2) (hj j).2.1).trans
        (SaddleData.exp_arg hu hC j).symm
  let W : Fin D.numTerms → FlattenedBloch.Flattening := fun j =>
    ⟨⟨_, (point_ne hu' (hP (i j))).2⟩, 2 * (m j - (D.term j).atN), q j⟩
  have hcrit : ∀ l, D.gradient (C.point u) l = 0 := fun l => by
    have e : (complexPoint (fun a => (C.point u a).re) fun a => (C.point u a).im) = C.point u :=
      funext fun a => by simp [re_add_im]
    exact e ▸ SaddleData.gradient_eq_zero hu hC l
  obtain ⟨a, ha⟩ := D.exists_two_pi_I_mul_rate (SaddleData.mem_domain hu hC)
    hcrit (F := W) (m := m) hpt
    (fun j => SaddleData.abs_re_arg_sub_lt hu hC (hj j).1) (fun _ => rfl) hlin
  obtain ⟨b, hb⟩ := exists_sum_value hu' hR
  obtain ⟨s, hs⟩ := h6
  rw [rateEntries, List.map_ofFn, List.sum_ofFn, Fin.sum_univ_add, hs] at hb
  simp only [Function.comp_apply, Fin.append_left, Fin.append_right] at hb
  have hG : ∀ t, fracValue u (R.point (i' t)) = (G t).z.1 := fun t =>
    (hu'.fracValue_eq_of_eqFrac (point_ne hu' (hP _)).1
      ((hu.contains_eltBall _).ne_zero (ht t).2) (ht t).1).trans (hz t).symm
  rw [sum_congr rfl fun j _ => RogersEntry.value_eq (F := W j) rfl rfl rfl,
    sum_congr rfl fun t _ => RogersEntry.value_eq (F := G t) (hG t).symm (hp t) (hq t)] at hb
  refine ⟨a + s + b, ?_⟩
  push_cast at hb ⊢
  simp only [neg_mul, sum_neg_distrib] at hb
  linear_combination ha + hb

/-- **The certified rate of a mirror image**: when the saddle is at the conjugate of the root of
the fractions, `2π i` times the conjugate of the rate is the combination of the Rogers values of
flattenings at the fractions, tested with the opposite integers. -/
theorem exists_two_pi_I_mul_conj_rate {p₀ q₀ : Fin T → ℤ} (hroot : R.root = C.root)
    (hu : C.root.IsRoot (conj u)) (hC : C.check D = true)
    (h : R.rateTest C D m q i x e p' q' i' = true)
    (hx : ∀ t, (C.root.fracBall (x t)).imPos = true ∨ (C.root.fracBall (x t)).imNeg = true)
    (hpq : ∀ t, p' t = -p₀ t ∧ q' t = -q₀ t)
    {F : Fin T → FlattenedBloch.Flattening} (hz : ∀ t, (F t).z.1 = fracValue u (x t))
    (hp : ∀ t, (F t).p = p₀ t) (hq : ∀ t, (F t).q = q₀ t) :
    ∃ l : ℤ, 2 * π * I * conj (D.rate (C.point (conj u))) =
      ∑ t, (e t : ℂ) * rogersTerm (F t) + l * (π : ℂ) ^ 2 := by
  have hne : ∀ t, conj (F t).z.1 ≠ 0 ∧ conj (F t).z.1 ≠ 1 := fun t =>
    ⟨by simpa using (F t).z.2.1, fun h => (F t).z.2.2 (by simpa using congrArg conj h)⟩
  let G : Fin T → FlattenedBloch.Flattening := fun t => ⟨⟨_, hne t⟩, -(F t).p, -(F t).q⟩
  obtain ⟨l, hl⟩ := exists_two_pi_I_mul_rate (G := G) hroot hu hC h
    (fun t => by rw [fracValue_conj, ← hz]) (fun t => by rw [(hpq t).1, ← hp])
    (fun t => by rw [(hpq t).2, ← hq])
  refine ⟨-l, ?_⟩
  have hG : ∀ t, rogersTerm (G t) = conj (rogersTerm (F t)) := fun t => by
    have h' : (fracValue (conj u) (x t)).im ≠ 0 := (hx t).elim
      (fun h => ((hu.im_fracValue _).1 h).ne') fun h => ((hu.im_fracValue _).2 h).ne
    rw [fracValue_conj, ← hz, conj_im, neg_ne_zero] at h'
    exact rogersTerm_conj rfl (mem_slitPlane_of_im_ne_zero h').1
      (mem_slitPlane_of_im_ne_zero h').2 rfl rfl
  simp only [hG] at hl
  have h' := congrArg conj hl
  simp only [map_mul, map_add, map_neg, map_sum, map_pow, map_ofNat, conj_ofReal, conj_I,
    map_intCast, conj_conj] at h'
  push_cast
  linear_combination -h'

end RogersCertificate

end VolumeConjecture.Expansion

end
