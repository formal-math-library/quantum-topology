import Canon.Other.Proofs.Lemmas.Skein.Slide.Bridge
import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundVanishing
import Canon.Other.Proofs.Lemmas.Skein.Tubular.CopiesOfCopies

/-!
# The symmetries of the colours at a root of unity

At a `4r`-th root of unity at which `A² - A⁻²` and `r` are regular, a component threaded with a
multiple of the colour `r - 1` makes the bracket of a link in space zero. Hence the coloured
bracket of a diagram is, in the colour of each component, of period `2r` and odd about `-1`, and
so the colours `r - 1 + j` and `r - 1 - j` differ in sign only.

## Main results

* `Canon.Skein.SpaceBracket.spaceBracket_threadEach_colour_mul_eq_zero`
* `Canon.LinkDiagram.RepresentsFramed.evalAt_coloredBracket_periodic`
* `Canon.LinkDiagram.RepresentsFramed.evalAt_coloredBracket_reflect`
-/

noncomputable section

open Module Function
open scoped Manifold

namespace Canon

namespace Skein.SpaceBracket

open SkeinModule (threadEach)

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A Chebyshev polynomial of the first kind moves the colour up and down. -/
theorem chebyshevC_mul_S (k j : ℤ) :
    Polynomial.Chebyshev.C R k * Polynomial.Chebyshev.S R j =
      Polynomial.Chebyshev.S R (j + k) + Polynomial.Chebyshev.S R (j - k) := by
  induction k using Polynomial.Chebyshev.induct with
  | zero => simp [two_mul]
  | one =>
    rw [Polynomial.Chebyshev.C_one, Polynomial.Chebyshev.S_sub_one]
    ring
  | add_two n h1 h0 =>
    rw [Polynomial.Chebyshev.C_add_two, sub_mul, mul_assoc, h1, h0]
    have e1 := Polynomial.Chebyshev.S_add_two R (j + n)
    have e2 := Polynomial.Chebyshev.S_add_two R (j - (n + 2))
    rw [show j - ((n : ℤ) + 2) + 2 = j - n by ring,
      show j - ((n : ℤ) + 2) + 1 = j - (n + 1) by ring] at e2
    rw [show j + ((n : ℤ) + 2) = j + n + 2 by ring, show j + ((n : ℤ) + 1) = j + n + 1 by ring]
    linear_combination -e1 - e2
  | neg_add_one n h0 h1 =>
    rw [Polynomial.Chebyshev.C_sub_one, sub_mul, mul_assoc, h0, h1]
    have e1 := Polynomial.Chebyshev.S_add_two R (j + (-(n : ℤ) - 1))
    have e2 := Polynomial.Chebyshev.S_add_two R (j - (-(n : ℤ) + 1))
    rw [show j + (-(n : ℤ) - 1) + 2 = j + (-n + 1) by ring,
      show j + (-(n : ℤ) - 1) + 1 = j + -n by ring] at e1
    rw [show j - (-(n : ℤ) + 1) + 2 = j - (-n - 1) by ring,
      show j - (-(n : ℤ) + 1) + 1 = j - -n by ring] at e2
    linear_combination -e1 - e2

variable (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
  {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0)
include hreg hr hA hrr

/-- At a `4r`-th root of unity a link in space with a multiple of the colour `r - 1` on one of its
components has bracket zero. -/
theorem spaceBracket_threadEach_colour_mul_eq_zero
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (i : Fin L.numComponents)
    (P : Fin L.numComponents → Polynomial R) (Q : Polynomial R) :
    spaceBracket A (threadEach (standardOrientation 3) A L
      (update P i (Polynomial.Chebyshev.S R ((r : ℤ) - 1) * Q))) = 0 := by
  classical
  obtain ⟨f, hf, hprod⟩ := SkeinModule.exists_threadEach_eq_prod (o := standardOrientation 3)
    (R := R) (A := A) (L.isParallelCopies_parallel fun c => if c = i then 2 else 1)
  obtain ⟨a, b, hab, hfib⟩ := Finset.card_eq_two.1 ((hf i).trans (if_pos rfl))
  let Q' : Fin (L.parallel fun c => if c = i then 2 else 1).numComponents → Polynomial R :=
    update (update (fun x => P (f x)) b Q) a (Polynomial.Chebyshev.S R ((r : ℤ) - 1))
  have hfa : f a = i ∧ f b = i := by
    constructor
    · simpa using hfib.ge (Finset.mem_insert_self a {b})
    · simpa using hfib.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have key : (fun c => ∏ x ∈ Finset.univ.filter (fun x => f x = c), Q' x) =
      update P i (Polynomial.Chebyshev.S R ((r : ℤ) - 1) * Q) := by
    funext c
    rcases eq_or_ne c i with rfl | hc
    · rw [update_self, hfib, Finset.prod_pair hab]
      simp [Q', hab.symm]
    · rw [update_of_ne hc]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 ((hf c).trans (if_neg hc))
      have hfx : f x = c := by simpa using hx.ge (Finset.mem_singleton_self x)
      rw [hx, Finset.prod_singleton]
      have hxa : x ≠ a := fun h => hc (by rw [← hfx, h, hfa.1])
      have hxb : x ≠ b := fun h => hc (by rw [← hfx, h, hfa.2])
      simp [Q', hxa, hxb, hfx]
  rw [← key, ← hprod]
  exact spaceBracket_threadEach_colour_eq_zero hreg hr hA hrr _ a Q' (by simp [Q'])

/-- At a `4r`-th root of unity the colour of a component of a link in space may be moved by
`2r`. -/
theorem spaceBracket_threadEach_colour_add_two_mul
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (i : Fin L.numComponents)
    (P : Fin L.numComponents → Polynomial R) (m : ℤ) :
    spaceBracket A (threadEach (standardOrientation 3) A L
        (update P i (Polynomial.Chebyshev.S R (m + 2 * r)))) =
      spaceBracket A (threadEach (standardOrientation 3) A L
        (update P i (Polynomial.Chebyshev.S R m))) := by
  have e : Polynomial.Chebyshev.S R (m + 2 * r) = Polynomial.Chebyshev.S R m +
      Polynomial.Chebyshev.S R ((r : ℤ) - 1) * Polynomial.Chebyshev.C R (m + r + 1) := by
    rw [mul_comm (Polynomial.Chebyshev.S R ((r : ℤ) - 1)), chebyshevC_mul_S, show (r : ℤ) - 1 +
        (m + r + 1) = m + 2 * r by ring,
      show (r : ℤ) - 1 - (m + r + 1) = -m - 2 by ring, Polynomial.Chebyshev.S_neg_sub_two]
    ring
  rw [e, SkeinModule.threadEach_update_add, map_add,
    spaceBracket_threadEach_colour_mul_eq_zero hreg hr hA hrr, add_zero]

end Skein.SpaceBracket

namespace LinkDiagram.RepresentsFramed

open Skein.SpaceBracket Skein.WritheForm

variable {R : Type*} [CommRing R] {A : Rˣ} {D : LinkDiagram} {F : SpatialFramedLink}

/-- The coloured bracket in the colour of one component is the bracket of the link in space with
that component threaded with the colour. -/
theorem exists_evalAt_coloredBracket_update_eq (hD : D.RepresentsFramed F) (c : D.Component → ℤ)
    (x : D.Component) :
    ∃ (i : Fin F.toFramedLink.numComponents)
      (P : Fin F.toFramedLink.numComponents → Polynomial R), ∀ v : ℤ,
      evalAt A (D.coloredBracket (update c x v)) = spaceBracket A
        (SkeinModule.threadEach (standardOrientation 3) A F.toFramedLink
          (update P i (Polynomial.Chebyshev.S R v))) := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : D.Component ≃ Fin F.toFramedLink.numComponents,
      ∀ c : Fin F.toFramedLink.numComponents → ℤ, evalAt A (D.coloredBracket (c ∘ κ)) =
        threadValue A F.toFramedLink fun i => Polynomial.Chebyshev.S R (c i) :=
    let ⟨κ, _, h⟩ := hD.exists_evalAt_coloredBracket_eq A
    ⟨κ, h⟩
  refine ⟨κ x, fun i => Polynomial.Chebyshev.S R (c (κ.symm i)), fun v => ?_⟩
  refine (congrArg (fun c => evalAt A (D.coloredBracket c)) ?_).trans
    ((hκ fun i => update c x v (κ.symm i)).trans
      ((spaceBracket_threadEach A _ _).symm.trans (congrArg (fun P => spaceBracket A
        (SkeinModule.threadEach (standardOrientation 3) A F.toFramedLink P)) ?_)))
  · funext y; simp
  · funext i
    obtain ⟨y, rfl⟩ := κ.surjective i
    rcases eq_or_ne y x with rfl | hy
    · simp
    · simp [hy]

/-- The coloured bracket is odd in each colour about `-1`. -/
theorem evalAt_coloredBracket_reflect (hD : D.RepresentsFramed F) (c : D.Component → ℤ)
    (x : D.Component) :
    evalAt A (D.coloredBracket (update c x (-c x - 2))) = -evalAt A (D.coloredBracket c) := by
  obtain ⟨i, P, h⟩ := hD.exists_evalAt_coloredBracket_update_eq (A := A) c x
  conv_rhs => rw [← update_eq_self x c]
  rw [h, h, Polynomial.Chebyshev.S_neg_sub_two, eq_neg_iff_add_eq_zero, ← map_add,
    ← SkeinModule.threadEach_update_add, neg_add_cancel]
  have hz := SkeinModule.threadEach_update_add (o := standardOrientation 3) (A := A)
    F.toFramedLink P i 0 0
  rw [add_zero, right_eq_add] at hz
  rw [hz, map_zero]

variable (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
  {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0)
include hreg hr hA hrr

/-- At a `4r`-th root of unity the coloured bracket has period `2r` in the colour of each
component. -/
theorem evalAt_coloredBracket_periodic (hD : D.RepresentsFramed F) (c : D.Component → ℤ)
    (x : D.Component) :
    evalAt A (D.coloredBracket (update c x (c x + 2 * r))) = evalAt A (D.coloredBracket c) := by
  obtain ⟨i, P, h⟩ := hD.exists_evalAt_coloredBracket_update_eq (A := A) c x
  conv_rhs => rw [← update_eq_self x c]
  rw [h, h, spaceBracket_threadEach_colour_add_two_mul hreg hr hA hrr]

end LinkDiagram.RepresentsFramed

end Canon
