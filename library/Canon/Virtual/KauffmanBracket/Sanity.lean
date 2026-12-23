/-
Tests of the three-variable bracket of virtual link diagrams.
-/
import Canon.LinkPoly.KauffmanBracket
import Canon.Virtual.KauffmanBracket
import Canon.Virtual.LinkDiagram.Sanity

/-!
# Tests of the three-variable bracket

* Circles without crossings: `d ^ (k - 1)`; the empty diagram: `d⁻¹`.
* A classical curl: `A d + B` or `A + B d`.
* The virtual Hopf link: `A + B`.
* The example on the torus: `A² d + 2 A B + B² d`.
* The coefficients add up to the number of states.
-/

namespace Virtual.LinkDiagram

namespace KauffmanBracketSanity

open Diagram Diagram.BasicTest Sanity AddMonoidAlgebra

/-- A bracket of a diagram without classical crossings has one term. -/
theorem bracketABd_of_isEmpty (D : LinkDiagram) [IsEmpty D.ClassicalCrossing] :
    D.bracketABd = single ((0, 0), (D.numCircles (fun _ => false) : ℤ) - 1) 1 := by
  unfold bracketABd
  rw [Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  congr 5
  exact Subsingleton.elim _ _

/-- The diagram of `k` circles without crossings has the bracket `d ^ (k - 1)`. -/
theorem bracketABd_circles (k : ℕ) :
    (classical (circles k)).bracketABd = single ((0, 0), (k : ℤ) - 1) 1 := by
  have : IsEmpty (classical (circles k)).ClassicalCrossing := ⟨fun c => (c.1 : Fin 0).elim0⟩
  rw [bracketABd_of_isEmpty, Sanity.numCircles_circles]

/-- One circle has the bracket `1`. -/
theorem bracketABd_circle : (classical (circles 1)).bracketABd = 1 := by
  rw [bracketABd_circles, AddMonoidAlgebra.one_def]
  rfl

/-- The empty diagram has the bracket `d⁻¹`. -/
theorem bracketABd_empty : (classical (circles 0)).bracketABd = single ((0, 0), -1) 1 := by
  rw [bracketABd_circles]
  simp

/-- A virtual curl has the bracket `1`: it has no choice of smoothing. -/
theorem bracketABd_virtualCurl : virtualCurl.bracketABd = single ((0, 0), 0) 1 := by
  have : IsEmpty virtualCurl.ClassicalCrossing := ⟨fun c => by simpa [virtualCurl] using c.2⟩
  rw [bracketABd_of_isEmpty, numCircles_virtualCurl]
  simp

/-- The sum over the states of a diagram as a sum over a list of them. -/
theorem bracketABd_eq_sum (D : LinkDiagram) (S : Finset D.State) (h : S = Finset.univ) :
    D.bracketABd = ∑ s ∈ S, single (((Finset.univ.filter fun c => s c = false).card,
        (Finset.univ.filter fun c => s c = true).card), (D.numCircles s : ℤ) - 1) (1 : ℤ) := by
  subst h
  rfl

/-- On a curl whose strand through the darts `1`, `3` is over, the `A`-smoothing gives two
curves: the bracket is `A d + B`. -/
theorem bracketABd_curl_true :
    (classical (curl true)).bracketABd = single ((1, 0), 1) 1 + single ((0, 1), 0) 1 := by
  have h : ({fun _ => false, fun _ => true} : Finset (classical (curl true)).State) =
      Finset.univ := by decide +kernel
  rw [bracketABd_eq_sum _ _ h, Finset.sum_pair (by decide +kernel)]
  rw [show (classical (curl true)).numCircles (fun _ => false) = 2 by decide +kernel,
    show (classical (curl true)).numCircles (fun _ => true) = 1 by decide +kernel]
  have hc : Fintype.card (classical (curl true)).ClassicalCrossing = 1 := by decide +kernel
  simp [Finset.filter_true_of_mem, hc]

/-- With the other strand over the bracket is `A + B d`. -/
theorem bracketABd_curl_false :
    (classical (curl false)).bracketABd = single ((1, 0), 0) 1 + single ((0, 1), 1) 1 := by
  have h : ({fun _ => false, fun _ => true} : Finset (classical (curl false)).State) =
      Finset.univ := by decide +kernel
  rw [bracketABd_eq_sum _ _ h, Finset.sum_pair (by decide +kernel)]
  rw [show (classical (curl false)).numCircles (fun _ => false) = 1 by decide +kernel,
    show (classical (curl false)).numCircles (fun _ => true) = 2 by decide +kernel]
  have hc : Fintype.card (classical (curl false)).ClassicalCrossing = 1 := by decide +kernel
  simp [Finset.filter_true_of_mem, hc]

/-- The virtual Hopf link has the bracket `A + B`. -/
theorem bracketABd_virtualHopf :
    virtualHopf.bracketABd = single ((1, 0), 0) 1 + single ((0, 1), 0) 1 := by
  have h : ({fun _ => false, fun _ => true} : Finset virtualHopf.State) = Finset.univ := by
    decide +kernel
  rw [bracketABd_eq_sum _ _ h, Finset.sum_pair (by decide +kernel)]
  rw [numCircles_virtualHopf, numCircles_virtualHopf]
  have hc : (Finset.univ : Finset virtualHopf.ClassicalCrossing).card = 1 := by decide +kernel
  simp [Finset.filter_true_of_mem, hc]

/-- The four terms of the bracket of the example on the torus. -/
theorem bracketABd_torus :
    torusDiagram.bracketABd = single ((2, 0), 1) 1 + single ((1, 1), 0) 2 +
      single ((0, 2), 1) 1 := by
  have h : ({fun _ => false, fun c => decide (c.1.val = 0), fun c => decide (c.1.val = 1),
      fun _ => true} : Finset torusDiagram.State) = Finset.univ := by decide +kernel
  rw [bracketABd_eq_sum _ _ h]
  have e : ∀ s : torusDiagram.State,
      (((Finset.univ.filter fun c => s c = false).card,
        (Finset.univ.filter fun c => s c = true).card), (torusDiagram.numCircles s : ℤ) - 1) =
      if s ⟨(0 : Fin 4), rfl⟩ then (if s ⟨(1 : Fin 4), rfl⟩ then ((0, 2), 1) else ((1, 1), 0))
        else if s ⟨(1 : Fin 4), rfl⟩ then ((1, 1), 0) else ((2, 0), 1) := by
    decide +kernel
  simp only [e]
  rw [Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_pair (by decide +kernel)]
  simp
  rw [show (2 : ℤ) = 1 + 1 by norm_num, single_add]
  abel

/-- Every term has as many powers of `A` and `B` together as there are classical crossings. -/
theorem degree_eq (D : LinkDiagram) (e : (ℕ × ℕ) × ℤ) (he : D.bracketABd.coeff e ≠ 0) :
    e.1.1 + e.1.2 = Fintype.card D.ClassicalCrossing := by
  classical
  unfold bracketABd at he
  rw [coeff_sum, Finsupp.finsetSum_apply] at he
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [coeff_single, Finsupp.single_apply, ne_eq, ite_eq_right_iff, not_forall] at hs
  obtain ⟨rfl, -⟩ := hs
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun c => s c = false
  simpa using this

/-- Without virtual crossings, at `B = A⁻¹` and `d = -A ^ 2 - A ^ (-2)` the bracket times `d` is
the Kauffman bracket of the code. -/
theorem eval_classical {K : Type*} [Field K] (D : PD) (A : Kˣ)
    (hd : -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 ≠ 0) :
    ((classical D).bracketABd.coeff.sum fun e m => (m : K) * ((A : K) ^ e.1.1 *
          ((A⁻¹ : Kˣ) : K) ^ e.1.2 * (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ e.2)) *
        (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) = LinkPoly.bracketAt A D := by
  classical
  unfold bracketABd LinkPoly.bracketAt
  rw [coeff_sum, ← Finsupp.sum_finset_sum_index (by simp) (by intros; push_cast; ring),
    Finset.sum_mul]
  refine Fintype.sum_equiv (stateEquiv D) _ _ fun s => ?_
  rw [coeff_single, Finsupp.sum_single_index (by simp), numCircles_classical, Int.cast_one,
    one_mul, mul_assoc, zpow_sub_one₀ hd, inv_mul_cancel_right₀ hd, zpow_natCast]
  have h : ∀ b : Bool, (Finset.univ.filter fun c => s c = b).card =
      (Finset.univ.filter fun c => stateEquiv D s c = b).card := fun b =>
    Finset.card_equiv (Equiv.subtypeUnivEquiv fun c => rfl) fun c => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  simp only [h]

end KauffmanBracketSanity

end Virtual.LinkDiagram
