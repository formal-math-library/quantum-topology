/-
Tests for the writhe of an oriented framed link.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.SelfWritheSum
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Published2.FramedLinkWrithe

/-!
# Tests for the writhe of an oriented framed link

* The Hopf link with framings `a` and `b` has the writhe `a + b - 2`, and `a + b + 2` if one of its
  two components is reversed.
* The writhe of a trivial link is the sum of its framings.
* The writhe is the sum of the framings and of twice the linking numbers of the pairs of components.
* For the framings given by a plane diagram of the link, the writhe is the writhe of the diagram.
* Reversing components of the link is the same as changing their signs in the orientation; reversing
  all of them does not change the writhe.
-/

namespace Published2.FramedLink.WritheSanity

open scoped Manifold
open Metric Knot

variable {n : ℕ}

/-- The writhe as the sum of the framings and of the linking numbers of the ordered pairs of
different components. -/
theorem writhe_eq_sum_add_sum (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (σ : Fin n → ℤˣ) :
    writhe L σ = ∑ i, L.framing i + ∑ i, ∑ j, σ i * σ j * L.toLink.sphereLinkingNumber i j := by
  rw [writhe, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (j : Fin n) : σ i * σ j * L.toLink.linkingMatrix L.framing i j =
      (if i = j then L.framing i else 0) + σ i * σ j * L.toLink.sphereLinkingNumber i j := by
    by_cases hij : i = j
    · subst hij
      rw [Link.linkingMatrix_apply_self, Link.sphereLinkingNumber_self, if_pos rfl, mul_zero,
        add_zero, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
    · rw [Link.linkingMatrix_apply_of_ne _ _ hij, if_neg hij, zero_add]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The formula of the source: the writhe of a link with its own orientation is the sum of the
framings and of twice the total linking number. -/
theorem writhe_toSphere (L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    writhe L.toSphere 1 = ∑ i, L.framing i + 2 * L.toLink.totalLinkingNumber := by
  have h : ∑ i, ∑ j, L.toLink.linkingNumber i j = 2 * L.toLink.totalLinkingNumber := by
    have h1 (i j : Fin n) : L.toLink.linkingNumber i j =
        (if i < j then L.toLink.linkingNumber i j else 0) +
          if j < i then L.toLink.linkingNumber j i else 0 := by
      rcases lt_trichotomy i j with hij | rfl | hij
      · rw [if_pos hij, if_neg hij.asymm, add_zero]
      · simp
      · rw [if_neg hij.asymm, if_pos hij, zero_add, Link.linkingNumber_symm]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => if j < i then L.toLink.linkingNumber j i else 0), ← two_mul]
    rfl
  rw [writhe_eq_sum_add_sum, ← h]
  simp [IntFramedLink.toSphere]

/-- If the framing of every component is read off a plane diagram of the link, as the signed number
of the self-crossings of the component, then the writhe is the writhe of the diagram. -/
theorem writhe_eq_writhe_diagram {D : Diagram.PlaneDiagram n}
    {L : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L.toLink)
    (hL : ∀ i, L.framing i = ∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D i t = p ∧
      ¬ Diagram.SameParam i i s t}, D.localWrithe p) :
    writhe L.toSphere 1 = D.writhe := by
  rw [writhe_toSphere, hD.writhe_eq_sum_self_add]
  simp only [hL]

/-- The Hopf link with the framings `a` and `b`: its components have the linking number `-1`. -/
theorem writhe_hopfLink (a b : ℤ) : writhe ⟨hopfLink.toSphere, ![a, b]⟩ 1 = a + b - 2 := by
  rw [writhe_eq_sum_add_sum]
  simp [Fin.sum_univ_two, Link.linkingNumber_hopfLink, sub_eq_add_neg]

/-- The Hopf link with one component reversed. -/
theorem writhe_hopfLink_reversed (a b : ℤ) :
    writhe ⟨hopfLink.toSphere, ![a, b]⟩ ![1, -1] = a + b + 2 := by
  rw [writhe_eq_sum_add_sum]
  simp [Fin.sum_univ_two, Link.linkingNumber_hopfLink]

/-- The writhe of a trivial link is the sum of its framings. -/
theorem writhe_unlink (f : Fin n → ℤ) (σ : Fin n → ℤˣ) :
    writhe ⟨(unlink n).toSphere, f⟩ σ = ∑ i, f i := by
  rw [writhe_eq_sum_add_sum]
  simp [Link.linkingNumber_unlink]

/-- Reversing the `i`-th component of the link for every `i` with `ε i = true` has the effect of
changing the signs of these components in the orientation. -/
theorem writhe_reorient (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (ε : Fin n → Bool) (σ : Fin n → ℤˣ) :
    writhe ⟨L.toLink.reorient ε, L.framing⟩ σ = writhe L fun i => (bif ε i then -1 else 1) * σ i := by
  rw [writhe_eq_sum_add_sum, writhe_eq_sum_add_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [Link.sphereLinkingNumber_reorient]
  cases ε i <;> cases ε j <;> simp

/-- Reversing all components does not change the writhe. -/
theorem writhe_neg (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (σ : Fin n → ℤˣ) : writhe L (-σ) = writhe L σ := by
  simp [writhe]

end Published2.FramedLink.WritheSanity
