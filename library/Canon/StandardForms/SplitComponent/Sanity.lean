/-
Tests of split components.
-/
import Canon.StandardForms.SplitAlong.Sanity
import Canon.StandardForms.SplitComponent

/-!
# Tests for split components

A non-split link is its own split component; the circles of the trivial link are split
components; the Hopf link inside its union with a distant circle is one, while the whole union,
either circle of the Hopf link and the empty sublink are none.
-/

namespace StandardForms

open scoped Manifold
open Knot

namespace SplitComponentSanity

variable {n : ℕ}

/-- A non-split link with components is its own split component. -/
theorem isSplitComponent_refl (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n)
    (h : ¬L.IsSplitLink) : IsSplitComponent L (Function.Embedding.refl _) :=
  ⟨hn, fun hs => h hs, fun _ => ⟨0, hn⟩, ⟨0, hn⟩, SplitAlongSanity.isSplitAlong_const L _,
    by ext x; simp⟩

/-- Nothing but the whole of a non-split link is a split component. -/
theorem range_eq_univ_of_isSplitComponent {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : ¬L.IsSplitLink) {f : Fin m ↪ Fin n} (hf : IsSplitComponent L f) :
    Set.range f = Set.univ := by
  obtain ⟨hm, -, c, a, hc, hr⟩ := hf
  refine Set.eq_univ_of_forall fun x => ?_
  rw [hr]
  have h0 : c (f ⟨0, hm⟩) = a := (Set.ext_iff.1 hr _).1 ⟨_, rfl⟩
  by_contra hx
  exact h (SplitAlongSanity.isSplitLink_of_isSplitAlong hc (i := f ⟨0, hm⟩) (j := x)
    fun e => hx (e.symm.trans h0))

/-- Example: the circles of the trivial link are its split components. -/
theorem isSplitComponent_unlink (i : Fin n) :
    IsSplitComponent (unlink n) ⟨fun _ : Fin 1 => i, fun _ _ _ => Subsingleton.elim _ _⟩ :=
  ⟨Nat.one_pos, SplitLinkSanity.not_isSplitLink_of_le_one _ le_rfl, id, i,
    SplitAlongSanity.isSplitAlong_unlink n, Set.range_const⟩

/-- Example: the Hopf link is a split component of its union with a distant circle. -/
theorem isSplitComponent_hopfWithCircle :
    IsSplitComponent hopfWithCircle (Fin.castLEEmb (by norm_num : 2 ≤ 3)) := by
  refine ⟨two_pos, by rw [hopfWithCircle_sublink]; exact SplitLinkSanity.not_isSplitLink_hopfLink,
    fun x => if (x : ℕ) < 2 then 0 else 1, 0, ?_, ?_⟩
  · have h := SplitAlongSanity.isSplitAlong_comp (fun b : Bool => if b then (1 : Fin 3) else 0)
      (by decide) SplitAlongSanity.isSplitAlong_hopfWithCircle
    convert h using 1
    funext x
    revert x
    decide
  · ext x
    fin_cases x <;> simp [Fin.ext_iff]

/-- Non-example: the whole of a split link is no split component. -/
theorem not_isSplitComponent_refl_hopfWithCircle :
    ¬IsSplitComponent hopfWithCircle (Function.Embedding.refl _) := fun h =>
  h.2.1 SplitLinkSanity.isSplitLink_hopfWithCircle

/-- Non-example: a single circle of the Hopf link is no split component of the Hopf link. -/
theorem not_isSplitComponent_hopfLink :
    ¬IsSplitComponent hopfLink (Fin.castLEEmb (by norm_num : 1 ≤ 2)) := fun h => by
  have hu := range_eq_univ_of_isSplitComponent SplitLinkSanity.not_isSplitLink_hopfLink h
  obtain ⟨x, hx⟩ := (Set.ext_iff.1 hu 1).2 trivial
  fin_cases x
  exact absurd hx (by decide)

/-- Non-example: the empty sublink is no split component. -/
theorem not_isSplitComponent_empty (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (f : Fin 0 ↪ Fin n) : ¬IsSplitComponent L f := fun h => absurd h.1 (lt_irrefl 0)

end SplitComponentSanity

end StandardForms
