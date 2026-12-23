import Canon.Lemmas.ChordDiagram.Horizontal

/-!
# The antipode of the algebra of horizontal chord diagrams

The algebra `A_h(n)` of horizontal chord diagrams on `n` strands is a Hopf algebra in which every
diagram with a single chord is primitive: it is the enveloping algebra of the Drinfeld–Kohno Lie
algebra.  Its antipode turns a diagram upside down and changes its sign once for every chord.  It
respects the number of chords, so it extends to the series of diagrams.

## Main definitions

* `Published2.HorizontalAntipode.antipode k n`: the antipode of `A_h(n)`.
* `Published2.HorizontalAntipode.antipodeSeries k n`: its extension to the graded completion.
-/

open ChordDiagram HorizontalAlgebra

namespace Published2.HorizontalAntipode

variable (k : Type*) [CommRing k] (n : ℕ)

/-- The **antipode** `S` of the algebra `A_h(n)` of horizontal chord diagrams on `n` strands: the
linear map with `S 1 = 1` and `S (x y) = S y S x` that takes every diagram with a single chord to
its negative.  So a diagram with `d` chords goes to `(-1) ^ d` times the diagram with the same
chords in the opposite order.

See more: cdm-vassiliev-book p.481
See more: cdm-vassiliev-book p.161 -/
noncomputable def antipode : HorizontalAlgebra k n →ₗ[k] HorizontalAlgebra k n :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
    (lift (fun c => MulOpposite.op (-ι k c))
      (fun i j l hij hil hjl => MulOpposite.unop_injective <| by
        simp only [MulOpposite.unop_mul, MulOpposite.unop_add, MulOpposite.unop_op, ← neg_add,
          neg_mul_neg, ι_mul_add i j l hij hil hjl])
      (fun i j l m hij hlm hil him hjl hjm => MulOpposite.unop_injective <| by
        simp only [MulOpposite.unop_mul, MulOpposite.unop_op, neg_mul_neg,
          ι_mul_ι_of_disjoint i j l m hij hlm hil him hjl hjm])).toLinearMap

/-- The antipode keeps the number of chords. -/
theorem antipode_mem_gradedPart (d : ℕ) :
    ∀ x ∈ gradedPart k n d, antipode k n x ∈ gradedPart k n d := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => exact (map_zero (antipode k n)).symm ▸ zero_mem _
  | add x y _ _ hx hy => exact (map_add (antipode k n) x y).symm ▸ add_mem hx hy
  | smul r x _ hx => exact (map_smul (antipode k n) r x).symm ▸ Submodule.smul_mem _ r hx
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simpa [antipode, ofWord] using SetLike.GradedOne.one_mem (A := gradedPart k n)
    | cons c w ih =>
      have hc : antipode k n (ι k c) ∈ gradedPart k n 1 := by
        simpa [antipode] using ι_mem_gradedPart_one c
      have h : antipode k n (ofWord k (c :: w)) =
          antipode k n (ofWord k w) * antipode k n (ι k c) := by
        simp [antipode, ofWord]
      exact h ▸ SetLike.mul_mem_graded ih hc

/-- The **antipode on series** of horizontal chord diagrams, the elements of the graded completion
of `A_h(n)`: the antipode is applied to the term of every degree.

See more: cdm-vassiliev-book p.478
See more: cdm-vassiliev-book p.481 -/
noncomputable def antipodeSeries :
    GradedCompletion (gradedPart k n) →ₗ[k] GradedCompletion (gradedPart k n) :=
  GradedCompletion.mapL (antipode k n) (antipode_mem_gradedPart k n)

end Published2.HorizontalAntipode
