import Canon.TensorCat.PointedBraided.Statements
import Canon.Lemmas.TensorCat.PointedBraided.PreMetricGroupExists

/-!
# Non-degeneracy of a pointed braided fusion category and of its quadratic form

* `TensorCat.hasTrivialMugerCenter_iff_polarNondegenerate_proved`.
-/

universe w v u x

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A pointed braided fusion category has trivial Müger centre exactly when the quadratic form
of its pre-metric group is non-degenerate, that is, when the polar form is an isomorphism onto
the characters.

Route: the published proof reads non-degeneracy off the classification as `C(G, q)` and the
S-matrix `b` of that model, which comes from the balancing of its twist `θ = q`. Here the double
braiding of two simple objects is computed directly as the polar of the self-braiding scalars
(`IsGroupOfSimples.doubleBraiding_eq_polar`, from `braiding_tensor_self_of_smul`), which also
gives the quadratic form (`exists_preMetricGroup_of_isPointed`); transparency is tested on simple
objects (`IsGroupOfSimples.hasTrivialMugerCenter_iff_polarNondegenerate`,
`hasTrivialMugerCenter_iff_forall_simple`); injectivity onto the characters gives bijectivity by
independence of characters (`QuadraticMap.polarNondegenerate_iff_bijective_units`). No spherical
structure, twist or classification is used, nor that the characteristic is zero. -/
theorem hasTrivialMugerCenter_iff_polarNondegenerate_proved (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] (hC : IsFusion k C) (hp : IsPointed C) :
    (∃ P : PreMetricGroup.{0} kˣ, IsPreMetricGroupOf k C P) ∧
      ∀ P : PreMetricGroup.{x} kˣ, IsPreMetricGroupOf k C P →
        (HasTrivialMugerCenter C ↔ P.form.PolarNondegenerate) ∧
          (P.form.PolarNondegenerate ↔ Function.Bijective P.form.polarBilin) := by
  refine ⟨exists_preMetricGroup_of_isPointed.{0} k C hp, fun P hP => ?_⟩
  obtain ⟨f, hf, hq⟩ := hP
  exact ⟨hf.hasTrivialMugerCenter_iff_polarNondegenerate P.form
      fun g => hq g (f g) ⟨Iso.refl _⟩,
    QuadraticMap.polarNondegenerate_iff_bijective_units P.form⟩

end TensorCat
