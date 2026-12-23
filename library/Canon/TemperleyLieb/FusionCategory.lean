/-
The Temperley–Lieb fusion categories: the idempotent completion of the Temperley–Lieb category
with finite direct sums added, divided by its negligible morphisms.
-/
import Canon.TemperleyLieb.Fusion
import Canon.TensorCat.QuotientMonoidal
import Canon.Lemmas.TemperleyLieb.EnvelopeNegligible

/-!
# The Temperley–Lieb fusion categories

Let `A` be a complex number and `d = -A² - A⁻²`. The Temperley–Lieb category `TL(d)` has the
natural numbers as objects and the linear combinations of planar diagrams as morphisms, a closed
loop counting as `d`. Its idempotent completion has the pairs `(n, e)` of an object and an
idempotent endomorphism as objects; adding direct sums gives the category of finite families of
such pairs and matrices of morphisms. The trace of an endomorphism of a family is the sum of the
Markov traces of its diagonal entries, and a morphism `f` is negligible when the trace of `f g`
vanishes for every `g` in the opposite direction. The quotient by the negligible morphisms is the
Temperley–Lieb fusion category of `A`.

* `TemperleyLiebB.fusionCat A`: the category, as a linear monoidal category.
* `TemperleyLiebB.fusionCat.loopValue A`: the loop value `d`.
* `TemperleyLiebB.fusionCat.negligible`: the tensor ideal of negligible morphisms.
-/

namespace TemperleyLiebB

open CategoryTheory MonoidalCategory

universe u

/-- The loop value `d = -A² - A⁻²` of the Temperley–Lieb category attached to the complex number
`A`. -/
noncomputable def fusionCat.loopValue (A : ℂ) : ℂ :=
  -A ^ 2 - (A ^ 2)⁻¹

/-- The tensor ideal of negligible morphisms of the idempotent completion of the Temperley–Lieb
category with finite direct sums added. The objects of that category are the finite families of
pairs `(n, e)` of a natural number and an idempotent endomorphism of `n`, and a morphism from a
family `M` to a family `N` is a matrix `F` of morphisms. It is negligible when, for every matrix
`G` from `N` to `M`, the trace of `F ≫ G` vanishes: the sum of the Markov traces of the diagonal
entries of `F ≫ G`. -/
noncomputable def fusionCat.negligible (k : Type u) [Field k] (δ : k) :
    CategoryTheory.TensorIdeal k (Mat_ (Idempotents.Karoubi (TLCat k δ))) where
  hom M N :=
    { carrier := {F | ∀ G : N ⟶ M, ∑ i, markovTrace k δ (M.X i).X ((F ≫ G) i i).f = 0}
      add_mem' := fun {F F'} hF hF' =>
        (forall_sum_markovTrace_comp_eq_zero_iff (F + F')).mpr fun i j =>
          ((forall_sum_markovTrace_comp_eq_zero_iff F).mp hF i j).add
            ((forall_sum_markovTrace_comp_eq_zero_iff F').mp hF' i j)
      zero_mem' := (forall_sum_markovTrace_comp_eq_zero_iff 0).mpr fun _ _ => isNegligible_zero
      smul_mem' := fun c {F} hF =>
        (forall_sum_markovTrace_comp_eq_zero_iff (c • F)).mpr fun i j =>
          ((forall_sum_markovTrace_comp_eq_zero_iff F).mp hF i j).smul c }
  comp_mem {_ _ _ α} hα β γ :=
    ⟨(forall_sum_markovTrace_comp_eq_zero_iff (γ ≫ α)).mpr
        (isNegligible_comp_apply_left ((forall_sum_markovTrace_comp_eq_zero_iff α).mp hα) γ),
      (forall_sum_markovTrace_comp_eq_zero_iff (α ≫ β)).mpr
        (isNegligible_comp_apply_right ((forall_sum_markovTrace_comp_eq_zero_iff α).mp hα) β)⟩
  tensor_mem {_ _ _ _ α} hα β :=
    ⟨(forall_sum_markovTrace_comp_eq_zero_iff (α ⊗ₘ β)).mpr
        (isNegligible_tensorHom_apply_right
          ((forall_sum_markovTrace_comp_eq_zero_iff α).mp hα) β),
      (forall_sum_markovTrace_comp_eq_zero_iff (β ⊗ₘ α)).mpr
        (isNegligible_tensorHom_apply_left
          ((forall_sum_markovTrace_comp_eq_zero_iff α).mp hα) β)⟩

/-- The Temperley–Lieb fusion category attached to a complex number `A`, as a linear monoidal
category over the complex numbers. Put `d = -A² - A⁻²`. Take the Temperley–Lieb category `TL(d)`:
its objects are the natural numbers, its morphisms from `n` to `m` are the complex linear
combinations of planar diagrams joining `n` bottom points and `m` top points in pairs without
crossings, composition stacks diagrams and replaces every closed loop by `d`, and the tensor
product places diagrams side by side. Pass to its idempotent completion, add finite direct sums,
and divide by the tensor ideal of negligible morphisms, those `f` for which the trace of `f g`
vanishes for every `g` in the opposite direction. Composition, sums, scalar multiples and tensor
products are computed on representatives.

When `A ^ 4` is a primitive root of unity of order `r ≥ 3` this is a semisimple category with
the `r - 1` simple objects `V_0, …, V_{r-2}`, the images of the Jones–Wenzl idempotents, and
`V_a ⊗ V_b` is the direct sum of the `V_c` for `c = |a - b|, |a - b| + 2, …` up to
`min (a + b, 2 (r - 2) - a - b)`.

See more: standard textbooks
Convention: every complex number `A` is allowed, the source's case being `A ^ 4` a primitive root of unity of order `r ≥ 3`, and `A = 0` gives the loop value `0`; the integer `r` is not a parameter, being the order of `A ^ 4`; duals and the pivotal structure are not part of the data. -/
noncomputable def fusionCat (A : ℂ) : LinearMonoidalCat.{0, 0, 1} ℂ :=
  (fusionCat.negligible ℂ (fusionCat.loopValue A)).Quotient

end TemperleyLiebB
