import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Real.Basic

/-!
# Čech cochains of differential forms

Let `U i` be the members of a cover of a manifold `M`. A Čech cochain of degree `p` with values in
the differential forms is a family of forms `ω (i₀, …, iₚ)` on the intersections of `p + 1` members.
A differential form assigns to each point `x` an alternating form on the tangent space, so a vector
of a vector space `F x`, and this is all that is used here.

## Main definitions

* `Published2.CechDeRham.differential ω`: the Čech differential of a cochain.
* `Published2.CechDeRham.IsCocycle U ω`: the cochain `ω` is a cocycle for the cover `U`.
* `Published2.CechDeRham.homotopy ρ ω`: the homotopy operator of a partition of unity.
-/

noncomputable section

namespace Published2.CechDeRham

variable {M ι : Type*} {F : M → Type*} [∀ x, AddCommGroup (F x)] {p : ℕ}

/-- The **Čech differential** of a cochain `ω` of differential forms on a cover: its form for the
indices `(i₀, …, iₚ₊₁)` is the alternating sum of the forms of `ω` for these indices without one
of them.

See more: standard textbooks
Convention: forms are families of vectors of vector spaces `F x`, for the points `x`, and may be sections of any bundle; the form of a cochain for `(i₀, …, iₚ)` is given at all points, but only its values on the intersection of the members of the cover with these indices count. -/
def differential (ω : (Fin (p + 1) → ι) → (x : M) → F x) (i : Fin (p + 2) → ι) (x : M) : F x :=
  ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • ω (fun j => i (k.succAbove j)) x

/-- A cochain of differential forms on a cover `U` is a **cocycle** if its differential vanishes: on
the intersection of any `p + 2` members of the cover the alternating sum of its forms for all but
one of the indices is zero.

See more: standard textbooks
Convention: all families of indices are taken, also with repetitions and in any order. -/
def IsCocycle (U : ι → Set M) (ω : (Fin (p + 1) → ι) → (x : M) → F x) : Prop :=
  ∀ (i : Fin (p + 2) → ι) (x : M), (∀ j, x ∈ U (i j)) → differential ω i x = 0

/-- The **homotopy operator** of the Čech complex of differential forms, for a partition of unity
`ρ` with the same indices as the cover: the form for the indices `(i₀, …, iₚ)` is the sum over all
indices `a` of the forms `ρₐ ω (a, i₀, …, iₚ)`. For a partition of unity subordinate to the cover
each of these, which is defined where the member of the cover with index `a` meets the intersection,
is extended by zero to the whole intersection.

See more: standard textbooks
Convention: the operator is written for any family of functions `ρ`; the sum is finite at each point for a partition of unity, and an infinite sum is read as zero. -/
def homotopy [∀ x, Module ℝ (F x)] (ρ : ι → M → ℝ) (ω : (Fin (p + 2) → ι) → (x : M) → F x)
    (i : Fin (p + 1) → ι) (x : M) : F x :=
  ∑ᶠ a, ρ a x • ω (Fin.cons a i) x

end Published2.CechDeRham

end
