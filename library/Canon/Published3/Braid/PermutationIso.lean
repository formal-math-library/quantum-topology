import Canon.Hecke.JonesWenzl
import Canon.Lemmas.Anyon.MeasurementOnly.BraidMor
import Canon.Lemmas.Braid.Cable.Relations
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Positive permutation braids acting on tensor products

In a braided monoidal category a braid on `n` strands acts on the product of `n` objects. Every
permutation of the places is the permutation of one positive braid in which no two strands cross
twice, and so it acts by an isomorphism of tensor products, natural in the objects.

## Main definitions

* `Published3.PermutationIso.permIso π X`: the isomorphism from the product of the objects `X i`
  to the product of the permuted objects.
* `Published3.PermutationIso.permNatIso C π l`: the same as an isomorphism of functors of the
  objects.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published3.PermutationIso

/-- The positive permutation braid of `π` takes the entry in the place `i` to the place `π i`. -/
theorem comp_toPerm {α : Type w} {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Fin n → α) (i : Fin n) :
    (X ∘ π.symm) (Braid.BraidGroup.toPerm n (Hecke.positivePermBraid π) i) = X i := by
  simp [Braid.toPerm_positivePermBraid_eq]

/-- The inverse of the positive permutation braid of `π` takes the entries back. -/
theorem comp_toPerm_inv {α : Type w} {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Fin n → α)
    (i : Fin n) :
    X (Braid.BraidGroup.toPerm n (Hecke.positivePermBraid π)⁻¹ i) = (X ∘ π.symm) i := by
  simp [Braid.toPerm_positivePermBraid_eq]

/-- The isomorphism from `X 0 ⊗ ⋯ ⊗ X (n - 1)` to the product of the same objects in the order
that the permutation `π` gives them, by which the positive permutation braid of `π` acts: the
factor in the place `i` goes to the place `π i`, and two factors are braided, once, exactly when
`π` reverses their order.

Convention: the factors may be different objects of a braided category, the powers of one object being the source's case; the braid generator of the places `j`, `j + 1` acts by the braiding of these two factors, not by its inverse; products are bracketed to the right and end in the unit object.

See more: andruskiewitsch-schneider-pointed-hopf p.21
See more: egno-tensor-categories p.215 -/
noncomputable def permIso {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Fin n → C) :
    Anyon.chargeObj X ≅ Anyon.chargeObj (X ∘ π.symm) where
  hom := Anyon.braidMor (Hecke.positivePermBraid π) X (X ∘ π.symm) (comp_toPerm π X)
  inv := Anyon.braidMor (Hecke.positivePermBraid π)⁻¹ (X ∘ π.symm) X (comp_toPerm_inv π X)
  hom_inv_id := Anyon.braidMor_comp_inv _ _ _ _ _
  inv_hom_id := Anyon.braidMor_inv_comp _ _ _ _ _

/-- The functor that sends a family of objects `X`, indexed by labels, to the tensor product
`X (l 0) ⊗ ⋯ ⊗ X (l (n - 1))` along a sequence `l` of labels: the product, taken pointwise, of the
functors that read off one object. -/
abbrev tensorFunctor (C : Type u) [Category.{v} C] [MonoidalCategory C] {ι : Type w} {n : ℕ}
    (l : Fin n → ι) : (ι → C) ⥤ C :=
  Anyon.chargeObj fun i => Pi.eval (fun _ => C) (l i)

/-- The natural isomorphism from the functor `X ↦ X (l 0) ⊗ ⋯ ⊗ X (l (n - 1))` of families of
objects to the functor of the permuted sequence of labels, by which the positive permutation braid
of `π` acts.

See more: andruskiewitsch-schneider-pointed-hopf p.21
See more: egno-tensor-categories p.215 -/
noncomputable def permNatIso (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {ι : Type w} {n : ℕ} (π : Equiv.Perm (Fin n)) (l : Fin n → ι) :
    tensorFunctor C l ≅ tensorFunctor C (l ∘ π.symm) :=
  permIso π fun i => Pi.eval (fun _ => C) (l i)

end Published3.PermutationIso
