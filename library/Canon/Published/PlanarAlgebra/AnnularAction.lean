import Canon.PlanarAlgebra.Shaded.Subfactor

/-!
# Annular tangles acting on a planar algebra, and the standard inclusions

A planar tangle with exactly one input disc is an annular tangle. It acts on a planar algebra by a
linear map from the space of its input disc to the space of its output disc. The annular tangle in
which all strands of the input disc go straight to the output disc, with one more through strand on
their right, gives the standard inclusion of the space of `n` strands in the space of `n + 1`
strands.

## Main definitions

* `Published.PlanarAlgebra.annularAction h T`: the linear map of the annular tangle `T`.
* `Published.PlanarAlgebra.inclusion h s n`: the inclusion of `P (s, n)` in `P (s, n + 1)`.
-/

open ShadedPlanar

namespace Published.PlanarAlgebra

variable {P : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)] {O : Operations P}

/-- The linear map by which an **annular tangle** acts on a shaded planar algebra. The tangle `T`
has exactly one input disc, of colour `c`, and an output disc of colour `d`; an element of the space
`P c` is put into the input disc, and the result is read in the space `P d`.

See more: jones-morrison-snyder-index-5 p.15
See more: jones-planar-algebras-i p.6 -/
def annularAction (h : IsPlanarAlgebra O) {c d : Colour} (T : Picture (fun _ : Unit => c) d) :
    P c →ₗ[ℂ] P d where
  toFun x := O.act T fun _ => x
  map_add' x y := by
    obtain ⟨f, hf⟩ := h.multilinear T
    have hu : ∀ z : P c, (fun _ : Unit => z) = Function.update (fun _ : Unit => (0 : P c)) () z :=
      fun z => funext fun _ => rfl
    simp only [← hf]
    rw [hu (x + y), f.map_update_add, ← hu, ← hu]
  map_smul' a x := by
    obtain ⟨f, hf⟩ := h.multilinear T
    have hu : ∀ z : P c, (fun _ : Unit => z) = Function.update (fun _ : Unit => (0 : P c)) () z :=
      fun z => funext fun _ => rfl
    simp only [← hf]
    rw [hu (a • x), f.map_update_smul, ← hu, RingHom.id_apply]

/-- The **standard inclusion** of the space `P (s, n)` of a shaded planar algebra in the space
`P (s, n + 1)`: one more through strand is added on the right. It is the linear map of the annular
tangle with one straight strand to the right of its input disc.

See more: amp-classification-subfactors-index p.4
See more: banica-principles-operator-algebras p.326 -/
def inclusion (h : IsPlanarAlgebra O) (s : Bool) (n : ℕ) : P (s, n) →ₗ[ℂ] P (s, n + 1) :=
  annularAction h (Picture.incl s n)

end Published.PlanarAlgebra
