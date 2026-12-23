/-
The orbifold fundamental groups of Seifert fibre spaces with mirrors in their boundary.
-/
import Canon.Published3.Seifert.BorderedGroup

/-!
# The group of a Seifert fibre space with mirrors in its boundary

A Seifert fibre space with boundary becomes a three-dimensional orbifold when parts of its boundary
are declared to be mirrors: whole boundary tori, or disjoint annuli in them that consist of fibres.
The orbifold fibres over an orbifold of dimension two whose reflector curves are the images of the
mirrors.  Its fundamental group is that of the Seifert fibre space with one more generator for every
mirror, a reflection that commutes with the elements of the fundamental group of the mirror.

## Main definitions

* `Published3.Seifert.mirroredRelators`, `Published3.Seifert.MirroredGroup`: the presentation.
* `Published3.Seifert.MirroredGroup.ofBordered`: the homomorphism from the group of the Seifert
  fibre space.
* `Published3.Seifert.MirroredGroup.reflection`: the reflections in the mirrors.
-/

namespace Published3.Seifert

open FreeGroup (of)

/-- The relators of the orbifold fundamental group of a Seifert fibre space with mirrors in its
boundary.  The base of the space has genus `g` and `n` boundary circles, and its exceptional fibres
have the invariants `(α₁, β₁), …, (α_r, β_r)`.  On the `j`-th boundary torus the mirrors are `k`
disjoint annuli of fibres if `μ j` is `some k`, and the whole torus is one mirror if `μ j` is
`none`.

To the generators and relators of the space with boundary come, for every mirror, a generator `s`
and the relations `s² = 1` and `s h = h s`, in which `h` is the class of a regular fibre, and also
`s y_j = y_j s` if the mirror is the `j`-th boundary torus, over the boundary circle `y_j`.

See more: standard notion (Haefliger and Quach, Une présentation du groupe fondamental d'une orbifold)
Convention: the underlying space is orientable; wider: any pairs `(α_i, β_i)`, and there need not be boundary tori, mirrors or exceptional fibres. -/
def mirroredRelators (orientable : Bool) (g : ℕ) {n r : ℕ} (p : Fin r → ℕ × ℤ)
    (μ : Fin n → Option ℕ) :
    Set (FreeGroup (Option (Generator g (r + n) orientable) ⊕ Σ j, Fin ((μ j).getD 1))) :=
  FreeGroup.map Sum.inl '' borderedRelators orientable g n p ∪ {w | ∃ x,
    let s := of (.inr x); let h := of (.inl none); let y := of (.inl (some (.a (.natAdd r x.1))))
    w = s ^ 2 ∨ w = s * h * s⁻¹ * h⁻¹ ∨ μ x.1 = none ∧ w = s * y * s⁻¹ * y⁻¹}

/-- The orbifold fundamental group of a Seifert fibre space with mirrors in its boundary, by its
standard presentation.  The base of the space has genus `g` and `n` boundary circles, and its
exceptional fibres have the invariants `(α₁, β₁), …, (α_r, β_r)`.  On the `j`-th boundary torus the
mirrors are `k` disjoint annuli of fibres if `μ j` is `some k`, and the whole torus is one mirror if
`μ j` is `none`.

See more: standard notion (Haefliger and Quach, Une présentation du groupe fondamental d'une orbifold)
Convention: the underlying space is orientable; wider: any pairs `(α_i, β_i)`, and there need not be boundary tori, mirrors or exceptional fibres. -/
abbrev MirroredGroup (orientable : Bool) (g : ℕ) {n r : ℕ} (p : Fin r → ℕ × ℤ)
    (μ : Fin n → Option ℕ) : Type :=
  PresentedGroup (mirroredRelators orientable g p μ)

namespace MirroredGroup

variable {orientable : Bool} {g n r : ℕ} {p : Fin r → ℕ × ℤ} {μ : Fin n → Option ℕ}

/-- The homomorphism from the fundamental group of the Seifert fibre space.

See more: standard notion (Haefliger and Quach, Une présentation du groupe fondamental d'une orbifold) -/
def ofBordered : BorderedGroup orientable g n p →* MirroredGroup orientable g p μ :=
  PresentedGroup.toGroup (f := fun x => PresentedGroup.of (.inl x)) fun w hw => by
    have h : FreeGroup.lift (fun x => PresentedGroup.of (.inl x)) =
        (PresentedGroup.mk (mirroredRelators orientable g p μ)).comp (FreeGroup.map Sum.inl) :=
      FreeGroup.ext_hom _ _ fun x => by simp [PresentedGroup.of]
    rw [h]
    exact PresentedGroup.one_of_mem (Set.mem_union_left _ ⟨w, hw, rfl⟩)

/-- The reflection in a mirror on the `j`-th boundary torus: in the `i`-th annulus, or in the whole
torus.

See more: standard notion (Haefliger and Quach, Une présentation du groupe fondamental d'une orbifold) -/
def reflection (j : Fin n) (i : Fin ((μ j).getD 1)) : MirroredGroup orientable g p μ :=
  PresentedGroup.of (.inr ⟨j, i⟩)

end MirroredGroup

end Published3.Seifert
