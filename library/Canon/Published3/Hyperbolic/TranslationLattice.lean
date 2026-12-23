/-
The translation lattice of a cusp.
-/
import Canon.Hyperbolic.Cusp

/-!
# The translation lattice of a cusp

A group `Γ` of isometries of hyperbolic 3-space with a cusp at the image of `∞` under the Möbius
transformation `g` contains parabolic elements that fix the cusp. In the coordinate `g` they are the
translations `(z, t) ↦ (z + w, t)` by certain complex numbers `w`.

* `Published3.Hyperbolic.translationLattice Γ g`: the group of these complex numbers.
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic

/-- The **translation lattice** of a group `Γ` of isometries of hyperbolic 3-space at the point at
infinity `g ∞`, for the coordinate given by the Möbius transformation `g`: the additive group of the
complex numbers `w` such that an element of `Γ` is the translation `(z, t) ↦ (z + w, t)` in this
coordinate. At a cusp of rank two it is a lattice of the plane, and the cusp torus is the quotient
of the plane by it.

Original citation: Maclachlan, Reid, The Arithmetic of Hyperbolic 3-Manifolds.
See more: standard notion (translation lattice of a cusp; Martelli, An Introduction to Geometric Topology,
arXiv:1610.02592)
Convention: any group of isometries and any point at infinity are allowed; at a cusp of rank one the group is infinite cyclic, and where the group has no parabolic element it is zero. -/
def translationLattice (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) : AddSubgroup ℂ where
  carrier := {w | ∃ γ ∈ Γ, ∀ p, γ (g • p) = g • UpperHalfSpace.shift w p}
  zero_mem' := ⟨1, Γ.one_mem, fun p => by simp [UpperHalfSpace.shift]; rfl⟩
  add_mem' := by
    rintro a b ⟨γ, hγ, h⟩ ⟨δ, hδ, h'⟩
    refine ⟨γ * δ, Γ.mul_mem hγ hδ, fun p => ?_⟩
    rw [IsometryEquiv.mul_apply, h', h]
    simp [UpperHalfSpace.shift, add_assoc, add_comm b]
  neg_mem' := by
    rintro a ⟨γ, hγ, h⟩
    refine ⟨γ⁻¹, Γ.inv_mem hγ, fun p => ?_⟩
    have h' := h (UpperHalfSpace.shift (-a) p)
    rw [show UpperHalfSpace.shift a (UpperHalfSpace.shift (-a) p) = p by
      simp [UpperHalfSpace.shift]; rfl] at h'
    exact γ.symm_apply_eq.2 h'.symm

end Published3.Hyperbolic
