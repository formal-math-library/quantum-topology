/-
The map from the skein algebra of the torus onto the skein module of the solid torus, and its
kernel.
-/
import Canon.Skein.Functoriality
import Canon.Lemmas.Skein.LensSpace.ShellCollar

/-!
# The gluing epimorphism of the solid torus and its kernel

A thickened torus becomes a solid torus when the circles `{θ} × S¹` of one of its two boundary
tori are collapsed to points; the circles of slope `(0, 1)` are then meridians and those of slope
`(1, 0)` are parallel to the core.  Without boundaries, the open thickened torus
`(S¹ × S¹) × ℝ` is then the complement of the core `S¹ × 0` in the open solid torus
`S¹ × ℂ = (S¹ × ℝ) × ℝ`, by the map `Skein.Lens.shell`,

`((l, m), t) ↦ (l, eᵗ · conj m)`,

in which the collapsed end is `t → -∞`; the conjugation makes it preserve the orientations.
Frohman and Gelca call the induced map `π` of skein modules the gluing epimorphism: it is onto,
and it is linear over the skein algebra of the torus, acting on itself by stacking and on the
skein module of the solid torus along the end collar `Skein.Lens.shell`.  So its kernel `I` is a
left ideal.

## Main definitions

* `Skein.gluingEpimorphism R A`: the map `π`.
* `Skein.gluingKernel R A`: the left ideal `I`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The **gluing epimorphism** `π : K_t(T² × I) → K_t(S¹ × D²)` from the Kauffman bracket skein
algebra of the torus to the Kauffman bracket skein module of the solid torus: the linear map
which sends the class of a framed link of the thickened torus to the class of its image under
`Skein.Lens.shell`, `((l, m), t) ↦ (l, eᵗ · conj m)`, the map that collapses the circles of slope
`(0, 1)` of the end `t → -∞` to the core.  It agrees with `x ↦ x · ∅` for the action along the
boundary collar of the solid torus, and is a surjection of left modules.

See more: frohman-gelca-torus p.7
See more: frohman-gelca-torus p.7
Convention: any commutative ring `R` and unit `A` stand for `ℂ` and `t`; boundaries are left out, `(S¹ × S¹) × ℝ` standing for `T² × (0, 1)` with height increasing to the boundary torus and `(S¹ × ℝ) × ℝ = S¹ × ℂ` for `S¹ × D²`; `(0, 1)` is the meridian and `(1, 0)` the core direction, as in the source's Theorem 3. -/
def gluingEpimorphism :
    SkeinAlgebra Surface.torusOrientation R A →ₗ[R]
      SkeinModule (thickenedOrientation annulusOrientation) R A :=
  SkeinModule.map (thickenedOrientation Surface.torusOrientation)
    (thickenedOrientation annulusOrientation) R A Lens.shell

/-- The **kernel** `I` of the gluing epimorphism `π` of the solid torus
(`Skein.gluingEpimorphism`): the left ideal of the skein algebra of the torus of all `x` with
`π x = 0`.  It is a left ideal because `π (y x) = y · π x`.

See more: frohman-gelca-torus p.7
See more: frohman-gelca-torus p.7
Convention: any commutative ring `R` and unit `A` stand for `ℂ` and `t`; an ideal of a ring which need not be commutative is a left ideal in Mathlib. -/
def gluingKernel : Ideal (SkeinAlgebra Surface.torusOrientation R A) where
  carrier := {x | gluingEpimorphism R A x = 0}
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, hx, hy, add_zero]
  zero_mem' := map_zero _
  smul_mem' y {x} hx := by
    rw [Set.mem_ofPred_eq, gluingEpimorphism] at hx ⊢
    rw [smul_eq_mul, Lens.map_shell_mul, hx, map_zero]

end Skein
