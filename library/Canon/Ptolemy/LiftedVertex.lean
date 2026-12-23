/-
The vertices of a triangulation lifted to the universal cover.
-/
import Canon.Ptolemy.Decoration

/-!
# The vertices of the lifted triangulation

Let a gluing `g` of tetrahedra be mapped, off its vertices, into a space `Y` by `ι`. A tetrahedron
of the triangulation lifted to the universal cover is a tetrahedron together with a homotopy class
of paths from the base point to its barycentre. Two lifted tetrahedra across a face have the
vertices of this face in common. The fundamental group acts on the vertices, and a decoration is
an equivariant map from them to the cosets of the group `N`.

## Main definitions

* `Ptolemy.LiftedVertex g ι y₀`: the vertices of the lifted triangulation.
* `Ptolemy.DecoratedRepresentation.vertexCoset d v`: the coset at the vertex `v`.
-/

open Matrix

universe u v

noncomputable section

namespace Ptolemy

variable {Y : Type u} [TopologicalSpace Y] {τ : Type v}

/-- The vertices of the triangulation that the gluing `g` induces on the universal cover of `Y`
with its boundary components collapsed. A lifted tetrahedron is a tetrahedron `t` with a homotopy
class `ξ` of paths from `y₀` to its barycentre, and `(t, ξ, i)` is its vertex `i`; across each of
the faces that contain this vertex lies a lifted tetrahedron which has it as a vertex too.

See more: gtz-complex-volume-sl p.15
Convention: stated for any space and map, the source's case being a connected manifold and the inclusion `TetrahedralGluing.toManifold`. -/
def LiftedVertex (g : TetrahedralGluing τ) (ι : C(↥(g.idealVerticesᶜ), Y)) (y₀ : Y) :
    Type (max u v) :=
  Quot fun x y : Σ t : τ, Path.Homotopic.Quotient y₀ (ι (g.centre t)) × Fin 4 =>
    ∃ j, x.2.2 ≠ j ∧ y = ⟨(g.partner (x.1, j)).1,
      x.2.1.trans (.mk ((g.crossing (x.1, j)).map ι.continuous)), g.vertexMap (x.1, j) x.2.2⟩

variable {g : TetrahedralGluing τ} {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y} {n : ℕ}

/-- The vertex `i` of the lifted tetrahedron `(t, ξ)`. -/
def LiftedVertex.mk (t : τ) (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre t))) (i : Fin 4) :
    LiftedVertex g ι y₀ :=
  Quot.mk _ ⟨t, ξ, i⟩

/-- The fundamental group acts by deck transformations: a loop `p` takes the class `ξ` of paths to
`p⁻¹ ξ`, as `π₁` multiplies `p q` as `q` followed by `p`. -/
instance : MulAction (FundamentalGroup Y y₀) (LiftedVertex g ι y₀) where
  smul p := Quot.map (fun x => ⟨x.1, (FundamentalGroup.toPath p⁻¹).trans x.2.1, x.2.2⟩) (by
    rintro x _ ⟨j, hj, rfl⟩
    exact ⟨j, hj, by simp [Path.Homotopic.Quotient.trans_assoc]⟩)
  one_smul := by
    rintro ⟨t, ξ, i⟩
    exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext
      (Path.Homotopic.Quotient.refl_trans ξ) rfl)))
  mul_smul p q := by
    rintro ⟨t, ξ, i⟩
    exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext
      ((congrArg (fun r => (FundamentalGroup.toPath r).trans ξ) (mul_inv_rev p q)).trans
        (Path.Homotopic.Quotient.trans_assoc _ _ ξ)) rfl)))

namespace DecoratedRepresentation

/-- The coset of `N` that the decoration assigns to a vertex of the lifted triangulation.

See more: gtz-complex-volume-sl p.16 -/
def vertexCoset (d : DecoratedRepresentation g ι y₀ n) :
    LiftedVertex g ι y₀ → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n :=
  Quot.lift (fun x => d.coset x.1 x.2.1 x.2.2) (by
    rintro x _ ⟨j, hj, rfl⟩
    exact (d.coset_crossing (x.1, j) x.2.1 x.2.2 hj).symm)

end DecoratedRepresentation

end Ptolemy

end
