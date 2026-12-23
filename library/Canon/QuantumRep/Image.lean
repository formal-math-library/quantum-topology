/-
The image of the quantum representation of a coloured surface.
-/
import Canon.QuantumRep.Basic
import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.QuantumRep.BoundaryTwist

/-!
# The image of the quantum representation

The quantum representation of a surface with coloured boundary circles and finitely many
coloured marked points is a projective representation of the mapping classes that preserve the
colours, so it has as image a subgroup of the projective linear group of the space of the theory.
The projective linear group acts faithfully on operators by conjugation, and `QuantumRep.rep`
records the representation in this form.

## Main definition

* `QuantumRep.projectiveImage o P A c d hP`: the image, a group of automorphisms of the operator
  space.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The image `ρ(Mod(S, P))` of the quantum representation of the surface `(S, P)` with the
colours `c` of the boundary components and `d` of the finitely many marked points, at the
parameter `A`: the group of the automorphisms of the operator space which `QuantumRep.rep` gives
to the mapping classes that preserve the colours.  The source's image lies in `PGL(V)`, for the
vector space `V` of the theory.  It is recorded here on operators, by `C ↦ U C U⁻¹` for `U` in
`GL(V)`, which forgets exactly the scalar of `U`; the definition itself uses neither `V` nor an
identification of the operator space with `End(V)`.  For connected surfaces it is the image in
`PGL(V)`: `FurtherNotions.PointAction.exists_projectiveImage_of_empty` without marked points,
`FurtherNotions.PointAction.exists_projectiveImage` with them, and
`FurtherNotions.PointAction.exists_projectiveImage_of_boundary` with boundary circles.

See more: koberda-santharoubane-quotients-surface-groups-homology p.5
See more: freedman-walker-wang p.10
Convention: `PGL(V)` is carried by its conjugation action on `End(V)`, whose kernel is the scalars, as in `QuantumRep.rep`; classes that move a marked point to one of another colour map to another space and are not counted; finitely many marked points, so the image is a subgroup. -/
def projectiveImage (o : Manifold.Orientation I S) (P : Set S) (A : ℂˣ)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) (hP : P.Finite) :
    Subgroup (OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d) where
  carrier := {T | ∃ (φ : Surface.Mod o P) (hφ : PreservesColours d φ),
    rep o P A c d φ hφ = T}
  one_mem' :=
    ⟨QuotientGroup.mk 1,
      preservesColours_mk_of_isTotallyDisconnected hP.isTotallyDisconnected 1 fun _ _ => rfl,
      rep_one _⟩
  mul_mem' := by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    exact ⟨φ * ψ, hφ.mul hψ, rep_mul hφ hψ⟩
  inv_mem' := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨φ⁻¹, hφ.inv, rep_inv hφ⟩

end QuantumRep
