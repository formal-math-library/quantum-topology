/-
The quantum representation of a surface group, as a homomorphism into a product of groups.
-/
import Canon.QuantumRep.SurfaceGroup
import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.Surface.PointPush.Hom

/-!
# The quantum representation of a surface group as a homomorphism

Pushing the base point `x₀` of an oriented surface `S` around loops is a homomorphism from the
fundamental group of `S` to the mapping class group of `S` with the marked point `x₀`.  For each
colour of the marked point, the quantum representation of that mapping class group restricts
along it to a projective representation of the fundamental group, and the family of all these
restrictions, over the colours of a level, is one homomorphism into the product of the groups in
which they take their values.

## Main definition

* `QuantumRep.surfaceGroupHom o x₀ r A`: the quantum representation of the fundamental group of
  `S` at `x₀`, at level `p = 2 r` and at the primitive `4 r`-th root of unity `A`, as a group
  homomorphism into the product over the colours of the marked point.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S]

/-- The **quantum representation of the surface group** of the oriented surface `S` with base
point `x₀`, at level `p = 2 r` and at a primitive `2 p`-th root of unity `A`: the group
homomorphism from the fundamental group of `S` at `x₀` to the product, over the `r - 1` colours
of the level, of the groups in which the projective quantum representations of the mapping class
group of `(S, x₀)` take their values.  Its factor at a colour sends the class `γ` of a loop to
the image, under the quantum representation of the mapping class group of `S` with the marked
point `x₀` of that colour, of the mapping class that pushes `x₀` once around `γ`.

See more: marche-santharoubane-asymptotics p.4
See more: koberda-santharoubane-quotients-surface-groups-homology p.9
See more: marche-santharoubane-asymptotics p.4
Convention: factor `i` is the source's `ρ_{p,n}`, `n = i + 1` (BHMV colour `i`); `PAut(V_p(Σ,n))` is taken as automorphisms of `End(V_p(Σ,n))`, as in `QuantumRep.rep`; `S` is any boundaryless manifold, the source's a closed surface (trivial off dimension 2); `r ≤ 1` gives the trivial group. -/
def surfaceGroupHom (o : Manifold.Orientation I S) (x₀ : S) (r : ℕ)
    (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)}) :
    FundamentalGroup S x₀ →* ((i : Fin (r - 1)) →
      OperatorSpace o {x₀} A 0 (fun _ => (i : ℕ)) ≃ₗ[ℂ]
        OperatorSpace o {x₀} A 0 (fun _ => (i : ℕ))) :=
  MonoidHom.mk'
    (fun γ i => rep o {x₀} A 0 (fun _ => (i : ℕ))
      (Surface.Mod.pointPush o x₀ BoundarylessManifold.isInteriorPoint γ))
    (fun γ δ => funext fun i => by
      rw [Surface.Mod.pointPush_mul]
      exact rep_mul (preservesColours_of_forall_eq (fun _ _ _ _ => rfl) _)
        (preservesColours_of_forall_eq (fun _ _ _ _ => rfl) _))

end QuantumRep
