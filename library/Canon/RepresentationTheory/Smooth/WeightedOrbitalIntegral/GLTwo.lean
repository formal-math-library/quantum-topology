import Canon.RepresentationTheory.Smooth.WeightedOrbitalIntegral.Basic
import Canon.RepresentationTheory.Smooth.BruhatTits.Tree
import Mathlib.FieldTheory.Separable

noncomputable section

open MeasureTheory

namespace BruhatTits

variable (O : Type*) [CommRing O] (F : Type*) [Field F] [Algebra O F] [IsFractionRing O F]

/-- The diagonal torus `A = {diag(a, b)}` of `GL_2(F)`, the image of `(Fˣ)² → GL_2(F)`; its orbit
`A v₀` is the standard apartment of the tree.
See more: clay-harmonic-analysis-trace-formula, §9.2, unnumbered.
Catalogue: nt-def-distance-d-v-from-a-tree-vertex-to-the-standard-apartment-fo. -/
def diagonalTorus : Subgroup (GL (Fin 2) F) :=
  ((Units.map (Matrix.diagonalRingHom (Fin 2) F).toMonoidHom).comp
    (MulEquiv.piUnits (ι := Fin 2) (M := fun _ => F)).symm.toMonoidHom).range

/-- The distance `d(v) = min_{a ∈ A} d(v, a v₀)` from a vertex `v` of the tree to the standard
apartment `A v₀`.
See more: clay-harmonic-analysis-trace-formula, §9.2, unnumbered.
Catalogue: nt-def-distance-d-v-from-a-tree-vertex-to-the-standard-apartment-fo. -/
def distToApartment (v : TreeVertex O F) : ℕ :=
  ⨅ a : diagonalTorus F, treeDist O F v ((a : GL (Fin 2) F) • treeBase O F)

/-- The truncation set `G_D = {g ∈ GL_2(F) | d(g v₀, v₀) ≤ D}`, the inverse image of a compact
subset of `G/A_G`.
See more: clay-harmonic-analysis-trace-formula, §9.1, unnumbered.
Catalogue: nt-con-tree-distance-truncation-set-g-d-and-its-characteristic-func. -/
def truncationSet (D : ℕ) : Set (GL (Fin 2) F) :=
  {g | treeDist O F (g • treeBase O F) (treeBase O F) ≤ D}

/-- The truncation function `u_D = 1_{G_D} : GL_2(F) → ℝ`.
See more: clay-harmonic-analysis-trace-formula, §9.1, unnumbered.
Catalogue: nt-con-tree-distance-truncation-set-g-d-and-its-characteristic-func. -/
def truncationFunction (D : ℕ) : GL (Fin 2) F → ℝ :=
  (truncationSet O F D).indicator 1

variable [MeasurableSpace (GL (Fin 2) F)]

/-- The weight factor `u_M(h,g;D) = ∫_{A_M/A_G} u_D(h⁻¹ a g) dȧ` for the split component `A_M` of a
Levi `M` (`A_M = A` or `A_G`) and a measure `dȧ` on `A_M/A_G` (the source: `da_M/da_G`). It is the
`dȧ`-measure of `{ȧ | d(a v, w) ≤ D}`, `v = g v₀`, `w = h v₀` (9.1.1).
See more: clay-harmonic-analysis-trace-formula, §9.1, unnumbered (including equation (9.1.1)).
Catalogue: nt-con-the-gl2-weight-factor-u-m-h-g-d-and-its-description-via-the. -/
def weightFactor (Aₘ : Subgroup (GL (Fin 2) F))
    (da : Measure (Aₘ ⧸ (Subgroup.center (GL (Fin 2) F)).subgroupOf Aₘ)) (D : ℕ)
    (h g : GL (Fin 2) F) : ℝ :=
  ∫ a, truncationFunction O F D (h⁻¹ * (Quotient.out a : Aₘ) * g) ∂da

/-- The weight `v_A(g) = 2 d(g v₀)` on `GL_2(F)`, twice the distance from `g v₀` to the standard
apartment (Arthur's normalisation of §20 would give `d(g v₀)`).
See more: clay-harmonic-analysis-trace-formula, equations (10.3.1)-(10.3.2), §10.3.
Catalogue: nt-def-weighted-orbital-integral-5. -/
def splitWeightFactor (g : GL (Fin 2) F) : ℕ :=
  2 * distToApartment O F (g • treeBase O F)

/-- The weighted orbital integral `WO_X(f) = ∫_{A\G} f(g⁻¹Xg) v_A(g) dġ` of `f : M_2(F) → ℂ` at
`X`, for a measure `dġ` on the right cosets `A\G` (the source: `X ∈ Lie(A)_reg`, `dġ = dg/da`).
See more: clay-harmonic-analysis-trace-formula, equations (10.3.1)-(10.3.2), §10.3.
Catalogue: nt-def-weighted-orbital-integral-5. -/
def weightedOrbitalIntegral
    (dg : Measure (Quotient (QuotientGroup.rightRel (diagonalTorus F))))
    (X : Matrix (Fin 2) (Fin 2) F) (f : Matrix (Fin 2) (Fin 2) F → ℂ) : ℂ :=
  ∫ q, f ((q.out⁻¹ : GL (Fin 2) F) * X * (q.out : GL (Fin 2) F)) *
    (splitWeightFactor O F q.out : ℂ) ∂dg

open Classical in
/-- The conjugation-invariant function `F₂` on `𝔤 = M_2(F)` attached to `f₂`: `-WO_X(f₂)` at a
conjugate `X = gYg⁻¹ ∈ Lie(A)_reg` (diagonal, distinct entries); `O_Y(f₂) = ∫_{A_G\G} f₂(g⁻¹Yg) dż`
at the other regular semisimple `Y` (separable characteristic polynomial); `0` off `𝔤_rs`.
See more: clay-harmonic-analysis-trace-formula, equation (10.4.2), §10.4.
Catalogue: nt-con-the-conjugation-invariant-function-f2-associated-to-f2-vanis. -/
def invariantOrbitalFunction
    (dg : Measure (Quotient (QuotientGroup.rightRel (diagonalTorus F))))
    (dz : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) F)))))
    (f : Matrix (Fin 2) (Fin 2) F → ℂ) (Y : Matrix (Fin 2) (Fin 2) F) : ℂ :=
  if h : ∃ g : GL (Fin 2) F, ((g : Matrix (Fin 2) (Fin 2) F) * Y * (g⁻¹ : GL (Fin 2) F)) ∈
      {X : Matrix (Fin 2) (Fin 2) F | X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 0 0 ≠ X 1 1} then
    -weightedOrbitalIntegral O F dg
      ((h.choose : Matrix (Fin 2) (Fin 2) F) * Y * (h.choose⁻¹ : GL (Fin 2) F)) f
  else if Y.charpoly.Separable then
    ∫ q, f ((q.out⁻¹ : GL (Fin 2) F) * Y * (q.out : GL (Fin 2) F)) ∂dz
  else 0

end BruhatTits
