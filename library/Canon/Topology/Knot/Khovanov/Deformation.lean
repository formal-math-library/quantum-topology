import Canon.Topology.Knot.Khovanov.Complex
import Canon.Topology.Knot.Khovanov.BarNatan.Simple
import Mathlib.Algebra.Homology.SpectralSequence.Basic

noncomputable section

open CategoryTheory Limits FlatTangle ClosedOrientedManifold

universe u v

namespace Khovanov

/-- A `c`-deformed Khovanov TQFT: a TQFT with `Z(S¹) ≅ V = R[X]/(X²)` (`v₊ = 1`, `v₋ = X`) sending
the cup to `1 ↦ v₊`, the cap to `η_c` (`v₊ ↦ -c`, `v₋ ↦ 1`), the merge to `m_c` and the split to
`Δ_c` (`v₊ ↦ v₊⊗v₋ + v₋⊗v₊ + c v₋⊗v₋`, `v₋ ↦ v₋⊗v₋`); at `c = 0` the undeformed `F`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §11.5, unnumbered.
Catalogue: qt-con-khovanov-s-c-deformed-functor-fc. -/
abbrev DeformedTQFT (R : Type v) [CommRing R] (c : R) {C : OrientedBordismCategory.{u} 1}
    (S : DisjointUnionMonoidal C) : Type _ :=
  FrobeniusTQFT R (DualNumber R) (deformedComul R c) (deformedCounit R c) S

/-- Khovanov's functor `F_c` over `R = ℤ[c]` (`deg c = 2`), `c` the variable: the `c`-deformed TQFT
with `c = GroundRing.c`.
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, §11.5, unnumbered.
Catalogue: qt-con-khovanov-s-c-deformed-functor-fc. -/
abbrev UniversalDeformedTQFT {C : OrientedBordismCategory.{u} 1} (S : DisjointUnionMonoidal C) :
    Type _ :=
  DeformedTQFT GroundRing GroundRing.c S

end Khovanov

namespace Khovanov.PlaneDiagram.CubeOfResolutions

variable {D : PlaneDiagram} (Q : D.CubeOfResolutions) (j : ℤ)

/-- The `c`-adic filtration of the weight-`j` part of `C̄(D)` over `ℤ[c]`:
`F_k C̄^s_j(D) = C̄^s_j(D) ∩ c^k C̄^s(D) = ⊕_{k' ≥ k} c^{k'} C^s_{j-2k'}`, all of `C̄^s_j(D)` for
`k ≤ 0`.
See more: Khovanov, A categorification of the Jones polynomial, §7.5, unnumbered.
Catalogue: qt-con-spectral-sequence-from-h-i-j-to-the-c-0-deformed-cohomology. -/
def cFiltration (k s : ℤ) : Submodule ℤ (Q.shiftedCubeComplex.X s) :=
  Q.shiftedGrading s j ⊓ (LinearMap.range ((GroundRing.c ^ k.toNat) • LinearMap.id :
    Q.shiftedCubeComplex.X s →ₗ[GroundRing] Q.shiftedCubeComplex.X s)).restrictScalars ℤ

/-- `Z_r^{p,s} = {x ∈ F_p C̄^s_j | dx ∈ F_{p+r}}`.
See more: Khovanov, A categorification of the Jones polynomial, §7.5, unnumbered.
Catalogue: qt-con-spectral-sequence-from-h-i-j-to-the-c-0-deformed-cohomology. -/
def deformationCycles (r p s : ℤ) : Submodule ℤ (Q.shiftedCubeComplex.X s) :=
  Q.cFiltration j p s ⊓ ⨅ t, (Q.cFiltration j (p + r) t).comap
    (Q.shiftedCubeComplex.d s t).hom.toAddMonoidHom.toIntLinearMap

/-- `B_r^{p,s} = Z_{r-1}^{p+1,s} + d Z_{r-1}^{p-r+1,s-1}`.
See more: Khovanov, A categorification of the Jones polynomial, §7.5, unnumbered.
Catalogue: qt-con-spectral-sequence-from-h-i-j-to-the-c-0-deformed-cohomology. -/
def deformationBoundaries (r p s : ℤ) : Submodule ℤ (Q.shiftedCubeComplex.X s) :=
  Q.deformationCycles j (r - 1) (p + 1) s ⊔ (Q.deformationCycles j (r - 1) (p - r + 1) (s - 1)).map
    (Q.shiftedCubeComplex.d (s - 1) s).hom.toAddMonoidHom.toIntLinearMap

/-- The page `E_r^{p, s-p} = Z_r^{p,s} / B_r^{p,s}` of the spectral sequence of the `c`-adic
filtration (`r ≥ 1`).
See more: Khovanov, A categorification of the Jones polynomial, §7.5, unnumbered.
Catalogue: qt-con-spectral-sequence-from-h-i-j-to-the-c-0-deformed-cohomology. -/
abbrev deformationPage (r p s : ℤ) : Type :=
  Q.deformationCycles j r p s ⧸ (Q.deformationBoundaries j r p s).comap
    (Q.deformationCycles j r p s).subtype

end Khovanov.PlaneDiagram.CubeOfResolutions
