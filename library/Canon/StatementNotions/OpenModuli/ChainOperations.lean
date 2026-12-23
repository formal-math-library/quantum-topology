/-
Operations on the chains on moduli spaces of open surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Products

/-!
# Operations on the chains on moduli spaces of open surfaces

## Main definitions

* `StatementNotions.OpenModuli.SurfaceChains.comp`: the composition, which glues surfaces.
* `StatementNotions.OpenModuli.SurfaceChains.union`: the disjoint union.
* `StatementNotions.OpenModuli.SurfaceChains.strips`: the thinnest strips, which identify boundaries.
-/

open ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceChains

variable {L : Type u} (K : Type u) [CommRing K] (d : ℤ)

/-- The composition of chains, the later one first, which glues surfaces. -/
def comp (α β γ : OpenBoundary L) : SurfaceChains (det K d β γ) →ₗ[K]
    SurfaceChains (det K d α β) →ₗ[K] SurfaceChains (det K d α γ) :=
  (existsUnique_isProductMap_isComposite K d α β γ).choose

/-- The disjoint union of chains. -/
def union (α α' β β' : OpenBoundary L) : SurfaceChains (det K d α α') →ₗ[K]
    SurfaceChains (det K d β β') →ₗ[K] SurfaceChains (det K d (α.union β) (α'.union β')) :=
  (existsUnique_isProductMap_isUnion K d α α' β β').choose

/-- The chain of the thinnest strips, which identify boundaries. -/
def strips {α β : OpenBoundary L} (e : BoundaryIso α.1 β.1) : SurfaceChains (det K d α β) :=
  (existsUnique_isStrip K d e).choose

end StatementNotions.OpenModuli.SurfaceChains
