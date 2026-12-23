import Mathlib.RepresentationTheory.FDRep

universe u v

open CategoryTheory

namespace FDRep

variable (k : Type u) (G : Type v) [Field k] [Group G]

def IrreducibleClass : Type (max (u + 1) v) :=
  Quot fun V W : {V : FDRep k G // Simple V} => Nonempty (V.1 ≅ W.1)

/-- The number `r(G)` of irreducible representations of `G` on finite-dimensional `k`-vector
spaces, counted up to isomorphism: the cardinality of `FDRep.IrreducibleClass k G`.

See more: standard textbooks
Convention: `G` may be any group and `k` any field (the source: `G` finite, `k = ℂ`); where there are infinitely many classes, which is outside the source's setting, the value is the default `0` of `Nat.card` on an infinite type. -/
noncomputable def numIrreducible : ℕ :=
  Nat.card (IrreducibleClass k G)

end FDRep

namespace groupCohomology

variable {G M : Type*} [Group G] [CommGroup M]

def stabilizerChar (c : G × G → M) (g : G) : Subgroup.centralizer {g} → M :=
  fun h => c (g, h) / c (h, g)

end groupCohomology
