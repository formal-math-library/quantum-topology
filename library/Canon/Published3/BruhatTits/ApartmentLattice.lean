/-
The lattices of an apartment of the Bruhat–Tits building of `SL_n`.
-/
import Mathlib.Algebra.Module.Lattice
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# The lattices of an apartment of the Bruhat–Tits building

Let `R` be a discrete valuation ring with fraction field `K` and uniformiser `ϖ`.  A basis
`f₁, …, f_n` of the vector space `Kⁿ` gives a family of lattices, indexed by `n` integers: the
lattice spanned by the vectors `ϖ ^ m_j f_j`.  The homothety classes of these lattices are the
vertices of an apartment of the Bruhat–Tits building of `SL_n(K)`.  For `n = 2` the building is a
tree, and the apartment is a line in it.

## Main definition

* `Published3.BruhatTits.apartmentLattice f hϖ m`: the lattice of the basis `f` with exponents `m`.
-/

namespace Published3.BruhatTits

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ}

/-- For a basis `f` of `Kⁿ` and a uniformiser `ϖ` of `R`, the vectors `ϖ ^ m_j f_j` span a
lattice. -/
theorem isLattice_span_zpow_smul (f : Module.Basis (Fin n) K (Fin n → K)) {ϖ : R}
    (hϖ : Irreducible ϖ) (m : Fin n → ℤ) :
    (Submodule.span R (Set.range fun j => algebraMap R K ϖ ^ m j • f j)).IsLattice K where
  fg := Submodule.fg_span (Set.finite_range _)
  span_eq_top := by
    have h : algebraMap R K ϖ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hϖ.ne_zero
    rw [Submodule.span_span_of_tower, ← (f.unitsSMul fun j => Units.mk0 _ h ^ m j).span_eq]
    congr 2
    ext1 j
    simp [Module.Basis.unitsSMul_apply, Units.smul_def]

/-- The lattice `R ϖ ^ m₁ f₁ + ⋯ + R ϖ ^ m_n f_n` of the vector space `Kⁿ`, for a basis `f` of this
space, a uniformiser `ϖ` of the discrete valuation ring `R` and `n` integers `m_j`.  For a fixed
basis the homothety classes of these lattices are the vertices of an apartment of the Bruhat–Tits
building of `SL_n(K)`.

See more: hara-kitayama-character-varieties-splittings p.19 -/
def apartmentLattice [IsDomain R] [IsDiscreteValuationRing R]
    (f : Module.Basis (Fin n) K (Fin n → K)) {ϖ : R} (hϖ : Irreducible ϖ) (m : Fin n → ℤ) :
    {L : Submodule R (Fin n → K) // L.IsLattice K} :=
  ⟨Submodule.span R (Set.range fun j => algebraMap R K ϖ ^ m j • f j),
    isLattice_span_zpow_smul f hϖ m⟩

end Published3.BruhatTits
