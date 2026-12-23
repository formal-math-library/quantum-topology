import Canon.Other.Proofs.LinkHomology.Khovanov.Homology

/-!
# Chain maps of Khovanov complexes

The maps that moves of diagrams and cobordisms induce on Khovanov complexes keep the homological
degree, shift the quantum degree by a fixed amount and commute with the differentials. Such a map
induces one of Khovanov homology.
-/

namespace Canon.LinkHomology

variable (R : Type*) [CommRing R] (D D' : LinkDiagram)

/-- A chain map of Khovanov complexes of quantum degree `s`, that is a morphism of complexes
homogeneous of degree `s`: a linear map that takes `C^{i,j}(D)` into `C^{i,j+s}(D')` and commutes
with the differentials.


-/
def IsKhovanovChainMap (s : ℤ)
    (φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)) : Prop :=
  (∀ i j, (khovanovChains R D i j).map φ ≤ khovanovChains R D' i (j + s)) ∧
    khovanovDifferential R D' ∘ₗ φ = φ ∘ₗ khovanovDifferential R D

namespace IsKhovanovChainMap

variable {R D D'} {D'' : LinkDiagram} {s t : ℤ}
  {φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D'.toUnorientedDiagram → R)}
  {ψ : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D''.toUnorientedDiagram → R)}

theorem mem_chains (h : IsKhovanovChainMap R D D' s φ) {i j : ℤ}
    {v : KhovanovGenerator D.toUnorientedDiagram → R} (hv : v ∈ khovanovChains R D i j) :
    φ v ∈ khovanovChains R D' i (j + s) :=
  h.1 i j (Submodule.mem_map_of_mem hv)

theorem differential_apply (h : IsKhovanovChainMap R D D' s φ)
    (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    khovanovDifferential R D' (φ v) = φ (khovanovDifferential R D v) :=
  LinearMap.congr_fun h.2 v

/-- The identity is a chain map of degree zero. -/
protected theorem id : IsKhovanovChainMap R D D 0 LinearMap.id := by
  refine ⟨fun i j ↦ ?_, rfl⟩
  rw [Submodule.map_id, add_zero]

/-- Composites of chain maps are chain maps, the degrees being added. -/
protected theorem comp (hψ : IsKhovanovChainMap R D' D'' t ψ) (hφ : IsKhovanovChainMap R D D' s φ) :
    IsKhovanovChainMap R D D'' (s + t) (ψ ∘ₗ φ) := by
  refine ⟨fun i j ↦ ?_, LinearMap.ext fun v ↦ ?_⟩
  · rw [Submodule.map_comp, ← add_assoc]
    exact (Submodule.map_mono (hφ.1 i j)).trans (hψ.1 i _)
  · simp [hψ.differential_apply, hφ.differential_apply]

/-- A multiple of a chain map is a chain map. -/
protected theorem smul (hφ : IsKhovanovChainMap R D D' s φ) (c : R) :
    IsKhovanovChainMap R D D' s (c • φ) := by
  refine ⟨fun i j ↦ ?_, LinearMap.ext fun v ↦ by simp [hφ.differential_apply]⟩
  rintro _ ⟨v, hv, rfl⟩
  exact Submodule.smul_mem _ _ (hφ.mem_chains hv)

theorem mem_cycles (h : IsKhovanovChainMap R D D' s φ) {i j : ℤ}
    {v : KhovanovGenerator D.toUnorientedDiagram → R} (hv : v ∈ khovanovCycles R D i j) :
    φ v ∈ khovanovCycles R D' i (j + s) := by
  refine Submodule.mem_inf.2 ⟨h.mem_chains hv.1, LinearMap.mem_ker.2 ?_⟩
  rw [h.differential_apply, LinearMap.mem_ker.1 hv.2, map_zero]

theorem mem_boundaries (h : IsKhovanovChainMap R D D' s φ) {i j : ℤ}
    {v : KhovanovGenerator D.toUnorientedDiagram → R} (hv : v ∈ khovanovBoundaries R D i j) :
    φ v ∈ khovanovBoundaries R D' i (j + s) := by
  obtain ⟨w, hw, rfl⟩ := hv
  rw [← h.differential_apply]
  exact Submodule.mem_map_of_mem (h.mem_chains hw)

/-- The map that a chain map of degree `s` induces from `H^{i,j}(D)` to `H^{i,j+s}(D')`.

-/
def homologyMap (h : IsKhovanovChainMap R D D' s φ) (i j : ℤ) :
    khovanovHomology R D i j →ₗ[R] khovanovHomology R D' i (j + s) :=
  Submodule.mapQ _ _ (φ.restrict fun _ hv ↦ h.mem_cycles hv) fun _ hv ↦ h.mem_boundaries hv

theorem homologyMap_mk (h : IsKhovanovChainMap R D D' s φ) (i j : ℤ)
    (z : khovanovCycles R D i j) :
    h.homologyMap i j (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨φ z.1, h.mem_cycles z.2⟩ :=
  rfl

end IsKhovanovChainMap

end Canon.LinkHomology
