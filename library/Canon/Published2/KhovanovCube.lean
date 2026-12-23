/-
Cubically filtered complexes whose first page is the reduced Khovanov complex of a diagram.
-/
import Canon.HeegaardFloer.Hat
import Canon.Published2.ReducedCube

/-!
# The cube complex of a branched double cover

Ozsváth and Szabó put the Heegaard Floer complexes of the branched double covers of all resolutions
of a link diagram on the vertices of a cube and join them by maps that count holomorphic polygons.
The result is a complex filtered by the cube.  The homology of its vertices, with the maps along the
edges, is the reduced Khovanov complex, and the whole complex computes the Heegaard Floer homology
of the double cover that belongs to the link itself.

## Main definitions

* `Published2.KhovanovCube.CubeComplex R n`: a complex of `R`-modules filtered by the `n`-cube.
* `Published2.KhovanovCube.CubeComplex.Homology`, `VertexHomology`, `edgeMap`: the homology of the
  whole complex, that of its vertices, and the maps along the edges.
* `Published2.KhovanovCube.HasKhovanovPage D p C`: the first page of `C` is the reduced Khovanov
  complex of the diagram `D`, marked at `p`.
* `Published2.KhovanovCube.HasKhovanovCube D p Y`: such a complex exists whose homology is the hat
  Heegaard Floer homology of the space `Y`.
-/

universe u v

namespace Published2.KhovanovCube

/-- A *cubically filtered complex* over the ring `R`: a module `X I` for every vertex `I` of the
cube `{0, 1}ⁿ` and a differential `D` on the sum of these modules, given by its components
`D I J : X I → X J`, which vanish unless `I ≤ J`, and with `D ∘ D = 0`.

See more: ozsvath-szabo-branched-double-covers p.17 ; ozsvath-szabo-branched-double-covers p.22
Convention: the filtration is by the product order of the cube, as for the differential of the source, and not only by a total order of the vertices; no grading is asked for. -/
structure CubeComplex (R : Type u) [CommRing R] (n : ℕ) where
  /-- The module of a vertex. -/
  X : (Fin n → Bool) → Type v
  [addCommGroup : ∀ I, AddCommGroup (X I)]
  [module : ∀ I, Module R (X I)]
  /-- The component of the differential from one vertex to another. -/
  d : ∀ I J, X I →ₗ[R] X J
  /-- The differential does not go down. -/
  d_eq_zero : ∀ I J, ¬I ≤ J → d I J = 0
  /-- The differential squares to zero. -/
  sum_d_comp_d : ∀ I K, ∑ J, d J K ∘ₗ d I J = 0

namespace CubeComplex

variable {R : Type u} [CommRing R] {n : ℕ} (C : CubeComplex.{u, v} R n)

instance (I : Fin n → Bool) : AddCommGroup (C.X I) := C.addCommGroup I

instance (I : Fin n → Bool) : Module R (C.X I) := C.module I

/-- The differential of the whole complex. -/
def differential : (∀ I, C.X I) →ₗ[R] ∀ I, C.X I :=
  LinearMap.pi fun J => ∑ I, C.d I J ∘ₗ LinearMap.proj I

/-- The homology of the whole complex. -/
def Homology : Type v :=
  ↥(LinearMap.ker C.differential) ⧸
    (LinearMap.range C.differential).submoduleOf (LinearMap.ker C.differential)
deriving AddCommGroup, Module R

/-- The homology of a vertex `I`, for the component `D I I` of the differential. -/
def VertexHomology (I : Fin n → Bool) : Type v :=
  ↥(LinearMap.ker (C.d I I)) ⧸ (LinearMap.range (C.d I I)).submoduleOf (LinearMap.ker (C.d I I))
deriving AddCommGroup, Module R

/-- Along an edge of the cube the differential anticommutes with the differentials of the ends. -/
theorem d_comp_d_of_covBy {I J : Fin n → Bool} (h : I ⋖ J) :
    C.d J J ∘ₗ C.d I J = -(C.d I J ∘ₗ C.d I I) := by
  rw [eq_neg_iff_add_eq_zero, ← C.sum_d_comp_d I J,
    ← Finset.sum_pair (f := fun K => C.d K J ∘ₗ C.d I K) h.ne']
  refine Finset.sum_subset (Finset.subset_univ _) fun K _ hK => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hK
  by_cases h₁ : I ≤ K
  · have h₂ : ¬K ≤ J := fun h₂ => (h.eq_or_eq h₁ h₂).elim hK.2 hK.1
    rw [C.d_eq_zero K J h₂, LinearMap.zero_comp]
  · rw [C.d_eq_zero I K h₁, LinearMap.comp_zero]

/-- The map between the homologies of the ends of an edge of the cube. -/
def edgeMap {I J : Fin n → Bool} (h : I ⋖ J) : C.VertexHomology I →ₗ[R] C.VertexHomology J :=
  Submodule.mapQ _ _
    ((C.d I J).restrict (p := LinearMap.ker (C.d I I)) (q := LinearMap.ker (C.d J J)) fun z hz => by
      have := LinearMap.congr_fun (C.d_comp_d_of_covBy h) z
      simpa [LinearMap.mem_ker.1 hz] using this)
    (by
      rintro ⟨z, hz⟩ ⟨x, hx⟩
      refine ⟨-C.d I J x, ?_⟩
      have := LinearMap.congr_fun (C.d_comp_d_of_covBy h) x
      simp at hx this ⊢
      rw [this, neg_neg, hx])

end CubeComplex

open Diagram HeegaardFloer ReducedCube

/-- The cube complex `C` *has the reduced Khovanov complex of the diagram `D` as its first page*:
`D` is marked at the arc `p` and has one crossing for every direction of the cube, the homology of
every vertex `I` of `C` is identified with the reduced module of the vertex `I` of the cube of
resolutions of `D`, and under these identifications the maps along the edges are the multiplications
and comultiplications of the Khovanov complex.

See more: ozsvath-szabo-branched-double-covers p.33 ; ozsvath-szabo-branched-double-covers p.34
Convention: the coefficients are in the field with two elements; the resolutions are Khovanov's, for which the source's cube belongs to the mirror image of the diagram. -/
def HasKhovanovPage (D : PD) (p : D.Edge) (C : CubeComplex (ZMod 2) D.numCrossings) : Prop :=
  ∃ ψ : ∀ I, C.VertexHomology I ≃ₗ[ZMod 2] VertexModule (ZMod 2) D p I,
    ∀ (I J : Fin D.numCrossings → Bool) (h : I ⋖ J) (z : C.VertexHomology I),
      ψ J (C.edgeMap h z) = ReducedCube.edgeMap (ZMod 2) D p I J (ψ I z)

/-- The diagram `D`, marked at the arc `p`, and the space `Y` *have a Khovanov cube*: there is a
cube complex over the field with two elements whose first page is the reduced Khovanov complex of
`D` and whose homology is the hat Heegaard Floer homology of `Y`.

Ozsváth and Szabó construct such a complex when `Y` is the double cover of the three-sphere branched
along a link and `D` is a diagram of the mirror image of the link; their spectral sequence from
Khovanov homology to Heegaard Floer homology is that of its filtration.

See more: ozsvath-szabo-branched-double-covers p.17 ; ozsvath-szabo-branched-double-covers p.34
Convention: `D`, `p` and `Y` are any, and the vertices of the complex need not be the Heegaard Floer complexes of branched double covers. -/
def HasKhovanovCube (D : PD) (p : D.Edge) (Y : Type*) [TopologicalSpace Y] [T2Space Y] : Prop :=
  ∃ C : CubeComplex.{0, 0} (ZMod 2) D.numCrossings,
    HasKhovanovPage D p C ∧ IsHatHomology Y C.Homology

end Published2.KhovanovCube
