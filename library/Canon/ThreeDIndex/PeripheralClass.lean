/-
The peripheral homology of an ideal triangulation in the singular homology of the boundary.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.ThreeDIndex.CuspTriangulation
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Peripheral classes as singular classes

A cycle of fluxes on the truncation triangles is carried to the singular chain that runs, with
multiplicity the flux through a side, from the centre of the triangle to the midpoint of the side.
Through this chain peripheral classes of triangulations of one manifold, or of two homeomorphic
ones, are compared.

## Main definitions

* `TuraevViro.GluedTetrahedra.peripheralChain`: the chain of a cycle, carried along a map.
* `TuraevViro.GluedTetrahedra.truncationSurface`: the union of the truncation triangles.
* `TuraevViro.GluedTetrahedra.IsImageClass`: one class is the image of another under a
  homeomorphism.
-/

noncomputable section

open scoped Simplicial
open Finset Opposite

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The segment of the truncation triangle at the vertex `a` from its centre to the midpoint of
its side in the face opposite to `b ≠ a`, in barycentric coordinates of the tetrahedron. -/
def centreToSide (a b : Fin 4) (s : unitInterval) (c : Fin 4) : ℝ :=
  if c = a then 2 / 3 else if c = b then (1 - (s : ℝ)) / 9 else (2 + (s : ℝ)) / 18

theorem centreToSide_mem (I : Fin 4 → Prop) (a b : Fin 4) (hab : a ≠ b) (s : unitInterval) :
    centreToSide a b s ∈ truncatedTetrahedron I := by
  have h0 := s.2.1
  have h1 := s.2.2
  refine ⟨⟨fun c => ?_, ?_⟩, fun c _ => ?_⟩
  · unfold centreToSide; split_ifs <;> linarith
  · have key : ∀ a b : Fin 4, a ≠ b → ∑ c, (if c = a then (2 : ℝ) / 3 else
        if c = b then (1 - (s : ℝ)) / 9 else (2 + (s : ℝ)) / 18) = 1 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first
          | exact absurd rfl hab
          | (simp [Fin.sum_univ_four]; ring)
    exact key a b hab
  · unfold centreToSide; split_ifs <;> linarith

/-- The path of `centreToSide` in the triangulated space, carried along `g`. -/
def sidePath {N : Type*} [TopologicalSpace N] (g : C(M, N)) (t : T.Tet) (a b : Fin 4)
    (hab : a ≠ b) : C(unitInterval, N) where
  toFun s := g (T.homeo (Quot.mk _ ⟨t, ⟨centreToSide a b s, centreToSide_mem _ a b hab s⟩⟩))
  continuous_toFun := by
    refine g.continuous.comp (T.homeo.continuous.comp (continuous_quot_mk.comp
      (continuous_sigmaMk.comp ((continuous_pi fun c => ?_).subtype_mk _))))
    unfold centreToSide
    split_ifs <;> fun_prop

/-- The singular chain of fluxes `φ` on the sides of the truncation triangles, carried along `g`:
for each side, `φ` times the segment from the centre of its triangle to its midpoint. -/
def peripheralChain {N : Type*} [TopologicalSpace N] (g : C(M, N))
    (φ : T.Tet → Fin 4 → Fin 4 → ℤ) : AlgebraicTopology.singularChain N 1 :=
  ∑ t : T.Tet, ∑ a : Fin 4, ∑ b : Fin 4, if hab : a = b then 0 else
    Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of N) (op ⦋1⦌)).symm
      ((T.sidePath g t a b hab).comp ⟨stdSimplexHomeomorphUnitInterval,
        stdSimplexHomeomorphUnitInterval.continuous⟩)) (φ t a b)

/-- The union of the truncation triangles in the triangulated space: for an ideal triangulation
of a manifold with boundary it is the boundary. -/
def truncationSurface : Set M :=
  {y | ∃ (t : T.Tet) (a : Fin 4) (x : truncatedTetrahedron (T.ideal t)),
    T.ideal t a ∧ x.1 a = 2 / 3 ∧ T.homeo (Quot.mk _ ⟨t, x⟩) = y}

variable {T} {N : Type*} [TopologicalSpace N]

/-- The peripheral class `x'` of `T'` is the **image of the class** `x` of `T` under the
homeomorphism `f`: in the first singular homology of the boundary, the union of the truncation
triangles of `T'`, it is `f_* x`.  For two triangulations of one manifold and `f` the identity, the
two classes are one class of the homology of the boundary.

See more: ghrs-1-efficient-triangulations p.5
Convention: the source's case is `f` the identity of one manifold, here any homeomorphism, which carries boundary to boundary; a class of fluxes is the singular class of the paths from triangle centres to side midpoints, counted by outward flux, in the boundary read from `T'`. -/
def IsImageClass (f : M ≃ₜ N) (T' : GluedTetrahedra N) (x : T.PeripheralHomology)
    (x' : T'.PeripheralHomology) : Prop :=
  ∃ (φ : T.peripheralCycles) (φ' : T'.peripheralCycles),
    QuotientAddGroup.mk φ = x ∧ QuotientAddGroup.mk φ' = x' ∧
      ∃ z ∈ AlgebraicTopology.singularChainsIn N T'.truncationSurface 2,
        T'.peripheralChain (ContinuousMap.id N) φ'.1 - T.peripheralChain (f : C(M, N)) φ.1 =
          AlgebraicTopology.singularChainBoundary N 2 z

end TuraevViro.GluedTetrahedra

end
