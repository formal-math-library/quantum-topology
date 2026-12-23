import Canon.Lemmas.Links2.LocalCoefficients.Constant
import Canon.Published2.LocalCoefficients.Subdivision

/-!
# Tests for barycentric subdivision with local coefficients

* subdivision is a chain map and is chain homotopic to the identity by the operator `T`; iterated
  subdivision is chain homotopic to the identity by the sum `D`;
* the values on points and on edges;
* repeated subdivision makes every chain small;
* for constant coefficients in the ring, the subdivision and the homotopy of singular chains.
-/

namespace Published2.LocalCoefficients.Tests

universe u v w

open CategoryTheory LinearChain

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)
  {n : ℕ}

/-- Subdivision commutes with the boundary. -/
theorem boundary_comp_subdivision :
    boundary L n ∘ₗ subdivision L (n + 1) = subdivision L n ∘ₗ boundary L n :=
  LinearMap.ext (boundary_subdivision L)

/-- The operator `T` is a chain homotopy between the identity and the subdivision. -/
theorem boundary_comp_subdivisionHomotopy :
    boundary L (n + 1) ∘ₗ subdivisionHomotopy L (n + 1) + subdivisionHomotopy L n ∘ₗ boundary L n =
      LinearMap.id - subdivision L (n + 1) :=
  LinearMap.ext (boundary_subdivisionHomotopy L)

/-- The operator `D` is a chain homotopy between the identity and the iterated subdivision. -/
theorem boundary_comp_iteratedHomotopy (N : ℕ) :
    boundary L (n + 1) ∘ₗ iteratedHomotopy L N (n + 1) + iteratedHomotopy L N n ∘ₗ boundary L n =
      LinearMap.id - subdivision L (n + 1) ^ N :=
  LinearMap.ext (boundary_iteratedHomotopy L N)

/-- Points are not subdivided. -/
theorem subdivision_zero (c : Chain L 0) : subdivision L 0 c = c := by
  rw [subdivision]
  exact alongChain_identity L c

open scoped Classical in
/-- An edge is subdivided into its two halves, which begin at the midpoint; the coefficient is
transported to the midpoint. -/
theorem subdivision_edge (σ : C(stdSimplex ℝ (Fin 2), X)) (a : L.obj ⟨σ (stdSimplex.vertex 0)⟩)
    {f g : C(stdSimplex ℝ (Fin 2), stdSimplex ℝ (Fin 2))} {m : stdSimplex ℝ (Fin 2)}
    (hm : m = barycentre (convex_stdSimplex ℝ _) stdSimplex.vertex)
    (hf : f = simplex (convex_stdSimplex ℝ _) ![m, stdSimplex.vertex 1])
    (hg : g = simplex (convex_stdSimplex ℝ _) ![m, stdSimplex.vertex 0]) :
    subdivision L 1 (DFinsupp.single σ a) =
      DFinsupp.single (σ.comp f)
        (transport L σ (stdSimplex.vertex 0) (f (stdSimplex.vertex 0)) a) -
      DFinsupp.single (σ.comp g)
        (transport L σ (stdSimplex.vertex 0) (g (stdSimplex.vertex 0)) a) := by
  have h : LinearChain.subdivision (convex_stdSimplex ℝ (Fin 2)) 1 (identity 1) =
      Finsupp.single ![m, stdSimplex.vertex 1] 1 - Finsupp.single ![m, stdSimplex.vertex 0] 1 := by
    have h₀ : (Fin.cons m (Fin.removeNth 0 stdSimplex.vertex) : Fin 2 → stdSimplex ℝ (Fin 2)) =
        ![m, stdSimplex.vertex 1] := List.ofFn_inj.1 rfl
    have h₁ : (Fin.cons m (Fin.removeNth 1 stdSimplex.vertex) : Fin 2 → stdSimplex ℝ (Fin 2)) =
        ![m, stdSimplex.vertex 0] := List.ofFn_inj.1 rfl
    rw [identity, subdivision_single, LinearChain.boundary_single, Fin.sum_univ_two, ← hm]
    change cone m 0 (Finsupp.single (Fin.removeNth 0 stdSimplex.vertex) 1 +
      Finsupp.single (Fin.removeNth 1 stdSimplex.vertex) (-1)) = _
    rw [map_add, cone_single, cone_single, h₀, h₁, sub_eq_add_neg, ← Finsupp.single_neg]
  rw [subdivision, h, map_sub, alongChain_single, alongChain_single, ← hf, ← hg,
    LinearMap.sub_apply, along_single, along_single]

/-- If the interiors of a family of sets cover the space, every chain becomes small under repeated
subdivision. -/
theorem exists_subdivision_pow_mem {ι : Type*} {U : ι → Set X}
    (hU : ⋃ i, interior (U i) = Set.univ) (c : Chain L n) :
    ∃ N, (subdivision L n ^ N) c ∈ smallChains L U n :=
  (exists_subdivision_pow_mem_smallChains L hU c).imp fun N h => h N le_rfl

/-- For the constant system of the ring, subdivision is the subdivision of singular chains. -/
theorem subdivision_constant (c : Chain (constant X (ModuleCat.of R R)) n) :
    (trivialIso R X).hom.f n (subdivision (constant X (ModuleCat.of R R)) n c) =
      SingularChain.subdivision R X n ((trivialIso R X).hom.f n c) :=
  trivialEquiv_subdivision c

/-- For the constant system of the ring, the operator `T` is the one on singular chains. -/
theorem subdivisionHomotopy_constant (c : Chain (constant X (ModuleCat.of R R)) n) :
    (trivialIso R X).hom.f (n + 1) (subdivisionHomotopy (constant X (ModuleCat.of R R)) n c) =
      SingularChain.subdivisionHomotopy R X n ((trivialIso R X).hom.f n c) :=
  trivialEquiv_subdivisionHomotopy c

end Published2.LocalCoefficients.Tests
