/-
Tests for the winding cochains of the coordinates of a torus and their cup products.
-/
import Canon.Lemmas.AlgebraicTopology.TorusCup
import Canon.Lemmas.Bordism.BoundaryConvention
import Canon.Lemmas.Duality.Support
import Canon.Published2.FlatTorus.CoordinateCochain

/-!
# Tests for the cochains `dxᵢ` and `dxᵢ ∧ dxⱼ` of a torus

The value of a winding cochain does not depend on a choice; its values on straight segments, and
the values of the cup products on straight triangles; both are cocycles; the cup products are
antisymmetric up to coboundaries, and take the value one on the fundamental cycles of the torus of
dimension two.
-/

namespace Published2.FlatTorus.CoordinateCochainSanity

open AlgebraicTopology CategoryTheory Simplicial

variable {d : ℕ}

/-- Property. The value of the winding cochain on a singular simplex `σ` is the difference of the
end values of every continuous real function whose class modulo one is the `i`-th coordinate of
`σ`. -/
theorem windingCochain_apply (i : Fin d)
    (σ : (TopCat.toSSet.obj (TopCat.of (Manifold.FlatTorus d))) _⦋1⦌)
    (x : C(stdSimplex ℝ (Fin 2), ℝ))
    (hx : ∀ s, (x s : UnitAddCircle) = SingularSimplex.toMap σ s i) :
    windingCochain i σ = x (stdSimplex.vertex 1) - x (stdSimplex.vertex 0) := by
  exact lift_sub_eq (fun s => (Classical.choose_spec
    (exists_coordinate_lift i (SingularSimplex.toMap σ)) s).trans (hx s).symm) _ _

/-- Along a singular triangle of the torus the coordinates have continuous real representatives,
and the winding cochains of its faces are differences of their values at the vertices. -/
private theorem exists_vertex_values
    (σ : (TopCat.toSSet.obj (TopCat.of (Manifold.FlatTorus d))) _⦋2⦌) :
    ∃ x : Fin 3 → Fin d → ℝ, ∀ (i : Fin d) (k : Fin 3),
      windingCochain i ((TopCat.toSSet.obj (TopCat.of (Manifold.FlatTorus d))).δ k σ) =
        x (k.succAbove 1) i - x (k.succAbove 0) i := by
  choose y hy using fun i => exists_coordinate_lift i (SingularSimplex.toMap σ)
  refine ⟨fun k i => y i (stdSimplex.vertex k), fun i k => ?_⟩
  rw [windingCochain_apply i _ ((y i).comp
    ⟨stdSimplex.map k.succAbove, stdSimplex.continuous_map _⟩) fun s => ?_]
  · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex]
  · rw [SingularSimplex.toMap_δ_apply]
    exact hy i _

/-- Value. On the projection of the straight segment of `ℝᵈ` from `a` to `b` the winding cochain
of the `i`-th coordinate is `bᵢ - aᵢ`. -/
theorem windingCochain_seg (i : Fin d) (a b : EuclideanSpace ℝ (Fin d)) :
    windingCochain i (SingularSimplex.seg (Manifold.FlatTorus.projMap d) a b) = b i - a i := by
  rw [windingCochain_apply i _ ⟨fun s => SingularSimplex.affine ![a, b] s i,
    (EuclideanSpace.proj i).continuous.comp (SingularSimplex.affine ![a, b]).continuous⟩
    fun s => ?_]
  · simp [SingularSimplex.affine_apply]
  · rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
    rfl

/-- Property. The winding cochains are cocycles. -/
theorem windingCochain_mem_cocycles (i : Fin d) :
    windingCochain i ∈ singularCocyclesB ℝ (Manifold.FlatTorus d) ℝ 1 := by
  refine mem_singularCocycles.2 (funext fun σ => ?_)
  obtain ⟨x, hx⟩ := exists_vertex_values σ
  rw [singularCoboundary_apply, Fin.sum_univ_three, hx, hx, hx]
  simp [Fin.succAbove]

/-- Value. On the projection of the straight triangle of `ℝᵈ` with vertices `a`, `b`, `c` the
cup product of the winding cochains of `i` and `j` is `(bᵢ - aᵢ) (cⱼ - bⱼ)`. -/
theorem windingPairCochain_tri (i j : Fin d) (a b c : EuclideanSpace ℝ (Fin d)) :
    windingPairCochain i j (SingularSimplex.tri (Manifold.FlatTorus.projMap d) a b c) =
      (b i - a i) * (c j - b j) := by
  rw [windingPairCochain]
  erw [TorusCup.cochainCup_one_one_apply]
  rw [SingularSimplex.δ_two_tri, SingularSimplex.δ_zero_tri, windingCochain_seg,
    windingCochain_seg, LinearMap.mul_apply']

/-- Property. The cup products of the winding cochains are cocycles. -/
theorem windingPairCochain_mem_cocycles (i j : Fin d) :
    windingPairCochain i j ∈ singularCocyclesB ℝ (Manifold.FlatTorus d) ℝ 2 :=
  cochainCup_mem_singularCocycles _ (windingCochain_mem_cocycles i) (windingCochain_mem_cocycles j)

/-- Property. The classes of the cup products are antisymmetric: `dxᵢ ∧ dxⱼ = - dxⱼ ∧ dxᵢ`. -/
theorem windingPairCochain_add_swap_mem_coboundaries (i j : Fin d) :
    windingPairCochain i j + windingPairCochain j i ∈
      singularCoboundariesB ℝ (Manifold.FlatTorus d) ℝ 2 := by
  refine mem_singularCoboundaries_succ.2
    ⟨fun σ => -(windingCochain i σ * windingCochain j σ), funext fun σ => ?_⟩
  obtain ⟨x, hx⟩ := exists_vertex_values σ
  rw [singularCoboundary_apply, Fin.sum_univ_three, Pi.add_apply, windingPairCochain,
    windingPairCochain]
  erw [TorusCup.cochainCup_one_one_apply, TorusCup.cochainCup_one_one_apply]
  simp only [hx, LinearMap.mul_apply']
  simp [Fin.succAbove]
  ring

/-- Property. The class of `dxᵢ ∧ dxᵢ` is zero. -/
theorem windingPairCochain_self_mem_coboundaries (i : Fin d) :
    windingPairCochain i i ∈ singularCoboundariesB ℝ (Manifold.FlatTorus d) ℝ 2 := by
  have h := (singularCoboundariesB ℝ (Manifold.FlatTorus d) ℝ 2).smul_mem (1 / 2 : ℝ)
    (windingPairCochain_add_swap_mem_coboundaries i i)
  rwa [← two_smul ℝ, smul_smul, one_div_mul_cancel two_ne_zero, one_smul] at h

/-- Value. On every fundamental cycle of the torus of dimension two, with its standard orientation,
the class of `dx₀ ∧ dx₁` takes the value one. -/
theorem linearCombination_windingPairCochain
    {y : singularChain (Manifold.FlatTorus 2) 2}
    (hy : Manifold.IsFundamentalCycle (Manifold.FlatTorus.orientation 2) y) :
    Finsupp.linearCombination ℤ (windingPairCochain (0 : Fin 2) 1) y = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : singularChain (Manifold.FlatTorus 2) 3,
      singularChainBoundary (Manifold.FlatTorus 2) 3 a = y - Manifold.FlatTorus.fundamentalCycle :=
    BordismB.flatTorus.exists_boundary_eq_sub
      Manifold.FlatTorus.isFundamentalCycle_fundamentalCycle hy
  have h0 : Finsupp.linearCombination ℤ (windingPairCochain (0 : Fin 2) 1)
      (singularChainBoundary (Manifold.FlatTorus 2) 3 a) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ℝ),
      mem_singularCocycles.1 (windingPairCochain_mem_cocycles 0 1), Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  have h1 : Finsupp.linearCombination ℤ (windingPairCochain (0 : Fin 2) 1)
      Manifold.FlatTorus.fundamentalCycle = 1 := by
    rw [windingPairCochain, Manifold.FlatTorus.linearCombination_cochainCup_fundamentalCycle,
      windingCochain_seg, windingCochain_seg, windingCochain_seg, windingCochain_seg]
    simp [Manifold.FlatTorus.pt_apply_zero, Manifold.FlatTorus.pt_apply_one]
  rw [← sub_add_cancel y Manifold.FlatTorus.fundamentalCycle, ← ha, map_add, h0, h1, zero_add]

end Published2.FlatTorus.CoordinateCochainSanity
