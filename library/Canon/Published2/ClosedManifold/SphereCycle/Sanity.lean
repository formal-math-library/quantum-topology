/-
Tests for the fundamental cycle of the sphere given by a simplex around the origin.
-/
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Published2.ClosedManifold.SphereCycle

/-!
# Tests for the fundamental cycle of the sphere given by a simplex

* The chain is the alternating sum of the facets of the simplex, projected to the sphere.
* For the vertices `-(e₀ + ⋯ + eₙ), e₀, …, eₙ` it is the chain of the sphere, triangulated as the
  boundary of a simplex.  On the two points of `S⁰` it is the sign of the point.
* Two simplices give cycles that differ by a boundary, and for `n ≥ 1` every cycle of degree `n` is
  a multiple of this one up to a boundary.
* It is no fundamental cycle for the opposite orientation.
-/

namespace Published2.ClosedManifold.SphereCycleSanity

open AlgebraicTopology BordismB CategoryTheory Module Simplicial

variable {n : ℕ} {v : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))} {hv : Manifold.Surrounds v}
  {hdet : 0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (v ∘ Fin.succAbove 0)}

/-- Value. The chain is the sum of the facets opposite the vertices `vⱼ`, each projected to the
sphere along the rays from the origin and with the sign `(-1)ʲ`. -/
theorem sphereCycle_chain :
    ∃ σ : Fin (n + 2) → (TopCat.toSSet.obj (TopCat.of (sphere n).carrier)) _⦋n⦌,
      (∀ (j : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1))),
        (SingularSimplex.toMap (σ j) t :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).1 =
            ‖∑ i, t.1 i • v (j.succAbove i)‖⁻¹ • ∑ i, t.1 i • v (j.succAbove i)) ∧
      (sphereCycle v hv hdet).chain = ∑ j, Finsupp.single (σ j) ((-1) ^ (j : ℕ)) := by
  have h (j : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1))) :
      SingularSimplex.toMap (affSimplex (v ∘ j.succAbove)) t ≠ 0 := by
    rw [toMap_affSimplex]
    exact hv.sum_smul_succAbove_ne_zero finrank_euclideanSpace_fin j t
  refine ⟨fun j => radialSimplex (affSimplex (v ∘ j.succAbove)) (h j), fun j t => ?_,
    sphereBoundaryChain_eq_sum v h⟩
  refine (toMap_radialSimplex _ (h j) t).trans ?_
  rw [toMap_affSimplex]
  rfl

/-- Example. The simplex with the vertices `-(e₀ + ⋯ + eₙ), e₀, …, eₙ` gives the chain of the
triangulation of the sphere as the boundary of a simplex, oriented by the signs `(-1)ʲ`. -/
theorem sphereCycle_simplexVertex (n : ℕ) :
    ∃ hdet, (sphereCycle (Manifold.simplexVertex n) (Manifold.surrounds_simplexVertex n)
      hdet).chain = (Manifold.sphereTriangulationOrientation n).singularChain :=
  ⟨by rw [Manifold.det_simplexVertex_comp_succAbove_zero]; exact one_pos,
    (Manifold.singularChain_sphereTriangulationOrientation n).symm⟩

/-- Value. On the sphere `S⁰` the coefficient of a point of `ℝ` in the chain is the point itself, so
the chain is the point `1` minus the point `-1`. -/
theorem sphereCycle_zero {v : Fin 2 → EuclideanSpace ℝ (Fin 1)} {hv : Manifold.Surrounds v}
    {hdet : 0 < (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.det (v ∘ Fin.succAbove 0)}
    (τ : (TopCat.toSSet.obj (TopCat.of (sphere 0).carrier)) _⦋0⦌) (t : stdSimplex ℝ (Fin 1)) :
    (((sphereCycle v hv hdet).chain τ : ℤ) : ℝ) =
      (SingularSimplex.toMap τ t : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).1 0 := by
  classical
  obtain ⟨σ, hσ, h⟩ := sphereCycle_chain (v := v) (hv := hv) (hdet := hdet)
  have ht (s : stdSimplex ℝ (Fin 1)) : s.1 0 = 1 := by simpa using s.2.2
  have hst (s s' : stdSimplex ℝ (Fin 1)) : s = s' :=
    Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0, ht, ht])
  have h₁ : 0 < v 1 0 := by
    rw [Basis.det_apply, Matrix.det_fin_one] at hdet
    simpa [Basis.toMatrix_apply] using hdet
  have h₀ : v 0 0 < 0 := by
    obtain ⟨γ, hγ, h⟩ := hv.exists_pos
    have h' : γ 0 * v 0 0 + γ 1 * v 1 0 = 0 := by
      simpa [Fin.sum_univ_two] using congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) h
    have := hγ 0
    have := mul_pos (hγ 1) h₁
    by_contra hc
    have := mul_nonneg (hγ 0).le (not_lt.1 hc)
    linarith
  have hnorm (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
  have hσ₀ : (SingularSimplex.toMap (σ 0) t :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).1 0 = 1 := by
    rw [hσ, Fin.sum_univ_one, ht, one_smul, hnorm]
    simp [abs_of_pos h₁, h₁.ne']
  have hσ₁ : (SingularSimplex.toMap (σ 1) t :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).1 0 = -1 := by
    rw [hσ, Fin.sum_univ_one, ht, one_smul, hnorm]
    simp [abs_of_neg h₀, h₀.ne]
  have hext {ρ ρ' : (TopCat.toSSet.obj (TopCat.of (sphere 0).carrier)) _⦋0⦌}
      (h : (SingularSimplex.toMap ρ t : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).1 0 =
        (SingularSimplex.toMap ρ' t : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).1 0) :
      ρ = ρ' := by
    refine SingularSimplex.ext_toMap fun s => Subtype.ext ?_
    ext i
    rw [Subsingleton.elim (α := Fin 1) i 0, hst s t]
    exact h
  have hx : ‖(SingularSimplex.toMap τ t : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).1‖ = 1 :=
    mem_sphere_zero_iff_norm.1
      (SingularSimplex.toMap τ t : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).2
  have hne : σ 0 ≠ σ 1 := fun h => by
    rw [h, hσ₁] at hσ₀
    norm_num at hσ₀
  rw [h, Fin.sum_univ_two]
  rcases eq_or_eq_neg_of_abs_eq ((hnorm _).symm.trans hx) with hx | hx
  · rw [hx, hext (hx.trans hσ₀.symm)]
    simp [hne.symm]
  · rw [hx, hext (hx.trans hσ₁.symm)]
    simp [hne]

/-- Property. Two simplices around the origin give fundamental cycles that differ by a boundary. -/
theorem sphereCycle_unique {v' : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))}
    (hv' : Manifold.Surrounds v')
    (hdet' : 0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (v' ∘ Fin.succAbove 0)) :
    ∃ c : singularChain (sphere n).carrier (n + 1),
      singularChainBoundary (sphere n).carrier (n + 1) c =
        (sphereCycle v' hv' hdet').chain - (sphereCycle v hv hdet).chain :=
  (sphereCycle v hv hdet).isFundamentalCycle.exists_boundary_eq_sub
    (sphereCycle v' hv' hdet').isFundamentalCycle

/-- Property. For `n ≥ 1` every cycle of degree `n` of the sphere `Sⁿ` is a multiple of this cycle
up to a boundary. -/
theorem sphereCycle_generates {v : Fin (n + 3) → EuclideanSpace ℝ (Fin (n + 2))}
    {hv : Manifold.Surrounds v}
    {hdet : 0 < (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).toBasis.det (v ∘ Fin.succAbove 0)}
    {c : singularChain (sphere (n + 1)).carrier (n + 1)}
    (hc : singularChainBoundary (sphere (n + 1)).carrier (n + 1) c = 0) :
    ∃ (m : ℤ) (w : singularChain (sphere (n + 1)).carrier (n + 2)),
      singularChainBoundary (sphere (n + 1)).carrier (n + 2) w =
        c - m • (sphereCycle v hv hdet).chain :=
  haveI : ConnectedSpace (sphere (n + 1)).carrier :=
    Subtype.connectedSpace (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.succ_lt_succ n.succ_pos) 0 zero_le_one)
  (sphereCycle v hv hdet).isFundamentalCycle.exists_boundary_eq_sub_zsmul hc

/-- Non-example. For `n ≥ 1` the chain is no fundamental cycle for the opposite orientation. -/
theorem sphereCycle_not_neg {v : Fin (n + 3) → EuclideanSpace ℝ (Fin (n + 2))}
    {hv : Manifold.Surrounds v}
    {hdet : 0 < (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).toBasis.det (v ∘ Fin.succAbove 0)} :
    ¬ Manifold.IsFundamentalCycle (-(sphere (n + 1)).orientation)
      (sphereCycle v hv hdet).chain :=
  (sphereCycle v hv hdet).isFundamentalCycle.not_neg_orientation
    (x := (⟨EuclideanSpace.single 0 1, by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))
    BoundarylessManifold.isInteriorPoint

end Published2.ClosedManifold.SphereCycleSanity
