import Canon.Lemmas.ConfigurationSpace.ConfigurationCohomology
import Canon.Published3.AlgebraicTopology.TurnClass
import Canon.Published3.ConfigurationSpace.FadellNeuwirth

/-!
# The cohomology of the configurations of the plane, one point at a time

By the theorem of Leray and Hirsch the cohomology of a fibre bundle is free over that of its base
when some classes restrict to bases of the cohomology of the fibres: a map given by these classes is
bijective.  Forgetting the last of `n + 1` distinct points of the plane is such a bundle.  Its
fibres, the plane without `n` points, have as a basis of their cohomology the class `1` and the
classes of the turns of the last point around the others.

## Main definitions

* `Published3.lerayHirschMap R p c`: the map of Leray and Hirsch.
* `Published3.ConfigurationSpace.cohomologySplitting R n k`: the cohomology of the configurations
  of `n + 1` points in degree `k + 1`, as a sum of groups of those of `n` points.
-/

universe u

open AlgebraicTopology DirectSum

noncomputable section

namespace Published3

variable (R : Type*) [CommRing R]

/-- The **map of Leray and Hirsch** for a continuous map `p : E → B` and classes `c j` in the groups
`H^(d j)(E; R)`: the `R`-linear map `(b_j) ↦ ∑ j, p^* b_j ⌣ c_j` to `H^*(E; R)` from the direct sum
of copies of `H^*(B; R)`, one for each index `j`.

See more: Miller, Lectures on Algebraic Topology, Theorem 71.5
Convention: `p` is any map. A standard treatment has a fibre bundle with classes that restrict to a basis of `H^*(F; R)` for every fibre `F`, and writes the direct sum as `H^*(B; R) ⊗ H^*(F; R)`. -/
def lerayHirschMap {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B))
    {ι : Type*} {d : ι → ℕ} (c : (j : ι) → singularCohomologyB R E R (d j)) :
    (ι →₀ ⨁ k, singularCohomologyB R B R k) →ₗ[R] ⨁ k, singularCohomologyB R E R k :=
  Finsupp.lsum R fun j => DirectSum.toModule R ℕ _ fun k =>
    DirectSum.lof R ℕ (fun k => singularCohomologyB R E R k) (k + d j) ∘ₗ
      (cupProductB (LinearMap.mul R R)).flip (c j) ∘ₗ singularCohomologyB.map R R k p

namespace ConfigurationSpace

/-- The map `(a, b) ↦ p^* a + ∑ j, p^* b_j ⌣ ω_j`, where `p` forgets the last of `n + 1` points and
`ω_j` counts the turns of the last point around the `j`-th one. -/
private def addPointMap (n k : ℕ) :
    (singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R (k + 1) ×
        (Fin n → singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R k)) →ₗ[R]
      singularCohomologyB R (TopCat.configurationSpace (Fin (n + 1)) ℂ) R (k + 1) :=
  let ω (j : Fin n) := turnClass R
    (⟨fun z => z.1 (Fin.last n) - z.1 j.castSucc, ((continuous_apply (Fin.last n)).comp
      continuous_subtype_val).sub ((continuous_apply j.castSucc).comp continuous_subtype_val)⟩ :
      C(TopCat.configurationSpace (Fin (n + 1)) ℂ, ℂ))
    fun z => sub_ne_zero.2 fun h => (Fin.castSucc_lt_last j).ne' (z.2 h)
  (singularCohomologyB.map R R (k + 1) (forgetLast ℂ n)).coprod
    (∑ j, (cupProductB (LinearMap.mul R R)).flip (ω j) ∘ₗ
      singularCohomologyB.map R R k (forgetLast ℂ n) ∘ₗ LinearMap.proj j)

/-- The theorem of Leray and Hirsch for the projection that forgets the last point. -/
private theorem bijective_addPointMap (n k : ℕ) : Function.Bijective (addPointMap R n k) := by
  have e : addPointMap R n k = ConfigurationSpace.addPointDegree R n k := by
    rw [addPointMap, ConfigurationSpace.addPointDegree]
    simp only [ConfigurationSpace.pairClass_of_ne R (n + 1) (Fin.castSucc_lt_last _).ne']
    rfl
  rw [e]
  exact ConfigurationSpace.bijective_addPointDegree R n k

/-- The **splitting of the cohomology** of the ordered configurations `F_n` of `n` distinct points
of the plane when a point is added: the isomorphism
`H^(k+1)(F_(n+1); R) ≃ H^(k+1)(F_n; R) ⊕ H^k(F_n; R)^n` under which `(a, b_1, …, b_n)` corresponds
to `p^* a + ∑ j, p^* b_j ⌣ ω_j`.  Here `p : F_(n+1) → F_n` forgets the last point, and the class
`ω_j` of degree one counts the turns of the last point around the `j`-th one.

See more: standard textbooks
Convention: `ω_j` stands on the right of the cup product; `R` is any commutative ring. -/
def cohomologySplitting (n k : ℕ) :
    singularCohomologyB R (TopCat.configurationSpace (Fin (n + 1)) ℂ) R (k + 1) ≃ₗ[R]
      singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R (k + 1) ×
        (Fin n → singularCohomologyB R (TopCat.configurationSpace (Fin n) ℂ) R k) :=
  (LinearEquiv.ofBijective (addPointMap R n k) (bijective_addPointMap R n k)).symm

end ConfigurationSpace

end Published3
