/-
Tests for the complements of cells and spheres.
-/
import Canon.AlgebraicTopology.HomologySphere.Sanity
import Canon.Lemmas.SingularHomology.Rank
import Canon.Published2.InvarianceOfDomain.Cells.Sanity
import Canon.Published2.InvarianceOfDomain.Complements

/-!
# Tests for the complements of cells and spheres

The theorems on the complements of embedded discs and spheres in the sphere, the reduction to the
complements of points, and spaces without the properties: Euclidean space and the one-point space.
-/

namespace Published2.InvarianceOfDomain.ComplementsSanity

open AlgebraicTopology CategoryTheory Metric Module Set Topology

universe u

/-- If the points of a Hausdorff space have acyclic complements, then so have all cells. -/
theorem hasAcyclicComplement_of_singleton {S : Type u} [TopologicalSpace S] [T2Space S]
    (h : ∀ x : S, HasAcyclicComplement {x}) {k : ℕ} {D : Set S} (hD : IsCell k D) :
    HasAcyclicComplement D := by
  let M : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)
  have : Nontrivial M := inferInstanceAs (Nontrivial (ULift.{u} ℤ))
  have hpt : ∀ x : S, SingularHomology.IsAcyclic M ({x}ᶜ : Set S) := fun x =>
    ⟨isPathConnected_iff_pathConnectedSpace.2 (HasHomologyOfPoint.pathConnectedSpace ℤ (h x)),
      fun i hi =>
        have := ((hasHomologyOfPoint_iff ℤ _).1 (h x)).2 i hi
        ModuleCat.isZero_of_subsingleton (singularHomology ℤ i ↥({x}ᶜ : Set S))⟩
  obtain ⟨f, hf, rfl⟩ := CellsSanity.isCell_iff_exists_isEmbedding.1 hD
  obtain ⟨e⟩ := Metric.nonempty_homeomorph_closedBall_cube (EuclideanSpace ℝ (Fin k)) (m := k)
    (by simp)
  have h' := SingularHomology.isAcyclic_compl_range_of_homeomorph_cube M hpt e ⟨f, hf.continuous⟩
    hf.injective
  have := h'.pathConnectedSpace
  exact (hasHomologyOfPoint_iff ℤ _).2 ⟨singularHomology_zero_of_pathConnectedSpace ℤ _,
    fun i hi => ModuleCat.subsingleton_of_isZero (h'.2 i hi)⟩

/-- **The complement of a disc in a sphere** has the homology of a point. -/
theorem hasAcyclicComplement_of_isCell {n k : ℕ}
    {D : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)} (hD : IsCell k D) :
    HasAcyclicComplement D :=
  hasAcyclicComplement_of_singleton (fun x =>
    have := Metric.contractibleSpace_sphere_compl_singleton x
    hasHomologyOfPoint_of_contractibleSpace ℤ _) hD

private theorem nonempty_prod_equiv_bool {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (e : A ≃ₗ[R] R) (f : B ≃ₗ[R] R) :
    Nonempty ((A × B) ≃ₗ[R] (Bool →₀ R)) :=
  ⟨((e.prodCongr f).trans (LinearEquiv.finTwoArrow R R).symm).trans
    ((LinearEquiv.funCongrLeft R R finTwoEquiv.symm).trans
      (Finsupp.linearEquivFunOnFinite R R Bool).symm)⟩

/-- **The complement of a `k`-sphere in the `n`-sphere**, `k < n`, has the homology of the sphere of
dimension `n - k - 1`. -/
theorem hasSphericalComplement_of_isSphere {n k : ℕ} (hk : k < n)
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)} (hK : IsSphere k K) :
    HasSphericalComplement (n - k - 1) K := by
  obtain ⟨m, hmn⟩ : ∃ m, m + k + 1 = n := ⟨n - k - 1, by omega⟩
  rw [show n - k - 1 = m by omega]
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have hne : Kᶜ.Nonempty := by
    rw [nonempty_compl]
    intro hu
    have := CellsSanity.isSphere_dim_unique (hu ▸ hK) ⟨Homeomorph.Set.univ S⟩
    omega
  obtain ⟨γ, hγ, rfl⟩ := CellsSanity.isSphere_iff_exists_isEmbedding.1 hK
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have : Nontrivial M := inferInstanceAs (Nontrivial (ULift.{0} ℤ))
  have hM : ¬ Limits.IsZero M := fun h => not_subsingleton M (ModuleCat.subsingleton_of_isZero h)
  have hpt : ∀ x : S, SingularHomology.IsAcyclic M ({x}ᶜ : Set S) := fun x =>
    have := Metric.contractibleSpace_sphere_compl_singleton x
    SingularHomology.isAcyclic_of_contractibleSpace M _
  have h := SingularHomology.isSphereLike_range_sphere M hpt (k + 1)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k + 1)) ⟨γ, hγ.continuous⟩ hγ.injective
  have hpos : ∀ i, i ≠ 0 → i ≠ m → Subsingleton (singularHomology ℤ i ↥(range γ)ᶜ) := by
    intro i hi him
    obtain ⟨e⟩ := h.nonempty_iso hi
    have : Subsingleton (singularHomology ℤ (i + (k + 1)) S) :=
      singularHomology_sphere_of_ne ℤ (by omega) (by omega)
    exact Equiv.subsingleton (β := singularHomology ℤ (i + (k + 1)) S) e.toLinearEquiv.toEquiv
  obtain ⟨eS⟩ : Nonempty (singularHomology ℤ n S ≃ₗ[ℤ] ℤ) :=
    singularHomology_sphere_self ℤ (by omega)
  rcases eq_or_ne m 0 with rfl | hm
  · -- a sphere of codimension one separates
    obtain rfl : k + 1 = n := by omega
    refine (hasHomologyOfSphere_zero_iff ℤ _).2 ⟨?_, fun i hi => hpos i hi hi⟩
    have hG : SingularHomology.IsReducedHomology M (univ : Set S) (0 + (k + 1))
        (singularHomology ℤ (k + 1) S) := by
      rw [Nat.zero_add]
      exact SingularHomology.isReducedHomology_univ_succ M k
    obtain ⟨e⟩ := (h.isReducedHomology 0 _ hG).nonempty_iso_biprod hne
    exact (nonempty_prod_equiv_bool eS ULift.moduleEquiv).map
      fun f => (e ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.trans f
  · refine (hasHomologyOfSphere_iff ℤ hm _).2 ⟨?_, ?_, hpos⟩
    · have : Subsingleton (singularHomology ℤ (k + 1) S) :=
        singularHomology_sphere_of_ne ℤ (by omega) (by omega)
      have := h.mono_singularHomology₀ε
        (ModuleCat.isZero_of_subsingleton (singularHomology ℤ (k + 1) S))
      have : Nonempty ↥(range γ)ᶜ := hne.to_subtype
      have : PathConnectedSpace ↥(range γ)ᶜ :=
        pathConnectedSpace_of_mono_singularHomology₀ε (TopCat.of ↥(range γ)ᶜ) hM
      exact singularHomology_zero_of_pathConnectedSpace ℤ _
    · obtain ⟨e⟩ := h.nonempty_iso hm
      rw [show m + (k + 1) = n by omega] at e
      exact ⟨e.toLinearEquiv.trans eS⟩

/-- **Jordan–Brouwer separation**: the complement of a sphere of dimension `n` in the sphere of
dimension `n + 1` has two path components, since it has the homology of the sphere with two
points. -/
theorem nonempty_zerothHomotopy_compl_equiv {S : Type u} [TopologicalSpace S] {K : Set S}
    (h : HasSphericalComplement 0 K) : Nonempty (ZerothHomotopy ↥Kᶜ ≃ Bool) := by
  obtain ⟨e⟩ := nonempty_zerothHomotopy_equiv ℤ
    ((h 0).some.trans (hasHomologyOfSphere_zero_bool ℤ 0).some.symm)
  exact ⟨e.trans (zerothHomotopyEquivOfTotallyDisconnected Bool).symm⟩

/-- A point of a Euclidean space has a spherical complement. -/
theorem hasSphericalComplement_zero (d : ℕ) :
    HasSphericalComplement d ({0} : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
  hasHomologyOfSphere_compl_zero ℤ d

/-- A point of a Euclidean space has no acyclic complement. -/
theorem not_hasAcyclicComplement_zero (d : ℕ) :
    ¬ HasAcyclicComplement ({0} : Set (EuclideanSpace ℝ (Fin (d + 1)))) := fun h =>
  not_hasHomologyOfSphere_of_hasHomologyOfPoint ℤ d h (hasHomologyOfSphere_compl_zero ℤ d)

/-- A cell in a sphere has no spherical complement. -/
theorem not_hasSphericalComplement_of_isCell {n k d : ℕ}
    {D : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)} (hD : IsCell k D) :
    ¬ HasSphericalComplement d D :=
  not_hasHomologyOfSphere_of_hasHomologyOfPoint ℤ d (hasAcyclicComplement_of_isCell hD)

/-- The complement of the whole space is empty, so it is neither acyclic nor spherical. -/
theorem not_complement_univ {S : Type} [TopologicalSpace S] (d : ℕ) :
    ¬ HasAcyclicComplement (univ : Set S) ∧ ¬ HasSphericalComplement d (univ : Set S) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨x, hx⟩⟩ := (HasHomologyOfPoint.pathConnectedSpace ℤ h).nonempty
    exact hx (mem_univ x)
  · rw [HasSphericalComplement, compl_univ] at h
    exact not_hasHomologyOfSphere_empty ℤ _ ((hasHomologyOfSphere_congr ℤ
      (Homeomorph.empty : (∅ : Set S) ≃ₜ Empty)).1 h)

end Published2.InvarianceOfDomain.ComplementsSanity
