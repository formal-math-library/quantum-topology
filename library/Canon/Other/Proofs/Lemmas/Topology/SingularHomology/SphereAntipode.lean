import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EuclideanDegree
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SphereReflection
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The antipodal map of an even sphere and independent fields

The antipodal map of a sphere of positive even dimension is minus the identity on top homology.
So a map to a punctured space of odd dimension with a second map independent of it at each point,
being homotopic to its opposite, has degree zero on every cycle.

## Main results

* `Canon.reducedMap_reflection`
* `Canon.reducedMap_antipode`
* `Canon.reducedMap_eq_zero_of_linearIndependent`
* `Canon.degreeAt_eq_zero_of_linearIndependent`
-/

noncomputable section

open Metric Set Module
open scoped RealInnerProductSpace

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}

/-- A reflection of a sphere of positive dimension is minus the identity on top homology. -/
theorem reducedMap_reflection (hE : finrank ℝ E = m + 2) {v : E} (hv : ‖v‖ = 1)
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1))
    (hf : ∀ x : sphere (0 : E) 1, (f x : E) = (ℝ ∙ v)ᗮ.reflection (x : E))
    (a : ReducedHomology (sphere (0 : E) 1) (m + 1)) : reducedMap f (m + 1) a = -a := by
  obtain ⟨e₀⟩ := nonempty_singularHomology_sphere_equiv (E := E) (m := m) hE
  let e := (reducedHomologyEquiv (sphere (0 : E) 1) m).trans e₀
  let φ : ℤ →+ ℤ := (e.toAddMonoidHom.comp (reducedMap f (m + 1))).comp e.symm.toAddMonoidHom
  have hφ (k : ℤ) : φ k = k * φ 1 := by
    rw [← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]
  have hφe (b) : e (reducedMap f (m + 1) b) = e b * φ 1 := by
    rw [← hφ]
    simp [φ]
  have hff : f.comp f = ContinuousMap.id _ := ContinuousMap.ext fun x ↦ Subtype.ext (by
    rw [ContinuousMap.comp_apply, hf, hf, Submodule.reflection_reflection]; rfl)
  have hsq : φ 1 * φ 1 = 1 := by
    have := hφe (reducedMap f (m + 1) (e.symm 1))
    rw [← reducedMap_comp, hff, reducedMap_id, hφe, AddEquiv.apply_symm_apply, one_mul] at this
    exact this.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hsq with h | h
  · obtain ⟨b, hb⟩ := exists_singularHomologyMap_reflection_ne hE hv f hf
    refine absurd ?_ hb
    rw [← (reducedHomologyEquiv _ m).apply_symm_apply b, ← reducedHomologyEquiv_naturality]
    congr 1
    exact e.injective (by rw [hφe, h, mul_one])
  · exact e.injective (by rw [hφe, h, map_neg, mul_neg, mul_one])

/-- The antipodal map of a sphere of positive even dimension is minus the identity on top
homology. -/
theorem reducedMap_antipode (hE : finrank ℝ E = m + 2) (hodd : Odd (finrank ℝ E))
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) (hf : ∀ x, (f x : E) = -(x : E))
    (a : ReducedHomology (sphere (0 : E) 1) (m + 1)) : reducedMap f (m + 1) a = -a := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (x := (0 : E)).2 zero_le_one
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
  let R := (ℝ ∙ v)ᗮ.reflection
  have hR (x : sphere (0 : E) 1) : R x ∈ sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.2 ((R.norm_map _).trans (mem_sphere_zero_iff_norm.1 x.2))
  let S : C(sphere (0 : E) 1, sphere (0 : E) 1) :=
    ⟨fun x ↦ ⟨R x, hR x⟩, (R.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let L : E →L[ℝ] E := -(R.toContinuousLinearEquiv : E →L[ℝ] E)
  have hdet : 0 < L.det := by
    show 0 < LinearMap.det (-R.toLinearMap)
    have hK : finrank ℝ ((ℝ ∙ v)ᗮᗮ : Submodule ℝ E) = 1 := by
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (ne_of_mem_sphere hv one_ne_zero)]
    rw [← neg_one_smul ℝ R.toLinearMap, LinearMap.det_smul, Submodule.det_reflection, hK,
      hodd.neg_one_pow]
    norm_num
  let ι : C(sphere (0 : E) 1, {w : E // w ≠ 0}) :=
    ⟨fun u ↦ ⟨u, ne_of_mem_sphere u.2 one_ne_zero⟩, continuous_subtype_val.subtype_mk _⟩
  let F : C(sphere (0 : E) 1, {w : E // w ≠ 0}) := ι.comp (f.comp S)
  have hhom : (f.comp S).Homotopic (ContinuousMap.id _) := by
    have key := (ContinuousMap.Homotopic.refl (unitSphereRetraction E)).comp
      (homotopic_of_det_pos L hdet F ι (fun u ↦ by simp [F, ι, L, S, R, hf]) fun u ↦ rfl)
    have hret (g : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
        (unitSphereRetraction E).comp (ι.comp g) = g :=
      ContinuousMap.ext fun u ↦ Subtype.ext (by
        simp [ι, mem_sphere_zero_iff_norm.1 (g u).2])
    rwa [hret, show ι = ι.comp (ContinuousMap.id _) from rfl, hret] at key
  have h := DFunLike.congr_fun (reducedMap_eq_of_homotopic (n := m + 1) hhom) (-a)
  rw [reducedMap_comp, reducedMap_id, reducedMap_reflection hE hv1 S (fun _ ↦ rfl), neg_neg] at h
  exact h

/-- A map to a punctured space of odd dimension with a second map independent of it at each point
kills homology in the top degree of the sphere. -/
theorem reducedMap_eq_zero_of_linearIndependent {X : Type} [TopologicalSpace X]
    (hE : finrank ℝ E = m + 2) (hodd : Odd (finrank ℝ E)) (f : C(X, {v : E // v ≠ 0}))
    (g : C(X, E)) (hfg : ∀ x, LinearIndependent ℝ ![(f x : E), g x])
    (a : ReducedHomology X (m + 1)) :
    reducedMap ((unitSphereRetraction E).comp f) (m + 1) a = 0 := by
  let g' : C(X, {v : E // v ≠ 0}) := ⟨fun x ↦ ⟨g x, (hfg x).ne_zero 1⟩, g.continuous.subtype_mk _⟩
  let f' : C(X, {v : E // v ≠ 0}) :=
    ⟨fun x ↦ ⟨-(f x : E), neg_ne_zero.2 (f x).2⟩,
      ((continuous_subtype_val.comp f.continuous).neg).subtype_mk _⟩
  let A : C(sphere (0 : E) 1, sphere (0 : E) 1) :=
    ⟨fun u ↦ -u, continuous_neg⟩
  have hne (x : X) {p q : ℝ} (h : p • (f x : E) + q • g x = 0) : p = 0 ∧ q = 0 :=
    LinearIndependent.pair_iff.1 (hfg x) p q h
  have h₁ : f.Homotopic g' := homotopic_of_forall_segment _ _ fun x t h ↦ by
    obtain ⟨h₀, h₁⟩ := hne x h
    linarith
  have h₂ : g'.Homotopic f' := homotopic_of_forall_segment _ _ fun x t h ↦ by
    obtain ⟨h₀, h₁⟩ := hne x (p := -(t : ℝ)) (q := 1 - (t : ℝ))
      (by simpa [g', f', add_comm] using h)
    linarith
  have heq := reducedMap_eq_of_homotopic (n := m + 1)
    ((ContinuousMap.Homotopic.refl (unitSphereRetraction E)).comp (h₁.trans h₂))
  rw [show (unitSphereRetraction E).comp f' = A.comp ((unitSphereRetraction E).comp f) from
    ContinuousMap.ext fun x ↦ Subtype.ext (by simp [A, f'])] at heq
  have ha := DFunLike.congr_fun heq a
  rw [reducedMap_comp A, reducedMap_antipode hE hodd A (fun _ ↦ rfl)] at ha
  obtain ⟨e⟩ := (reducedHomology_sphere (m + 1) E hE).1
  have h0 := congrArg e ha
  rw [map_neg] at h0
  exact e.injective (by rw [map_zero]; omega)

/-- A chain of a Euclidean space of odd dimension whose boundary is the image of a cycle by a map
that has a second map independent of it at each point has degree zero at the origin. -/
theorem degreeAt_eq_zero_of_linearIndependent {X : Type} [TopologicalSpace X] (hodd : Odd (m + 2))
    (f g : C(X, EuclideanSpace ℝ (Fin (m + 2)))) (hfg : ∀ x, LinearIndependent ℝ ![f x, g x])
    {z : singularChains X (m + 1)} (hz : singularBoundary X m z = 0)
    {w : singularChains (EuclideanSpace ℝ (Fin (m + 2))) (m + 2)}
    (hw : singularBoundary _ (m + 1) w = pushChain f (m + 1) z) :
    degreeAt 0 w = 0 := by
  have hf0 (x : X) : f x ≠ 0 := (hfg x).ne_zero 0
  let f' : C(X, ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 2))))) :=
    ⟨fun x ↦ ⟨f x, hf0 x⟩, f.continuous.subtype_mk _⟩
  let f'' : C(X, {v : EuclideanSpace ℝ (Fin (m + 2)) // v ≠ 0}) :=
    ⟨fun x ↦ ⟨f x, hf0 x⟩, f.continuous.subtype_mk _⟩
  have hzc : z ∈ reducedCycles X (m + 1) := hz
  have hy : pushChain (subtypeInclusion ({0}ᶜ : Set _)) (m + 1) (pushChain f' (m + 1) z) =
      singularBoundary _ (m + 1) w := by
    rw [hw, ← pushChain_comp]
    rfl
  have hcyc : IsCycleAway {0} w := isCycleAway_succ.2 (by
    rw [← hy]; exact pushChain_mem _ (fun p ↦ p.2) _)
  rw [degreeAt_eq hcyc hy (pushChain_mem_reducedCycles f' hzc),
    show reducedClass ⟨_, pushChain_mem_reducedCycles f' hzc⟩ =
      reducedMap f' (m + 1) (reducedClass ⟨z, hzc⟩) from rfl, ← reducedMap_comp,
    show (directionFrom 0).comp f' = (unitSphereRetraction _).comp f'' from
      ContinuousMap.ext fun x ↦ Subtype.ext (by simp [directionFrom, f', f'']),
    reducedMap_eq_zero_of_linearIndependent finrank_euclideanSpace_fin
      (by rwa [finrank_euclideanSpace_fin]) f'' g hfg, map_zero]

end Canon

end
