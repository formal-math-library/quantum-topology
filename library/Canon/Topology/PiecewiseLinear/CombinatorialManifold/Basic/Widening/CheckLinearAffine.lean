import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section

namespace Geometry.SimplicialComplex

open Set

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem exists_linearForm_eq_one_of_linearIndepOn {s : Set E} (hs : LinearIndepOn ℝ id s) :
    ∃ φ : E →ₗ[ℝ] ℝ, ∀ v ∈ s, φ v = 1 := by
  refine ⟨(Module.Basis.extend hs).sumCoords, fun v hv => ?_⟩
  have h := (Module.Basis.extend hs).sumCoords_self_apply
    (i := ⟨v, Module.Basis.subset_extend hs hv⟩)
  rwa [Module.Basis.extend_apply_self] at h

theorem eq_one_of_mem_convexHull {s : Set E} {φ : E →ₗ[ℝ] ℝ} (hφ : ∀ v ∈ s, φ v = 1) {x : E}
    (hx : x ∈ convexHull ℝ s) : φ x = 1 :=
  convexHull_min (t := φ ⁻¹' {1}) (fun v hv => hφ v hv) ((convex_singleton 1).linear_preimage φ)
    hx

theorem exists_affineMap_iff_exists_linearMap_of_eq_one {A S : Set E} (f : A → F)
    {φ : E →ₗ[ℝ] ℝ} (hφ : ∀ x ∈ S, φ x = 1) :
    (∃ g : E →ᵃ[ℝ] F, ∀ x : A, (x : E) ∈ S → f x = g x) ↔
      ∃ l : E →ₗ[ℝ] F, ∀ x : A, (x : E) ∈ S → f x = l x := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.linear + φ.smulRight (g 0), fun x hx => ?_⟩
    rw [hg x hx, LinearMap.add_apply, LinearMap.smulRight_apply, hφ x hx, one_smul]
    exact congrFun g.decomp x
  · rintro ⟨l, hl⟩
    exact ⟨l.toAffineMap, hl⟩

theorem exists_affineMap_iff_exists_linearMap_of_linearIndepOn {s : Finset E}
    (hs : LinearIndepOn ℝ id (s : Set E)) {A : Set E} (f : A → F) :
    (∃ g : E →ᵃ[ℝ] F, ∀ x : A, (x : E) ∈ convexHull ℝ (s : Set E) → f x = g x) ↔
      ∃ l : E →ₗ[ℝ] F, ∀ x : A, (x : E) ∈ convexHull ℝ (s : Set E) → f x = l x := by
  obtain ⟨φ, hφ⟩ := exists_linearForm_eq_one_of_linearIndepOn hs
  exact exists_affineMap_iff_exists_linearMap_of_eq_one f fun _ hx =>
    eq_one_of_mem_convexHull hφ hx

theorem exists_affineMap_eqOn_convexHull_iff_exists_linearMap {s : Finset E}
    (hs : LinearIndepOn ℝ id (s : Set E)) (f : E → F) :
    (∃ g : E →ᵃ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E))) ↔
      ∃ l : E →ₗ[ℝ] F, EqOn f l (convexHull ℝ (s : Set E)) := by
  have h := exists_affineMap_iff_exists_linearMap_of_linearIndepOn hs (A := univ)
    fun x => f x
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨l, hl⟩ := h.1 ⟨g, fun x hx => hg hx⟩
    exact ⟨l, fun x hx => hl ⟨x, mem_univ x⟩ hx⟩
  · rintro ⟨l, hl⟩
    obtain ⟨g, hg⟩ := h.2 ⟨l, fun x hx => hl hx⟩
    exact ⟨g, fun x hx => hg ⟨x, mem_univ x⟩ hx⟩

theorem forall_faces_exists_affineMap_iff_exists_linearMap (T : SimplicialComplex ℝ E)
    (hT : ∀ s ∈ T.faces, LinearIndepOn ℝ id (s : Set E)) {A : Set E} (f : A → F) :
    (∀ s ∈ T.faces, ∃ g : E →ᵃ[ℝ] F, ∀ x : A, (x : E) ∈ convexHull ℝ (s : Set E) → f x = g x) ↔
      ∀ s ∈ T.faces, ∃ l : E →ₗ[ℝ] F,
        ∀ x : A, (x : E) ∈ convexHull ℝ (s : Set E) → f x = l x :=
  forall₂_congr fun s hs => exists_affineMap_iff_exists_linearMap_of_linearIndepOn (hT s hs) f

theorem linearIndepOn_of_affineIndependent_of_eq_one {S : Set E}
    (hS : AffineIndependent ℝ ((↑) : S → E)) {φ : E →ₗ[ℝ] ℝ} (hφ : ∀ v ∈ S, φ v = 1) :
    LinearIndepOn ℝ id S := by
  rw [LinearIndepOn, linearIndependent_iff']
  intro t g hg i hi
  have hsum : ∑ j ∈ t, g j = 0 := by
    have h := congrArg φ hg
    simp only [map_sum, map_smul, id_eq, map_zero, smul_eq_mul] at h
    rwa [Finset.sum_congr rfl fun j _ => by rw [hφ j j.2, mul_one]] at h
  refine hS t g hsum ?_ i hi
  rw [Finset.weightedVSub_eq_linear_combination _ hsum]
  exact hg

theorem linearIndepOn_of_mem_faces_of_eq_one (T : SimplicialComplex ℝ E) {φ : E →ₗ[ℝ] ℝ}
    (hφ : ∀ x ∈ T.space, φ x = 1) {s : Finset E} (hs : s ∈ T.faces) :
    LinearIndepOn ℝ id (s : Set E) :=
  linearIndepOn_of_affineIndependent_of_eq_one (T.indep hs) fun v hv =>
    hφ v (T.subset_space hs hv)

theorem isPLMap_iff_exists_linearMap_of_eq_one (K : SimplicialComplex ℝ E) (f : K.space → F)
    {φ : E →ₗ[ℝ] ℝ} (hφ : ∀ x ∈ K.space, φ x = 1) :
    K.IsPLMap f ↔ K.faces.Finite ∧ ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧
      T.space = K.space ∧ ∀ s ∈ T.faces, ∃ l : E →ₗ[ℝ] F,
        ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → f x = l x := by
  refine and_congr_right fun _ => exists_congr fun T => and_congr_right fun _ =>
    and_congr_right fun hTK => forall₂_congr fun s hs => ?_
  exact exists_affineMap_iff_exists_linearMap_of_eq_one f fun x hx =>
    hφ x (hTK ▸ T.convexHull_subset_space hs hx)

theorem stdSimplex_sumCoords_eq_one (n : ℕ) :
    ∀ x ∈ (stdSimplex n).space,
      Finsupp.linearCombination ℝ (fun _ : Fin (n + 1) => (1 : ℝ)) x = 1 := by
  intro x hx
  obtain ⟨s, ⟨u, -, rfl⟩, hxs⟩ := (mem_space_iff (K := stdSimplex n)).1 hx
  refine eq_one_of_mem_convexHull (fun v hv => ?_) hxs
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  simp

theorem linearIndepOn_of_mem_faces_of_space_eq_stdSimplex (n : ℕ)
    (T : SimplicialComplex ℝ (Fin (n + 1) →₀ ℝ)) (hT : T.space = (stdSimplex n).space)
    {s : Finset (Fin (n + 1) →₀ ℝ)} (hs : s ∈ T.faces) :
    LinearIndepOn ℝ id (s : Set (Fin (n + 1) →₀ ℝ)) :=
  linearIndepOn_of_mem_faces_of_eq_one T (hT ▸ stdSimplex_sumCoords_eq_one n) hs

theorem isPLMap_stdSimplex_iff_exists_linearMap (n : ℕ) (f : (stdSimplex n).space → F) :
    (stdSimplex n).IsPLMap f ↔ (stdSimplex n).faces.Finite ∧
      ∃ T : SimplicialComplex ℝ (Fin (n + 1) →₀ ℝ), T.faces.Finite ∧
        T.space = (stdSimplex n).space ∧ ∀ s ∈ T.faces, ∃ l : (Fin (n + 1) →₀ ℝ) →ₗ[ℝ] F,
          ∀ x : (stdSimplex n).space,
            (x : Fin (n + 1) →₀ ℝ) ∈ convexHull ℝ (s : Set (Fin (n + 1) →₀ ℝ)) → f x = l x :=
  isPLMap_iff_exists_linearMap_of_eq_one _ f (stdSimplex_sumCoords_eq_one n)

theorem not_exists_linearMap_eqOn_const_one_zero :
    (∃ g : ℝ →ᵃ[ℝ] ℝ, EqOn (fun _ => (1 : ℝ)) g (convexHull ℝ ((({0} : Finset ℝ)) : Set ℝ))) ∧
      ¬ ∃ l : ℝ →ₗ[ℝ] ℝ, EqOn (fun _ => (1 : ℝ)) l (convexHull ℝ ((({0} : Finset ℝ)) : Set ℝ)) := by
  refine ⟨⟨AffineMap.const ℝ ℝ (1 : ℝ), fun _ _ => rfl⟩, ?_⟩
  rintro ⟨l, hl⟩
  have h0 : (0 : ℝ) ∈ convexHull ℝ ((({0} : Finset ℝ)) : Set ℝ) :=
    subset_convexHull ℝ _ (by simp)
  have h := hl h0
  simp at h

end Geometry.SimplicialComplex
