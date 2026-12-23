/-
Closed surfaces in 3-manifolds as proper submanifolds: slices of products and round spheres.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.Topology.Separating
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Closed surfaces inside 3-manifolds

Examples of proper 2-dimensional submanifolds of 3-dimensional spaces, with their topological
type and with the connectedness of their complement.

* The sphere `{u} × S²` in `S¹ × S²` is a proper 2-submanifold of genus zero whose complement is
  connected.
* The torus `(S¹ × S¹) × {u}` in the 3-torus is a proper 2-submanifold of genus one whose
  complement is connected.
* The unit sphere of `ℝ³` is a proper 2-submanifold of genus zero whose complement is not
  connected.
* A bicollared 2-sphere in a Hausdorff space is a proper 2-submanifold of genus zero.
-/

open Set Topology Metric

noncomputable section

namespace TopManifold

/-- The slice `{p} × Y` of a product, with the subspace topology, is homeomorphic to `Y`. -/
def singletonProdHomeomorph (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (p : X) :
    ↥(({p} : Set X) ×ˢ (univ : Set Y)) ≃ₜ Y where
  toFun q := q.1.2
  invFun y := ⟨(p, y), by simp⟩
  left_inv q := by
    obtain ⟨⟨a, b⟩, hq⟩ := q
    have ha : a = p := by simpa using hq
    subst ha
    rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The slice `Y × {p}` of a product, with the subspace topology, is homeomorphic to `Y`. -/
def prodSingletonHomeomorph (Y X : Type*) [TopologicalSpace Y] [TopologicalSpace X] (p : X) :
    ↥((univ : Set Y) ×ˢ ({p} : Set X)) ≃ₜ Y where
  toFun q := q.1.1
  invFun y := ⟨(y, p), by simp⟩
  left_inv q := by
    obtain ⟨⟨a, b⟩, hq⟩ := q
    have hb : b = p := by simpa using hq
    subst hb
    rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The unit sphere of `ℝ³` is a closed surface of genus zero. -/
theorem isOfType_sphere : Surface.IsOfType (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 0 0 :=
  Surface.isOfType_of_homeomorph_standard (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)

/-! ### The sphere `{u} × S²` in `S¹ × S²` -/

/-- The sphere `{u} × S²` is a proper 2-dimensional submanifold of `S¹ × S²`. -/
theorem isProperSubmanifold_singleton_prod_sphere (u : Circle) :
    IsProperSubmanifold 3 2
      (({u} : Set Circle) ×ˢ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
  isProperSubmanifold_singleton_prod_univ (k := 2) (m := 1) Circle _ u

/-- The sphere `{u} × S²` in `S¹ × S²` is a closed surface of genus zero. -/
theorem isOfType_singleton_prod_sphere (u : Circle) :
    Surface.IsOfType
      ↥(({u} : Set Circle) ×ˢ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) 0 0 0 :=
  isOfType_sphere.of_homeomorph (singletonProdHomeomorph _ _ u).symm

/-- The sphere `{u} × S²` does not separate `S¹ × S²`: its complement is connected. -/
theorem isConnected_compl_singleton_prod_sphere (u : Circle) :
    IsConnected
      (({u} : Set Circle) ×ˢ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))ᶜ := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    simp only [Fintype.card_fin]
    exact_mod_cast (by norm_num : 1 < 3)
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  exact Circle.isConnected_compl_singleton_prod_univ _ u

/-! ### The torus `(S¹ × S¹) × {u}` in the 3-torus -/

/-- The torus `(S¹ × S¹) × {u}` is a proper 2-dimensional submanifold of the 3-torus. -/
theorem isProperSubmanifold_torus_prod_singleton (u : Circle) :
    IsProperSubmanifold 3 2 ((univ : Set (Circle × Circle)) ×ˢ ({u} : Set Circle)) :=
  isProperSubmanifold_prod_singleton (k := 2) (m := 1) exists_chart_circle_prod_circle
    ⟨chartAt (EuclideanSpace ℝ (Fin 1)) u, mem_chart_source _ u⟩

/-- The torus `(S¹ × S¹) × {u}` in the 3-torus is a closed surface of genus one. -/
theorem isOfType_torus_prod_singleton (u : Circle) :
    Surface.IsOfType ↥((univ : Set (Circle × Circle)) ×ˢ ({u} : Set Circle)) 1 0 0 :=
  Surface.isOfType_torus.of_homeomorph (prodSingletonHomeomorph _ _ u).symm

/-- The torus `(S¹ × S¹) × {u}` does not separate the 3-torus: its complement is connected. -/
theorem isConnected_compl_torus_prod_singleton (u : Circle) :
    IsConnected ((univ : Set (Circle × Circle)) ×ˢ ({u} : Set Circle))ᶜ :=
  Circle.isConnected_compl_univ_prod_singleton _ u

/-! ### The unit sphere of `ℝⁿ⁺¹` -/

/-- The bicollar `(y, t) ↦ eᵗ y` of the unit sphere of `ℝⁿ⁺¹`. -/
def sphereCollar (n : ℕ) (q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  Real.exp q.2 • (q.1 : EuclideanSpace ℝ (Fin (n + 1)))

/-- The bicollar of the unit sphere is an open embedding of `Sⁿ × ℝ` into `ℝⁿ⁺¹`. -/
theorem isOpenEmbedding_sphereCollar (n : ℕ) : IsOpenEmbedding (sphereCollar n) := by
  have h1 : IsOpenEmbedding (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) =>
      (x : EuclideanSpace ℝ (Fin (n + 1)))) := isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have h2 := (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (n + 1)))).symm.isOpenEmbedding
  have h3 := ((Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).prodCongr
    Real.expOrderIso.toHomeomorph).isOpenEmbedding
  have h := h1.comp (h2.comp h3)
  have heq : sphereCollar n = (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) =>
      (x : EuclideanSpace ℝ (Fin (n + 1)))) ∘
      ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (n + 1)))).symm ∘
        ((Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).prodCongr
          Real.expOrderIso.toHomeomorph)) := by
    funext q
    simp [sphereCollar, homeomorphUnitSphereProd_symm_apply_coe]
  rw [heq]
  exact h

/-- The unit sphere is the image of `Sⁿ × {0}` under its bicollar. -/
theorem range_sphereCollar_zero (n : ℕ) :
    (range fun y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => sphereCollar n (y, 0)) =
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    simp [sphereCollar]
  · intro hx
    exact ⟨⟨x, hx⟩, by simp [sphereCollar]⟩

/-- The unit sphere of `ℝⁿ⁺¹` is a proper `n`-dimensional submanifold. -/
theorem isProperSubmanifold_sphere (n : ℕ) :
    IsProperSubmanifold (n + 1) n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have h := isProperSubmanifold_of_bicollar (k := n) (isOpenEmbedding_sphereCollar n)
    (by rw [range_sphereCollar_zero]; exact isClosed_sphere)
  rwa [range_sphereCollar_zero] at h

/-- The unit sphere of `ℝ³` is a proper 2-dimensional submanifold of `ℝ³`. -/
theorem isProperSubmanifold_sphere_three :
    IsProperSubmanifold 3 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isProperSubmanifold_sphere 2

/-- The unit sphere separates `ℝ³`: its complement is not connected. -/
theorem not_isConnected_compl_sphere_three :
    ¬ IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ := fun h =>
  Metric.not_isPreconnected_compl_sphere one_pos h.isPreconnected

/-! ### Bicollared spheres -/

/-- A bicollared 2-sphere in a Hausdorff space is a proper 2-dimensional submanifold: if
`c : S² × ℝ → M` is an open embedding, then the image of `S² × {0}` is closed and locally flat. -/
theorem isProperSubmanifold_range_sphere_bicollar {M : Type*} [TopologicalSpace M] [T2Space M]
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c) :
    IsProperSubmanifold 3 2 (range fun x => c (x, 0)) :=
  isProperSubmanifold_of_bicollar (k := 2) hc
    (isCompact_range (hc.continuous.comp (by fun_prop))).isClosed

/-- A bicollared 2-sphere is a closed surface of genus zero. -/
theorem isOfType_range_sphere_bicollar {M : Type*} [TopologicalSpace M]
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c) :
    Surface.IsOfType ↥(range fun x => c (x, 0)) 0 0 0 := by
  have hemb : IsEmbedding fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => c (x, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  exact isOfType_sphere.of_homeomorph hemb.toHomeomorph

end TopManifold
