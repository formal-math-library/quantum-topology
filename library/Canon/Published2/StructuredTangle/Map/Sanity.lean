import Canon.Published2.StructuredTangle.Map
import Canon.Published2.StructuredTangle.Point.Sanity

/-!
# Tests for the change of the structure of tangles

The change of structure is functorial, keeps the manifold and the intervals of a tangle and sends
the lift of a point to its image.  For labels, that is for a constant map to the Grassmannian, it
replaces the label of a point of the line by its image.
-/

namespace Published2.StructuredTangle

namespace MapSanity

open CategoryTheory HigherBord HigherTangle Opposite Simplicial

/-- The identity changes no structure. -/
theorem map_id {r e n : ℕ} {P : Type} [TopologicalSpace P]
    (θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))) :
    map (ContinuousMap.id P) (ContinuousMap.comp_id θ) = 𝟙 (space θ) :=
  rfl

variable {r e n : ℕ} {P P' P'' : Type} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace P'']
  {θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {θ' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {θ'' : C(P'', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}

/-- To change the structure twice is to change it along the composite. -/
theorem map_comp (g : C(P, P')) (hg : θ'.comp g = θ) (g' : C(P', P'')) (hg' : θ''.comp g' = θ')
    (h : θ''.comp (g'.comp g) = θ) : map g hg ≫ map g' hg' = map (g'.comp g) h :=
  rfl

/-- The manifold and the intervals are kept, and the lift of a point goes to its image. -/
theorem lift_map (g : C(P, P')) (hg : θ'.comp g = θ) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (σ : Simplex θ (fun i => (K.unop i).len) L.unop.len) :
    ∃ τ : Simplex θ' (fun i => (K.unop i).len) L.unop.len, ((map g hg).app K).app L σ = τ ∧
      τ.I = σ.I ∧ τ.M = σ.M ∧ ∀ s v (hv : v ∈ fibre σ.M s) (hv' : v ∈ fibre τ.M s),
        (τ.struct s).lift ⟨v, hv'⟩ = g ((σ.struct s).lift ⟨v, hv⟩) :=
  ⟨_, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

/-- The labels `true` and `false` of the points of the line, as a constant map to the Grassmannian.
-/
noncomputable def labels :
    C(Bool, RealGrassmannian (0 + 1) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (1 + 0)))) :=
  .const _ (basePoint 0 1 0)

/-- The exchange of the labels sends the origin of the line with the label `false` to the origin
with the label `true`, and these are different tangles. -/
theorem map_point_not :
    ((map (θ := labels) (θ' := labels) ⟨not, continuous_of_discreteTopology⟩ rfl).app
        (op (HigherCat.cellIndex (1 + 0) 1))).app (op ⦋0⦌) (point false rfl) = point true rfl ∧
      point (θ := labels) false rfl ≠ point true rfl :=
  ⟨rfl, fun h => Bool.false_ne_true (PointSanity.point_injective.1 h)⟩

end MapSanity

end Published2.StructuredTangle
