import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Published2.StructuredTangle.Empty
import Canon.Published2.StructuredTangle.Framed
import Canon.Published2.StructuredTangle.Map

/-!
# Tests for empty tangles with a tangential structure

The empty tangle is the only one with the empty manifold and given intervals.  For framed tangles it
is the empty framed tangle of the library, and a change of the structure keeps it.  In the first `e`
directions, where a tangle cannot be cut, a level with a single interval has only empty tangles.
-/

namespace Published2.StructuredTangle.EmptySanity

open CategoryTheory HigherBord HigherTangle Opposite Simplicial

variable {r e n l : ℕ} {k : Fin (e + n) → ℕ} {P P' : Type} [TopologicalSpace P]
  [TopologicalSpace P']
  {θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {θ' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}

/-- A tangle is empty exactly when its manifold is the empty set. -/
theorem eq_empty_iff (σ : Simplex θ k l) : σ = Simplex.empty θ σ.I ↔ σ.M = ∅ :=
  ⟨fun h => congrArg (fun τ : Simplex θ k l => τ.M) h, fun h =>
    Simplex.ext_lift (PBordSimplex.ext rfl h) fun _ _ _ hv => hv.elim⟩

/-- The empty tangle with the intervals `I` has these intervals. -/
theorem intervals_empty (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (I : ∀ i : Fin (e + n), IntSimplex (K.unop i).len L.unop.len) :
    ∃ σ : Simplex θ (fun i => (K.unop i).len) L.unop.len, ((empty θ).app K).app L I = σ ∧
      σ.I = I ∧ σ.M = ∅ :=
  ⟨_, rfl, rfl, rfl⟩

/-- Over the paths in the Grassmannian that end at the base plane, the empty tangles are the empty
framed tangles. -/
theorem empty_framedIso (r e n : ℕ) :
    Tang.empty r e n ≫ (framedIso r e n).hom = empty (pathStart r e n) := by
  ext K L I
  exact Simplex.ext_lift rfl fun _ _ hv => hv.elim

/-- A change of the structure keeps the empty tangles. -/
theorem empty_map (g : C(P, P')) (hg : θ'.comp g = θ) : empty θ ≫ map g hg = empty θ' := by
  ext K L I
  exact Simplex.ext_lift rfl fun _ _ hv => hv.elim

/-- A level with a single interval in one of the first `e` directions has only empty tangles, so
that its tangles are its families of intervals. -/
theorem bijective_empty (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (i : Fin (e + n)) (hi : (i : ℕ) < e)
    (hK : (K.unop i).len = 0) (L : SimplexCategoryᵒᵖ) :
    Function.Bijective (((empty θ).app K).app L) := by
  refine ⟨fun I J h => congrArg (fun τ : Simplex θ (fun i => (K.unop i).len) L.unop.len => τ.I) h,
    fun σ => ?_⟩
  exact ⟨(show Simplex θ (fun i => (K.unop i).len) L.unop.len from σ).I,
    ((eq_empty_iff _).2 (PBordSimplex.M_eq_empty _ i (by omega) hK)).symm⟩

end Published2.StructuredTangle.EmptySanity
