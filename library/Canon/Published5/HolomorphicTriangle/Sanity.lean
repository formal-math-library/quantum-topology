/-
Tests for transverse families of triangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RegularFamilies
import Canon.Lemmas.Links2.HolomorphicPolygon.TransverseFamily
import Canon.Published5.HolomorphicTriangle

/-!
# Tests for transverse families of triangles

* For three families of curves of a multi-diagram a generic family of nearly symmetric structures
  has regular triangles.  There regular means that the linearised equation is onto between Sobolev
  spaces.
* Where two of the three subsets are disjoint there are no triangles, so that nothing is asked.
-/

noncomputable section

namespace Published5.HolomorphicTriangleSanity

open scoped Manifold ContDiff ENNReal Real
open FloerAnalysis HeegaardFloer Metric Set Published2.HolomorphicPolygon Published2.WhitneyPolygon

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ Tγ : Set X}

/-- All triangles of a family of almost complex structures are regular: the holomorphic triangles
with the corners `-i`, `-1` and `i`, that send the right half of the circle into `Tα`, the arc from
`-1` to `-i` into `Tβ` and the arc from `i` to `-1` into `Tγ`. -/
theorem hasRegularTriangles_iff
    (hK : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) p),
      K z p (K z p w) = -w) :
    HasRegularTriangles K Tα Tβ Tγ ↔ ∀ (x y v : X) (u : C(closedBall (0 : ℂ) 1, X)),
      IsSmoothTriangle Tα Tβ Tγ K x y v u →
        IsRegular K triangleVertices ![Tα, Tβ, Tγ] ![x, y] v u := by
  refine ⟨fun h x y v u hu =>
    h _ _ _ ((Published2.Links.WhitneyPolygon.isSmoothTriangle_iff _ _ _ _ _ _ _ _ hK).1 hu),
    fun h x y u hu => ?_⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, funext fun i => by fin_cases i <;> rfl⟩
  exact h _ _ _ _ ((Published2.Links.WhitneyPolygon.isSmoothTriangle_iff _ _ _ _ _ _ _ _ hK).2 hu)

/-- Without triangles nothing is asked. -/
theorem hasRegularTriangles_of_disjoint (h : Disjoint Tα Tβ) : HasRegularTriangles K Tα Tβ Tγ := by
  intro x y u hu
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, funext fun i => by fin_cases i <;> rfl⟩
  have hv := (isWhitneyPolygon_triangle_iff.1 hu.1).vertices_mem.1
  exact (disjoint_left.1 h hv.1 hv.2).elim

end General

section Diagrams

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l)
  {J₁ J₂ J₃ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (h₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁)
  (h₂ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂)
  (h₃ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃)
include hij hjl hil h₁ h₂ h₃

/-- **Sobolev spaces.** For a family as in the source the triangles are regular exactly when the
linearised equation along each of them is onto `L^p` from the fields of class `W^{1,p}`, in the
coordinates of a chart family. -/
theorem hasRegularTriangles_iff_sobolev {T : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T K) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) :
    HasRegularTriangles K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) ↔
      FloerAnalysis.HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) p K :=
  Published2.Links.HolomorphicPolygon.isTransverse_iff_hasRegularTriangles Δ hij hjl hil h₁ h₂ h₃ hK
    hp hp'

/-- **Transversality.** For three of the families of curves of a multi-diagram, the triangles of a
generic family of nearly symmetric structures are regular. -/
theorem holdsForGenericTriangleFamily :
    HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ fun K =>
        HasRegularTriangles K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) := fun T hT => by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨hex, G, hG, hd, h⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles (p := 3) hij hjl
    hil h₁ h₂ h₃ hp hp' (fun T _ => Δ.hasTriangleCoefficients hij hjl J₁ J₂ J₃ T)
    (fun T _ => Δ.hasTriangleFredholm hij hjl hil h₁ h₂ h₃ hp hp' T) T hT
  exact ⟨hex, G, hG, hd, fun K hK =>
    (hasRegularTriangles_iff_sobolev Δ hij hjl hil h₁ h₂ h₃ K.2 hp hp').2 (h K hK)⟩

end Diagrams

end Published5.HolomorphicTriangleSanity

end
