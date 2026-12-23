import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeBandRelation
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeLowGraph

/-!
# Elimination of all edges and vertices of probes

The loops around all edges, with the products of their coefficients, are the product of the scalars
times the graph with all edges cut, and that graph is a scalar times the empty graph.

## Main statements

* `Canon.Skein.SkeinColours.sum_classOver_allLoop`: all edges cut.
* `Canon.Skein.SkeinColours.classOver_cutAll`: all vertices removed.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.Skein

open RibbonSkeinModule (classOver)

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {Vertex Edge : Type} {endPoint : Edge × Bool → Vertex}
  {low : Set M} {P : ProbeCharts o endPoint low}
  {R : Type w} [CommRing R] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]
  {K : Type*} [Field K] [Algebra R K]

namespace SkeinColours

variable (C : SkeinColours V R)

variable (V) in
/-- The loop of the unit, for edges that carry none. -/
abbrev trivialLoop : Σ W : V, W ⟶ W := ⟨𝟙_ V, 𝟙 _⟩

open Classical in
/-- If at every edge a combination of loops has the value of a multiple of the cut, then all their
products give the product of the multiples times the graph with all edges cut. -/
theorem sum_classOver_allLoop [Fintype Edge] [Finite Vertex] (x y : Edge → C.Colour)
    (φ : ∀ v, 𝟙_ V ⟶ C.lineObject (C.probeLine P y v))
    (ψ : ∀ v, C.lineObject (C.probeLine P x v) ⟶ 𝟙_ V) {m : ℕ} {W : Fin m → V}
    {f : ∀ j, W j ⟶ W j} {w : Fin m → R} {z : Edge → R}
    (h : ∀ e, ∑ j, w j • (bandDiagram (C.bandBoxes (x e) (y e) (f j))).eval id (fun _ _ g => g) =
      z e • (cutDiagram (C.closePair (x e) (y e)) (C.startPair (x e) (y e))).eval id
        (fun _ _ g => g)) :
    ∑ g : Edge → Fin m, (∏ e, algebraMap R K (w (g e))) • classOver o R K
        ((C.loopBoxes P x y (fun e => ⟨W (g e), f (g e)⟩) φ ψ).graph (.cutEdges endPoint ∅)) =
      (∏ e, algebraMap R K (z e)) • classOver o R K
        ((C.loopBoxes P x y (fun _ => trivialLoop V) φ ψ).graph (.cutAll endPoint univ)) := by
  let loop : Option (Fin m) → Σ W : V, W ⟶ W := fun a =>
    a.elim (trivialLoop V) fun j => ⟨W j, f j⟩
  let F : (Edge → Option (Fin m)) → TensorProduct R K (RibbonSkeinModule o R V) := fun g =>
    classOver o R K ((C.loopBoxes P x y (loop ∘ g) φ ψ).graph
      (.cutEdges endPoint {e | g e = none}))
  have key := sum_prod_smul_eq_of_step (fun j => algebraMap R K (w j))
    (fun e => algebraMap R K (z e)) F fun e g => by
      have hD : ∀ j : Fin m,
          {e' | update g e (some j) e' = none} = {e' | g e' = none} \ {e} := fun j => by
        ext e'
        rcases eq_or_ne e' e with rfl | h <;> simp [*]
      have hD₀ : {e' | update g e none e' = none} = insert e ({e' | g e' = none} \ {e}) := by
        ext e'
        rcases eq_or_ne e' e with rfl | h <;> simp [*]
      simp only [F, hD, hD₀, comp_update]
      have hj : ∀ j, update (loop ∘ g) e (loop (some j)) =
          update (update (loop ∘ g) e (loop none)) e ⟨W j, f j⟩ := fun j =>
        (update_idem _ _ _).symm
      simp only [hj]
      exact C.sum_classOver_eq_smul_band x y _ φ ψ (fun h => h.2 rfl) (h e)
  refine Eq.trans ?_ (key.trans ?_)
  · exact Finset.sum_congr rfl fun g _ => by simp [F, loop, comp_def]
  · simp [F, loop, comp_def, ProbeMode.cutEdges_univ]

/-- If at every vertex the graph with all edges cut loses the vertex at the cost of a scalar, it is
the product of the scalars times the empty graph. -/
theorem classOver_cutAll [Finite Edge] [Fintype Vertex] (B : ProbeBoxes P V (CouponColour V))
    (r : Vertex → K)
    (h : ∀ v S, v ∉ S → classOver o R K (B.graph (.cutAll endPoint (insert v S))) =
      r v • classOver o R K (B.graph (.cutAll endPoint S))) :
    classOver o R K (B.graph (.cutAll endPoint univ)) = (∏ v, r v) •
      classOver o R K (ClosedEmbeddedRibbonGraph.empty V (CouponColour V) I M) := by
  classical
  have key := eq_prod_smul_of_step r
    (fun S : Finset Vertex => classOver o R K (B.graph (.cutAll endPoint ↑S)))
    (fun v S hv => by
      rw [Finset.coe_insert]
      exact h v _ (by simpa using hv)) Finset.univ
  simp only [Finset.coe_univ, Finset.coe_empty] at key
  rw [key, RibbonSkeinModule.classOver_eq_of_hasPieces
    (B.hasPieces_graph_empty (m := .cutAll endPoint ∅) rfl rfl)]

end SkeinColours

end Canon.Skein

end
