import Canon.Bordism.Higher.Structured
import Canon.Published5.BordismWindow
import Canon.Published5.ManifoldGamma

/-!
# The closed manifolds seen in a family of bordisms

The windows of a family of bordisms with a tangential structure are closed manifolds of `ℝ^(d+r)`
with such a structure, and they depend continuously on the point of the simplex. They are determined
by the intervals and the graph of the structure of the family, in which the dimension of the
surrounding space does not matter.

## Main definitions

* `Published5.windowManifold σ s`: the window over `s` as a closed manifold with a structure.
* `Published5.windowGraph I s z`: the point of the graph of the family that is seen at `z`.
-/

open Bundle Filter Function HigherBord Set
open scoped ContDiff Topology

noncomputable section

namespace Published5

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {d r n q : ℕ}

/-- The window over a point `s` of the standard simplex as a closed manifold of `ℝ^(d+r)`. Its
structure sends a tangent vector to the value of the structure of the family at the vertical tangent
vector that is seen there. -/
def windowManifold (σ : StrSimplex F E r n d (fun _ => q) q) (s : stdSimplex ℝ (Fin (q + 1))) :
    ManifoldSpace F E n (EuclideanSpace ℝ (Fin (d + r))) where
  manifold := ⟨window σ.toPBordSimplex (.ofStdSimplex s), subset_univ _, fun y hy => by
    by_contra h
    have hev := (continuousAt_const.prodMk continuousAt_id).eventually (eventually_notMem_window h)
    exact (mem_closure_iff_frequently.1 hy.1) (hev.mono fun _ h => h), isSubmanifold_window s.2.1⟩
  toFun z := σ.total ⟨(windowTotal σ.I (.ofStdSimplex s) z.1.1,
    fderiv ℝ (windowPoint σ.I (.ofStdSimplex s)) z.1.1 z.1.2), z.2.1,
      (tangentSpace_window s.2.1 z.2.1).le z.2.2⟩
  continuous_toFun := σ.continuous_total.comp (Continuous.subtype_mk
    (((continuous_windowTotal σ.I).comp (continuous_const.prodMk
      (continuous_fst.comp continuous_subtype_val))).prodMk
        ((continuous_fderiv_windowPoint σ.I).comp
          (continuous_const.prodMk continuous_subtype_val))) _)
  exists_linearEquiv y := ⟨σ.base ⟨_, y.2⟩,
    (LinearEquiv.ofEq _ _ (tangentSpace_window s.2.1 y.2)).trans
      (((LinearEquiv.ofBijective (fderiv ℝ (windowPoint σ.I (.ofStdSimplex s)) y.1).toLinearMap
        (bijective_fderiv_windowPoint σ.I s.2.1 y.1)).ofSubmodule' _).trans (σ.triv ⟨_, y.2⟩)),
    fun _ => rfl⟩

/-- The windows depend continuously on the point of the standard simplex. -/
theorem continuous_windowManifold (σ : StrSimplex F E r n d (fun _ => q) q) :
    Continuous (windowManifold σ) := by
  have h0 : Continuous fun s => (windowManifold σ s).forget := continuous_of_isGraphFamilyAt
    (fun _ _ => isGraphFamilyAt_window) fun _ _ => eventually_notMem_window
  have h1 : Continuous fun z : stdSimplex ℝ (Fin (q + 1)) × (EuclideanSpace ℝ (Fin (d + r)) ×
      EuclideanSpace ℝ (Fin (d + r))) => ((ExtSimplex.ofStdSimplex z.1 : ExtSimplex q), z.2) :=
    (ExtSimplex.continuous_ofStdSimplex.comp continuous_fst).prodMk continuous_snd
  have h2 := ((continuous_windowTotal σ.I).comp (h1.fst.prodMk h1.snd.fst)).prodMk
    ((continuous_fderiv_windowPoint σ.I).comp h1)
  rw [ManifoldSpace.continuous_iff]
  constructor
  · exact h0
  · exact σ.continuous_total.comp (Continuous.subtype_mk (h2.comp continuous_subtype_val) fun z =>
      ⟨z.2.1, (tangentSpace_window z.1.1.2.1 z.2.1).le z.2.2⟩)

section Graph

variable {X F : Type} {E : X → Type} {d r q : ℕ} (I : Fin d → IntSimplex q q)

/-- The triple of a point, a vertical tangent vector and a vector of the bundle `E` in the graph of
a family of bordisms that is seen at such a triple in `ℝ^(d+r)` through the window over `s`. -/
def windowGraph (s : ExtSimplex q)
    (z : (EuclideanSpace ℝ (Fin (d + r)) × EuclideanSpace ℝ (Fin (d + r))) × TotalSpace F E) :
    GraphInf F E d q :=
  (((windowTotal I s z.1.1).toInf, (extendZero r (fderiv ℝ (windowPoint I s) z.1.1 z.1.2).1,
    (fderiv ℝ (windowPoint I s) z.1.1 z.1.2).2)), z.2)

/-- The same is seen after stabilisation. -/
theorem windowGraph_addLast (s : ExtSimplex q)
    (z : (EuclideanSpace ℝ (Fin (d + r)) × EuclideanSpace ℝ (Fin (d + r))) × TotalSpace F E) :
    windowGraph (r := r + 1) I s ((addLast (d + r) z.1.1, addLast (d + r) z.1.2), z.2) =
      windowGraph I s z := by
  have h (x : EuclideanSpace ℝ (Fin (d + r))) :
      extendZero (r + 1) (fun j => addLast (d + r) x (Fin.natAdd d j)) =
        extendZero r fun j => x (Fin.natAdd d j) :=
    (extendZero_succ (fun j => addLast (d + r) x (Fin.natAdd d j)) (addLast_last _ x)).trans
      (congrArg (extendZero r) (funext fun j => addLast_castSucc _ x (Fin.natAdd d j)))
  have h' (x : EuclideanSpace ℝ (Fin (d + r))) (i : Fin d) :
      addLast (d + r) x (Fin.castAdd (r + 1) i) = x (Fin.castAdd r i) :=
    addLast_castSucc _ x (Fin.castAdd r i)
  rw [windowGraph, windowGraph, fderiv_windowPoint_apply, fderiv_windowPoint_apply]
  refine Prod.ext (Prod.ext (Prod.ext (h _) (Prod.ext (funext fun i => ?_) rfl))
    (Prod.ext (h _) (funext fun i => ?_))) rfl
  · exact congrArg (fun t => AffineMap.lineMap (meanEnd (I i).a s) (meanEnd (I i).b s)
      (Real.sigmoid t)) (h' _ i)
  · exact congrArg₂ (fun t e => deriv Real.sigmoid t *
      (meanEnd (I i).b s - meanEnd (I i).a s) * e) (h' _ i) (h' _ i)

/-- What is seen over a point in the image of a family under a simplicial operator is seen in the
family over the image of the point. -/
theorem windowGraph_map {q' : ℕ} (f : Fin (q' + 1) →o Fin (q + 1)) (s : ExtSimplex q')
    (z : (EuclideanSpace ℝ (Fin (d + r)) × EuclideanSpace ℝ (Fin (d + r))) × TotalSpace F E) :
    GraphInf.map f (windowGraph (fun i => ((I i).spatial f).reindex f) s z) =
      windowGraph I (ExtSimplex.map f s) z := by
  rw [windowGraph, windowGraph, windowTotal, windowTotal, windowPoint_map]
  rfl

end Graph

/-- The graph of a window is the part of the graph of the family that is seen. -/
theorem graph_windowManifold (σ : StrSimplex F E r n d (fun _ => q) q)
    (s : stdSimplex ℝ (Fin (q + 1))) :
    (windowManifold σ s).graph = windowGraph σ.I (.ofStdSimplex s) ⁻¹' σ.graphInf := by
  ext z
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨(windowTotal σ.I (.ofStdSimplex s) z.1.1,
      fderiv ℝ (windowPoint σ.I (.ofStdSimplex s)) z.1.1 z.1.2), z.2.1,
        (tangentSpace_window s.2.1 z.2.1).le z.2.2⟩, rfl⟩
  · rintro ⟨p, hp⟩
    have h1 : p.1.1 = windowTotal σ.I (.ofStdSimplex s) z.1.1 :=
      Total.toInf_injective (congrArg (fun y => y.1.1) hp)
    have h2 : p.1.2 = fderiv ℝ (windowPoint σ.I (.ofStdSimplex s)) z.1.1 z.1.2 :=
      Prod.ext (extendZero_injective r (congrArg (fun y => y.1.2.1) hp))
        (congrArg (fun y => y.1.2.2) hp)
    have hz : z.1.1 ∈ window σ.toPBordSimplex (.ofStdSimplex s) :=
      h1.subst (motive := (· ∈ σ.M)) p.2.1
    refine ⟨⟨z.1, hz, (tangentSpace_window s.2.1 hz).ge ?_⟩, Prod.ext rfl ?_⟩
    · change fderiv ℝ _ _ _ ∈ verticalSpace σ.M _
      rw [← h1, ← h2]
      exact p.2.2
    · rw [← show σ.total p = z.2 from congrArg Prod.snd hp]
      exact σ.total_congr (Prod.ext h1.symm h2.symm)

/-- The points of a window are those at which a point under the graph of the family is seen. -/
theorem mem_windowManifold_iff {σ : StrSimplex F E r n d (fun _ => q) q}
    {s : stdSimplex ℝ (Fin (q + 1))} {y : EuclideanSpace ℝ (Fin (d + r))} :
    y ∈ (windowManifold σ s).manifold.1 ↔
      (windowTotal σ.I (.ofStdSimplex s) y).toInf ∈ GraphInf.support F E σ.graphInf := by
  rw [GraphInf.support, σ.image_graphInf, Total.toInf_injective.mem_set_image]
  rfl

end Published5
