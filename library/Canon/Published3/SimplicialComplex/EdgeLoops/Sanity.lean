/-
Tests of the map from the edge-path group to the fundamental group.
-/
import Canon.Lemmas.Links3.SimplicialComplex.EdgeLoops
import Canon.Lemmas.Links3.SimplicialComplex.TriangleBoundary
import Canon.Published3.SimplicialComplex.EdgeLoops

/-!
# The edge-path group is the fundamental group

The fundamental group of a finite complex is its edge-path group.  This is tested on the boundary of
a triangle, in which two edges form a maximal tree: its fundamental group is infinite cyclic, and
the third edge gives a generator.
-/

namespace Published3.EdgeLoopsSanity

open FundamentalGroup Geometry Published2.SimplicialPath Set SimpleGraph
open Published3.SimplicialComplex

section General

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {K : SimplicialComplex ℝ E} {T : SimpleGraph E}

/-- **The edge-path group is the fundamental group.** For a finite complex the homomorphism is an
isomorphism, whatever the maximal tree and the base vertex. -/
theorem bijective_toFundamentalGroup [T2Space E] (hK : K.faces.Finite)
    (hT : ∀ v w : K.vertices, T.Adj v w → ∃ s ∈ K.faces, v.1 ∈ s ∧ w.1 ∈ s)
    (hT' : (T.induce K.vertices).IsTree) (v₀ : K.vertices) :
    Function.Bijective (toFundamentalGroup hT hT' v₀) :=
  SimplicialComplex.bijective_toFundamentalGroup hT hT' v₀ hK

/-- **Edge paths.** The class of a closed edge path at the base vertex, the product of its edges in
their order, goes to the class of the loop along it. -/
theorem toFundamentalGroup_prod_darts {G : SimpleGraph E}
    (hT : ∀ v w : K.vertices, T.Adj v w → ∃ s ∈ K.faces, v.1 ∈ s ∧ w.1 ∈ s)
    (hT' : (T.induce K.vertices).IsTree)
    (hG : ∀ v w : K.vertices, G.Adj v w → ∃ s ∈ K.faces, v.1 ∈ s ∧ w.1 ∈ s) {v₀ : K.vertices}
    (p : (G.induce K.vertices).Walk v₀ v₀) :
    toFundamentalGroup hT hT' v₀
        (p.darts.map fun d => .of ⟨d.fst, d.snd, hG _ _ d.adj⟩).prod = .mk (walkPath hG p) := by
  have key {v w : K.vertices} (p : (G.induce K.vertices).Walk v w) :
      toFundamentalGroup hT hT' v₀
          (p.darts.map fun d => .of ⟨d.fst, d.snd, hG _ _ d.adj⟩).prod =
        .mk ((treePath hT hT' v₀ v).trans ((walkPath hG p).trans (treePath hT hT' v₀ w).symm)) := by
    induction p with
    | nil =>
      refine (map_one _).trans (congrArg MulOpposite.op ?_)
      change .refl _ = Path.Homotopic.Quotient.mk (Path.trans _ ((Path.refl _).trans (Path.symm _)))
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
    | @cons v u w h p ih =>
      rw [Walk.darts_cons, List.map_cons, List.prod_cons, map_mul, ih]
      have h1 : toFundamentalGroup hT hT' v₀ (.of ⟨v, u, hG _ _ h⟩) =
          .mk ((treePath hT hT' v₀ v).trans ((linePath (segment_subset_of_mem (hG _ _ h))).trans
            (treePath hT hT' v₀ u).symm)) := PresentedGroup.toGroup.of _
      refine (congrArg (· * _) h1).trans ((Concat.mk_mul_mk _ _).trans (congrArg MulOpposite.op ?_))
      change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk ((treePath hT hT' v₀ v).trans
        (((linePath _).trans (walkPath hG p)).trans _))
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc _ (.mk (treePath hT hT' v₀ u)),
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have h0 : treePath hT hT' v₀ v₀ = .refl _ :=
    congrArg (walkPath hT) ((hT'.existsUnique_path v₀ v₀).choose_spec.2 .nil Walk.IsPath.nil).symm
  rw [key, h0]
  refine congrArg MulOpposite.op ?_
  change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  rw [Path.refl_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl]

end General

/-- **The boundary of a triangle.** Two of its edges form a maximal tree.  Its fundamental group is
infinite cyclic, and the third edge gives a generator. -/
theorem exists_toFundamentalGroup_triangle :
    ∃ (K : SimplicialComplex ℝ (Fin 3 → ℝ)) (a b c : Fin 3 → ℝ) (ha : a ∈ K.vertices)
      (hbc : ∃ s ∈ K.faces, b ∈ s ∧ c ∈ s) (hT : _) (hT' : _)
      (φ : Concat K.space (inclusion K.vertices_subset_space ⟨a, ha⟩) ≃* Multiplicative ℤ),
      K.faces = {s | s.Nonempty ∧ s ⊂ {a, b, c}} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        φ (toFundamentalGroup (T := starGraph a) hT hT' ⟨a, ha⟩ (.of ⟨b, c, hbc⟩)) = .ofAdd 1 := by
  obtain ⟨K, a, b, c, hab, hac, hbc, hK⟩ := SimplicialComplex.exists_triangleBoundary
  have hv {v} (hv : v ∈ ({a, b, c} : Finset (Fin 3 → ℝ))) := exists_mem_triangle hab hac hbc hK hv
  obtain ⟨s, hs, ha, -⟩ := hv (Finset.mem_insert_self a _)
  have haK : a ∈ K.vertices := mem_vertices_of_mem hs ha
  have hbcK : ∃ s ∈ K.faces, b ∈ s ∧ c ∈ s := by
    refine ⟨{b, c}, ?_, by simp, by simp⟩
    rw [hK]
    exact ⟨Finset.insert_nonempty _ _, Finset.ssubset_insert (by simp [hab, hac])⟩
  have hT (v w : K.vertices) (h : (starGraph a).Adj v.1 w.1) :
      ∃ s ∈ K.faces, v.1 ∈ s ∧ w.1 ∈ s := by
    obtain ⟨t, ht, h1, h2⟩ := hv (mem_of_singleton_mem_triangle hK v.2)
    obtain ⟨u, hu, h3, h4⟩ := hv (mem_of_singleton_mem_triangle hK w.2)
    obtain e | e := (starGraph_adj.1 h).2
    exacts [⟨u, hu, e ▸ h3, h4⟩, ⟨t, ht, h2, e ▸ h1⟩]
  have hT' : ((starGraph a).induce K.vertices).IsTree := by
    have e : (starGraph a).induce K.vertices = starGraph ⟨a, haK⟩ := by
      ext v w
      simp [Subtype.ext_iff]
    exact e ▸ isTree_starGraph _
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_int hab hac hbc hK
  let e := MulEquiv.ofBijective _ (SimplicialComplex.bijective_toFundamentalGroup hT hT' ⟨a, haK⟩
    (finite_faces_triangle hK))
  refine ⟨K, a, b, c, haK, hbcK, hT, hT', e.symm.trans φ, hK, hab, hac, hbc, ?_⟩
  rw [← hφ, ← of_eq_edgeValue ⟨b, c, hbcK⟩]
  exact congrArg φ (e.symm_apply_apply (.of ⟨b, c, hbcK⟩))

end Published3.EdgeLoopsSanity
