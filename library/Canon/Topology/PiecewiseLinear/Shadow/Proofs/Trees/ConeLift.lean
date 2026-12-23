/-
Collapses of cones lifted from collapses of their bases.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Calculus
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.ConeCollapse

/-!
# Collapses lifted to cones

If the base of a cone collapses onto a part of it, the cone collapses onto the base together with
the cone on the part: the joins of the apex and the removed simplices are removed in the same
order.

## Main results

* `HandleCalculus.Shadow.polyhedronCollapses_coneLift`: the lifted collapse.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Geometry Geometry.SimplicialComplex
open Canon (coneOver)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A cone collapses onto its base and the cone on any polyhedron that the base collapses onto. -/
theorem polyhedronCollapses_coneLift {v : E} {S L : Set E} (h : PolyhedronCollapses S L)
    (hr : IsRadialBase v S) :
    PolyhedronCollapses (insert v (coneOver v S)) (S ∪ insert v (coneOver v L)) := by
  classical
  obtain ⟨T, T', hT, rfl, rfl, hcol⟩ := h
  obtain ⟨C, hC, hCs⟩ := exists_coneComplex hr
  have hsub := faces_subset_of_reflTransGen hcol
  have hv : ∀ s ∈ T.faces, v ∉ s := fun s hs h =>
    hr.1 (T.convexHull_subset_space hs (subset_convexHull ℝ _ h))
  let part : SimplicialComplex ℝ E → Set (Finset E) := fun K =>
    T.faces ∪ {t | ∃ s, (s ∈ K.faces ∨ s = ∅) ∧ t = insert v s}
  have hpart : ∀ K : SimplicialComplex ℝ E, K.faces ⊆ T.faces →
      ∃ U : SimplicialComplex ℝ E, U.faces = part K := by
    intro K hK
    have hKC : part K ⊆ C.faces := by
      rw [hC]
      exact union_subset_union subset_rfl fun t ⟨s, hs, e⟩ => ⟨s, hs.imp (@hK s) id, e⟩
    refine ⟨{ faces := part K
              isRelLowerSet_faces := ?_
              indep := fun h => C.indep (hKC h)
              inter_subset_convexHull := fun h h' =>
                C.inter_subset_convexHull (hKC h) (hKC h') }, rfl⟩
    rintro u (hu | ⟨s, hs, rfl⟩)
    · exact ⟨T.nonempty_of_mem_faces hu, fun w hw hne => Or.inl (T.down_closed hu hw hne)⟩
    · refine ⟨Finset.insert_nonempty v s, fun w hw hne => ?_⟩
      have hws : w.erase v ⊆ s := fun y hy =>
        (Finset.mem_insert.1 (hw (Finset.mem_of_mem_erase hy))).resolve_left
          (Finset.ne_of_mem_erase hy)
      have hcases : w.erase v ∈ K.faces ∨ w.erase v = ∅ := by
        rcases (w.erase v).eq_empty_or_nonempty with h | h
        · exact Or.inr h
        · rcases hs with hs | rfl
          · exact Or.inl (K.down_closed hs hws h)
          · exact absurd (Finset.subset_empty.1 hws) h.ne_empty
      by_cases hvw : v ∈ w
      · exact Or.inr ⟨w.erase v, hcases, (Finset.insert_erase hvw).symm⟩
      · rw [Finset.erase_eq_of_notMem hvw] at hcases
        exact Or.inl (hK (hcases.resolve_right hne.ne_empty))
  obtain ⟨U', hU'⟩ := hpart T' hsub
  have key : ∀ K : SimplicialComplex ℝ E, Relation.ReflTransGen IsElementaryCollapse K T' →
      K.faces ⊆ T.faces → ∀ U : SimplicialComplex ℝ E, U.faces = part K →
      Relation.ReflTransGen IsElementaryCollapse U U' := by
    intro K hK
    induction hK using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro _ U hU
      rw [SimplicialComplex.ext (hU.trans hU'.symm)]
    | @head K K₁ hstep _ ih =>
      intro hKT U hU
      obtain ⟨σ, τ, hσ, hτ, hτσ, hcard, hfree, hK₁⟩ := hstep
      have hK₁T : K₁.faces ⊆ T.faces := hK₁ ▸ sdiff_subset.trans hKT
      obtain ⟨U₁, hU₁⟩ := hpart K₁ hK₁T
      refine Relation.ReflTransGen.head ?_ (ih hK₁T U₁ hU₁)
      have hmem : ∀ s ∈ K.faces, insert v s ∈ U.faces := fun s hs =>
        hU ▸ Or.inr ⟨s, Or.inl hs, rfl⟩
      have herase : ∀ s, s ∈ T.faces ∨ s = ∅ → (insert v s).erase v = s := by
        rintro s (hs | rfl)
        · exact Finset.erase_insert (hv s hs)
        · simp
      refine ⟨insert v σ, insert v τ, hmem σ hσ, hmem τ hτ, Finset.insert_subset_insert v hτσ,
        ?_, fun s hs hτs => ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (hv σ (hKT hσ)),
          Finset.card_insert_of_notMem (hv τ (hKT hτ)), hcard]
      · rw [hU] at hs
        rcases hs with hs | ⟨r, hr', rfl⟩
        · exact absurd (hτs (Finset.mem_insert_self v τ)) (hv s hs)
        · have hτr : τ ⊆ r := fun y hy => (Finset.mem_insert.1
            (hτs (Finset.mem_insert_of_mem hy))).resolve_left fun e => hv τ (hKT hτ) (e ▸ hy)
          rcases hr' with hr' | rfl
          · exact (hfree r hr' hτr).imp (congrArg _) (congrArg _)
          · exact absurd (Finset.subset_empty.1 hτr) (K.nonempty_of_mem_faces hτ).ne_empty
      · rw [hU₁, hU]
        ext t
        constructor
        · rintro (ht | ⟨r, hr', rfl⟩)
          · refine ⟨Or.inl ht, ?_⟩
            rintro (e | e) <;> exact hv t ht (e ▸ Finset.mem_insert_self v _)
          · have hr'' : (r ∈ K.faces ∨ r = ∅) ∧ r ≠ σ ∧ r ≠ τ := by
              rcases hr' with hr' | rfl
              · rw [hK₁] at hr'
                exact ⟨Or.inl hr'.1, fun e => hr'.2 (Or.inl e), fun e => hr'.2 (Or.inr e)⟩
              · exact ⟨Or.inr rfl, fun e => (K.nonempty_of_mem_faces hσ).ne_empty e.symm,
                  fun e => (K.nonempty_of_mem_faces hτ).ne_empty e.symm⟩
            refine ⟨Or.inr ⟨r, hr''.1, rfl⟩, ?_⟩
            have hrT := hr''.1.imp (@hKT r) id
            rintro (e | e) <;> have e' := congrArg (Finset.erase · v) e <;>
              simp only [herase r hrT, herase σ (Or.inl (hKT hσ)),
                herase τ (Or.inl (hKT hτ))] at e'
            · exact hr''.2.1 e'
            · exact hr''.2.2 e'
        · rintro ⟨ht | ⟨r, hr', rfl⟩, hne⟩
          · exact Or.inl ht
          · refine Or.inr ⟨r, hr'.imp (fun h => hK₁ ▸ ⟨h, ?_⟩) id, rfl⟩
            rintro (e | e)
            · exact hne (Or.inl (congrArg _ e))
            · exact hne (Or.inr (congrArg _ e))
  obtain ⟨CL, hCL, hCLs⟩ := exists_coneComplex (T := T') (v := v)
    ⟨fun h => hr.1 (space_subset_of_reflTransGen_collapse hcol h), fun b hb b' hb' =>
      hr.2 b (space_subset_of_reflTransGen_collapse hcol hb) b'
        (space_subset_of_reflTransGen_collapse hcol hb')⟩
  have hfin : C.faces.Finite := by
    rw [hC]
    refine hT.union ((((hT.insert ∅).image (insert v))).subset ?_)
    rintro t ⟨s, hs, rfl⟩
    exact mem_image_of_mem _ (hs.symm.imp id id)
  refine ⟨C, U', hfin, hCs, Set.ext fun x => ?_,
    key T hcol subset_rfl C hC⟩
  rw [← hCLs]
  constructor
  · intro hx
    obtain ⟨u, hu, hxu⟩ := mem_space_iff.1 hx
    rw [hU'] at hu
    rcases hu with hu | hu
    · exact Or.inl (T.convexHull_subset_space hu hxu)
    · exact Or.inr (mem_space_iff.2 ⟨u, hCL ▸ Or.inr hu, hxu⟩)
  · rintro (hx | hx)
    · obtain ⟨u, hu, hxu⟩ := mem_space_iff.1 hx
      exact mem_space_iff.2 ⟨u, hU' ▸ Or.inl hu, hxu⟩
    · obtain ⟨u, hu, hxu⟩ := mem_space_iff.1 hx
      rw [hCL] at hu
      exact mem_space_iff.2 ⟨u, hU' ▸ hu.imp (@hsub u) id, hxu⟩

end HandleCalculus.Shadow
