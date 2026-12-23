/-
Tests for spaces of sections.
-/
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.Links3.InfinityCat.SectionFamily
import Canon.Published3.InfinityCat.SectionCore

/-!
# Tests for `Published3.sectionCore`

The vertices of the space are the sections with the property.  At every vertex of the base the edges
have invertible values.  A family of such sections with a Kan complex of parameters lies in the
space, and the family of the vertices `0` and `1` of the nerve of `{0 < 1}` over the point does not.
-/

namespace Published3

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

variable {K X T : SSet.{u}} {q : X ⟶ K} {P : Set (K ⟶ X)}

/-- The vertices of the space are the sections with the property. -/
theorem mem_sectionCore_zero_iff {s : K ⟶ X} (hs : s ≫ q = 𝟙 K) :
    sectionVertex hs ∈ (sectionCore q P).obj (op ⦋0⦌) ↔ s ∈ P := by
  have h0 : ∀ v : ⦋0⦌ ⟶ ⦋0⦌, (sectionSpace q : SSet.{u}).map v.op (sectionVertex hs) =
      sectionVertex hs := fun v => by
    rw [Subsingleton.elim v (𝟙 _), op_id, Functor.map_id_apply]
  have h1 : (homVertexEquiv K X).symm (sectionVertex hs).1 = s :=
    (homVertexEquiv K X).symm_apply_apply s
  constructor
  · intro h
    have h2 := h.2 (𝟙 ⦋0⦌)
    rw [h0] at h2
    exact (congrArg (· ∈ P) h1).mp h2
  · refine fun h => ⟨fun e => ?_, fun v => ?_⟩
    · refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_id (sectionVertex hs))
      rw [Subsingleton.elim e (SimplexCategory.σ 0)]
      rfl
    · rw [h0]
      exact (congrArg (· ∈ P) h1).mpr h

/-- At every vertex of the base the edges of the space have invertible values. -/
theorem range_sectionCore_eval_le_core (k : K _⦋0⦌) :
    Subcomplex.range ((sectionCore q P).ι ≫ sectionSpace.eval q k) ≤ core X := by
  rintro d _ ⟨x, rfl⟩
  exact ((coreMap (sectionSpace.eval q k)).app d ⟨x.1, x.2.1⟩).2

/-- A family of sections with the property, whose parameters form a Kan complex, lies in the
space. -/
theorem range_sectionFamily_le_sectionCore [KanComplex T] (H : K ⊗ T ⟶ X) (h : H ≫ q = fst K T)
    (hP : ∀ t : T _⦋0⦌, lift (𝟙 K) (SSet.const t) ≫ H ∈ P) :
    Subcomplex.range (sectionFamily H h) ≤ sectionCore q P := by
  rintro d _ ⟨t, rfl⟩
  refine ⟨fun e => ?_, fun v => ?_⟩
  · have h1 := (isInvertibleEdge_of_kanComplex (Edge.mk' (T.map e.op t))).map (sectionFamily H h)
    exact isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply (sectionFamily H h) e.op t) h1
  · have h1 := hP (T.map v.op t)
    have h2 := homVertexEquiv_symm_app_eq_lift_comp_uncurry (MonoidalClosed.curry H) (T.map v.op t)
    rw [MonoidalClosed.uncurry_curry] at h2
    rw [← h2] at h1
    rw [← NatTrans.naturality_apply (sectionFamily H h) v.op t]
    exact h1

/-- The family of the vertices `0` and `1` does not lie in the space: the edge from `0` to `1` is
not invertible. -/
theorem not_range_arrowFamily_le_sectionCore :
    ¬ Subcomplex.range arrowFamily ≤ sectionCore (toUnit (nerve (Fin 2))) Set.univ := by
  intro h
  have k : (𝟙_ SSet.{0}) _⦋0⦌ := PUnit.unit
  have h1 := range_sectionCore_eval_le_core k (op ⦋1⦌) ⟨⟨_, h _ ⟨arrow, rfl⟩⟩, rfl⟩
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (arrowFamily_eval k) (op ⦋1⦌)) arrow
  exact arrow_notMem_core ((congrArg (· ∈ (core (nerve (Fin 2))).obj (op ⦋1⦌)) h2).mp h1)

/-- The only section over the point does not lie in the space for the empty property. -/
theorem sectionVertex_notMem_sectionCore_empty :
    sectionVertex (Category.comp_id (𝟙 (𝟙_ SSet.{0}))) ∉
      (sectionCore (𝟙 (𝟙_ SSet.{0})) ∅).obj (op ⦋0⦌) :=
  fun h => ((mem_sectionCore_zero_iff _).1 h).elim

end Published3
