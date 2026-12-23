import Canon.Lemmas.Links2.SimplicialRealization
import Canon.Published3.SimplicialComplex.Contiguous
import Mathlib.Topology.Homotopy.Basic

/-!
# Tests for contiguous maps of simplicial complexes
-/

namespace Published3.SimplicialComplex

open Published2

namespace ContiguousSanity

variable {V W : Type*} [DecidableEq W] {K : PreAbstractSimplicialComplex V}
  {L : PreAbstractSimplicialComplex W} {f g : V → W}

/-- A map is contiguous to itself exactly when it is simplicial. -/
theorem isContiguous_self_iff : IsContiguous K L f f ↔ K.IsCombinatorial L f := by
  simp [IsContiguous, PreAbstractSimplicialComplex.IsCombinatorial]

/-- Contiguity is symmetric. -/
theorem isContiguous_comm : IsContiguous K L f g ↔ IsContiguous K L g f := by
  simp [IsContiguous, Finset.union_comm]

/-- The first of two contiguous maps is simplicial. -/
theorem isCombinatorial_left (h : IsContiguous K L f g) : K.IsCombinatorial L f := fun s hs =>
  (L.isRelLowerSet_faces (h s hs)).2 Finset.subset_union_left
    ((K.isRelLowerSet_faces hs).1.image f)

/-- The second of two contiguous maps is simplicial. -/
theorem isCombinatorial_right (h : IsContiguous K L f g) : K.IsCombinatorial L g :=
  isCombinatorial_left (isContiguous_comm.mp h)

/-- Constant maps to two vertices are contiguous exactly when the vertices lie in one simplex. -/
theorem isContiguous_const_iff (hK : K.faces.Nonempty) (v w : W) :
    IsContiguous K L (fun _ => v) (fun _ => w) ↔ {v, w} ∈ L.faces := by
  have h {s : Finset V} (hs : s ∈ K.faces) :
      s.image (fun _ => v) ∪ s.image (fun _ => w) = {v, w} := by
    rw [Finset.image_const (K.isRelLowerSet_faces hs).1, Finset.image_const
      (K.isRelLowerSet_faces hs).1]
    rfl
  exact ⟨fun H => hK.elim fun s hs => h hs ▸ H s hs, fun H s hs => (h hs).symm ▸ H⟩

/-- Contiguity is not transitive: on a path with three vertices the two ends are not contiguous. -/
theorem exists_isContiguous_not_trans : ∃ L : PreAbstractSimplicialComplex (Fin 3),
    IsContiguous (⊤ : PreAbstractSimplicialComplex Unit) L (fun _ => 0) (fun _ => 1) ∧
      IsContiguous (⊤ : PreAbstractSimplicialComplex Unit) L (fun _ => 1) (fun _ => 2) ∧
        ¬ IsContiguous (⊤ : PreAbstractSimplicialComplex Unit) L (fun _ => 0) (fun _ => 2) := by
  have h : (⊤ : PreAbstractSimplicialComplex Unit).faces.Nonempty :=
    ⟨{()}, Finset.singleton_nonempty ()⟩
  refine ⟨⟨{s | s.Nonempty ∧ ¬ (0 ∈ s ∧ 2 ∈ s)}, fun s hs => ⟨hs.1, fun t hts ht =>
    ⟨ht, fun h => hs.2 ⟨hts h.1, hts h.2⟩⟩⟩⟩, ?_, ?_, ?_⟩ <;> rw [isContiguous_const_iff h]
  · exact ⟨⟨0, by simp⟩, by decide⟩
  · exact ⟨⟨1, by simp⟩, by decide⟩
  · exact fun h => h.2 (by decide)

/-- Contiguous maps to a complex with finitely many vertices have homotopic realisations. -/
theorem realization_homotopic [Fintype W] (h : IsContiguous K L f g) :
    (SimplicialRealization.map f (isCombinatorial_left h)).Homotopic
      (SimplicialRealization.map g (isCombinatorial_right h)) := by
  let F := SimplicialRealization.map f (isCombinatorial_left h)
  let G := SimplicialRealization.map g (isCombinatorial_right h)
  let e := SimplicialRealization.stdHomeomorph L
  have hmem (t : unitInterval) (x : SimplicialRealization K) :
      (fun w => (1 - (t : ℝ)) * (F x).1.weights w + t * (G x).1.weights w) ∈
        ⋃ s ∈ L.faces, AbstractSimplicialComplex.closedFace s := by
    have hstd (y : SimplicialRealization L) : (y.1.weights : W → ℝ) ∈ stdSimplex ℝ W := by
      obtain ⟨s, -, hs⟩ := Set.mem_iUnion₂.1 (e y).2
      exact hs.1
    refine Set.mem_iUnion₂.2 ⟨_, h _ x.2, convex_stdSimplex ℝ W (hstd _) (hstd _)
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _), fun w hw => ?_⟩
    have h0 {k : V → W} (hk : K.IsCombinatorial L k) (hw : w ∉ x.1.weights.support.image k) :
        (SimplicialRealization.map k hk x).1.weights w = 0 := by
      rw [SimplicialRealization.weights_map hk x subset_rfl]
      exact Finset.sum_eq_zero fun v hv => absurd (Finset.mem_image.2
        ⟨v, (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩) hw
    rw [Finset.notMem_union] at hw
    exact (congrArg₂ (fun a b => (1 - (t : ℝ)) * a + t * b) (h0 _ hw.1) (h0 _ hw.2)).trans
      (by simp)
  have hc (k : C(SimplicialRealization K, SimplicialRealization L)) (w : W) :
      Continuous fun p : unitInterval × SimplicialRealization K => (k p.2).1.weights w :=
    (SimplicialRealization.continuous_weights w).comp (k.continuous.comp continuous_snd)
  refine ⟨⟨⟨fun p => e.symm ⟨_, hmem p.1 p.2⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · refine e.symm.continuous.comp (Continuous.subtype_mk (continuous_pi fun w => ?_) _)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (hc F w)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hc G w))
  · exact e.symm_apply_eq.2 (Subtype.ext (funext fun w => by simp [F, e]; rfl))
  · exact e.symm_apply_eq.2 (Subtype.ext (funext fun w => by simp [G, e]; rfl))

end ContiguousSanity

end Published3.SimplicialComplex
