import Canon.Published2.FullSubcomplex.Sanity
import Canon.Published2.InducedSubcomplex
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for the full subcomplex spanned by a set of vertices

It is the largest subcomplex with vertices in the given set; the whole set of vertices and the empty
set; repeated restriction; the edges as those of the induced graph; a subcomplex that is not full;
agreement with the full subcomplex of an ordered complex.
-/

namespace Published2.InducedSubcomplexSanity

variable {V : Type*} (K L : PreAbstractSimplicialComplex V) (A B : Set V)

/-- The vertices of the full subcomplex spanned by `A` are the vertices of `K` in `A`. -/
theorem singleton_mem (v : V) : {v} ∈ inducedSubcomplex K A ↔ {v} ∈ K ∧ v ∈ A := by
  change ({v} ∈ K ∧ (({v} : Finset V) : Set V) ⊆ A) ↔ _
  simp

/-- It is the largest subcomplex of `K` all of whose vertices lie in `A`. -/
theorem le_inducedSubcomplex_iff :
    L ≤ inducedSubcomplex K A ↔ L ≤ K ∧ ∀ v, {v} ∈ L → v ∈ A := by
  constructor
  · exact fun h => ⟨fun s hs => (h hs).1, fun v hv => ((singleton_mem K A v).mp (h hv)).2⟩
  · refine fun h s hs => ⟨h.1 hs, fun v hv => h.2 v ?_⟩
    exact (L.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)

/-- All vertices span the whole complex. -/
theorem inducedSubcomplex_univ : inducedSubcomplex K Set.univ = K :=
  SetLike.ext fun _ => and_iff_left (Set.subset_univ _)

/-- No vertices span the empty complex. -/
theorem inducedSubcomplex_empty : inducedSubcomplex K ∅ = ⊥ :=
  le_bot_iff.mp fun s hs => by
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hs.1).1
    exact hs.2 hv

/-- Restriction to `A` and then to `B` is restriction to `A ∩ B`. -/
theorem inducedSubcomplex_inducedSubcomplex :
    inducedSubcomplex (inducedSubcomplex K A) B = inducedSubcomplex K (A ∩ B) :=
  SetLike.ext fun _ => and_assoc.trans (and_congr_right' Set.subset_inter_iff.symm)

/-- A simplex of `K` belongs to the full subcomplex of one label exactly when the labelling is
constant on it with this value. -/
theorem mem_preimage_iff {ι : Type*} (c : V → ι) (i : ι) (s : Finset V) :
    s ∈ inducedSubcomplex K (c ⁻¹' {i}) ↔ s ∈ K ∧ ∀ v ∈ s, c v = i :=
  Iff.rfl

/-- The edge `{0, 1}` and its ends are the full subcomplex of the triangle on the vertices `0` and
`1`. -/
theorem mem_triangle_iff (s : Finset (Fin 3)) :
    s ∈ inducedSubcomplex (⊤ : PreAbstractSimplicialComplex (Fin 3)) {0, 1} ↔
      s = {0} ∨ s = {1} ∨ s = {0, 1} := by
  change (s.Nonempty ∧ (s : Set (Fin 3)) ⊆ {0, 1}) ↔ _
  have h : ((s : Set (Fin 3)) ⊆ {0, 1}) ↔ s ⊆ {0, 1} := by
    rw [← Finset.coe_subset]; simp
  rw [h]
  clear h
  revert s
  decide

/-- The two ends of an edge are a subcomplex of the edge that is not full: its vertices span the
whole edge. -/
theorem inducedSubcomplex_ends_ne :
    inducedSubcomplex (⊤ : PreAbstractSimplicialComplex (Fin 2))
        {v | {v} ∈ (⊥ : AbstractSimplicialComplex (Fin 2))} ≠
      (⊥ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex := by
  intro h
  have h1 : ({0, 1} : Finset (Fin 2)) ∈
      (⊥ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex := by
    rw [← h]
    exact ⟨Finset.insert_nonempty _ _, fun v _ => ⟨v, rfl⟩⟩
  obtain ⟨v, hv⟩ := h1
  exact absurd (congrArg Finset.card hv) (by simp)

/-- **Agreement** with the full subcomplex of an ordered complex on the vertices `f v`: the images
of its simplices are the simplices of the full subcomplex spanned by the range of `f`. -/
theorem image_faces_fullSubcomplex {W : Type*} (K : OrderedSimplicialComplex W) (f : V ↪ W) :
    Finset.map f '' (fullSubcomplex K f).faces =
      (inducedSubcomplex K.toPreAbstractSimplicialComplex (Set.range f)).faces :=
  FullSubcomplex.Sanity.image_faces K f

end Published2.InducedSubcomplexSanity
