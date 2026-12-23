import Canon.Published2.HorizontalChords.Sanity
import Canon.Published2.HorizontalStrandMap

/-!
# Tests for the maps between algebras of horizontal chord diagrams

Values: doubling a strand, deleting one and adding one without chords, on a chord.

Properties: the maps are those of the official `StrandChord.ChordAlgebra.pull` on all chord
diagrams, they are composed in the opposite order, and on series they work on each term.
-/

namespace Published2.HorizontalStrandMapSanity

open ChordDiagram HorizontalAlgebra Published2.HorizontalStrandMap

variable (k : Type*) [CommRing k] {m n p : ℕ}

/-- The homomorphism of a family takes the chord between `i` and `j` to the element `t i j`. -/
theorem lift_chord {A : Type*} [Semiring A] [Algebra k A]
    (t : {t : Fin n → Fin n → A // IsInfinitesimalBraidFamily t ∧ ∀ i, t i i = 0}) (i j : Fin n)
    (h : i ≠ j) : lift k n t (chord k i j h) = t.1 i j :=
  (dif_neg h).symm.trans
    (congrFun (congrFun (congrArg Subtype.val ((lift k n).symm_apply_apply t)) i) j)

/-- Putting two strands over the first of two strands doubles it: the chord goes to `u_02 +
u_12`. -/
theorem strandMap_double :
    strandMap k (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) (chord k 0 1 zero_ne_one) =
      chord k 0 2 (by decide) + chord k 1 2 (by decide) := by
  have h0 : ({a | (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) a = some 0} :
      Finset (Fin 3)) = {0, 1} := by decide
  have h1 : ({a | (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) a = some 1} :
      Finset (Fin 3)) = {2} := by decide
  rw [strandMap_chord, h0, h1, Finset.sum_pair zero_ne_one, Finset.sum_singleton,
    Finset.sum_singleton]
  rfl

/-- Deleting the last of three strands kills its chords and keeps the others. -/
theorem strandMap_delete :
    strandMap k (![some 0, some 1] : Fin 2 → Option (Fin 3)) (chord k 0 1 (by decide)) =
        chord k 0 1 (by decide) ∧
      strandMap k (![some 0, some 1] : Fin 2 → Option (Fin 3)) (chord k 0 2 (by decide)) = 0 := by
  have h0 : ({a | (![some 0, some 1] : Fin 2 → Option (Fin 3)) a = some 0} : Finset (Fin 2)) =
      {0} := by decide
  have h1 : ({a | (![some 0, some 1] : Fin 2 → Option (Fin 3)) a = some 1} : Finset (Fin 2)) =
      {1} := by decide
  have h2 : ({a | (![some 0, some 1] : Fin 2 → Option (Fin 3)) a = some 2} : Finset (Fin 2)) =
      ∅ := by decide
  rw [strandMap_chord, strandMap_chord, h0, h1, h2]
  simp

/-- A strand without chords is added between two strands. -/
theorem strandMap_insert :
    strandMap k (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) (chord k 0 1 zero_ne_one) =
      chord k 0 2 (by decide) := by
  have h0 : ({a | (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) a = some 0} :
      Finset (Fin 3)) = {0} := by decide
  have h1 : ({a | (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) a = some 1} :
      Finset (Fin 3)) = {2} := by decide
  rw [strandMap_chord, h0, h1, Finset.sum_singleton, Finset.sum_singleton]
  rfl

/-- On all chord diagrams the map is the official `StrandChord.ChordAlgebra.pull`. -/
theorem toChordAlgebra_strandMap (f : Fin n → Option (Fin m)) (x : HorizontalAlgebra k m) :
    HorizontalChords.toChordAlgebra k n (strandMap k f x) =
      StrandChord.ChordAlgebra.pull k f (HorizontalChords.toChordAlgebra k m x) := by
  refine DFunLike.congr_fun (f := (HorizontalChords.toChordAlgebra k n).comp (strandMap k f))
    (g := (StrandChord.ChordAlgebra.pull k f).comp (HorizontalChords.toChordAlgebra k m))
    (algHom_ext fun c => ?_) x
  obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
  change HorizontalChords.toChordAlgebra k n (strandMap k f (chord k i j h)) =
    StrandChord.ChordAlgebra.pull k f (HorizontalChords.toChordAlgebra k m (chord k i j h))
  rw [HorizontalChords.Tests.toChordAlgebra_chord, StrandChord.ChordAlgebra.pull_of_chord k f h,
    strandMap_chord, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hab : a ≠ b := by
    rintro rfl
    exact h (Option.some_injective _ ((Finset.mem_filter.1 ha).2.symm.trans
      (Finset.mem_filter.1 hb).2))
  rw [dif_neg hab, HorizontalChords.Tests.toChordAlgebra_chord]

/-- The maps of strands are composed in the opposite order. -/
theorem strandMap_strandMap (f : Fin n → Option (Fin m)) (g : Fin p → Option (Fin n))
    (x : HorizontalAlgebra k m) :
    strandMap k g (strandMap k f x) = strandMap k (fun a => (g a).bind f) x := by
  have hsum : ∀ (i : Fin m) (h : Fin p → HorizontalAlgebra k p),
      ∑ a with f a = some i, ∑ c with g c = some a, h c = ∑ c with (g c).bind f = some i, h c := by
    intro i h
    rw [← Finset.sum_biUnion fun a _ a' _ hne => Finset.disjoint_filter.2 fun c _ h1 h2 =>
      hne (Option.some_injective _ (h1.symm.trans h2))]
    refine Finset.sum_congr (Finset.ext fun c => ?_) fun _ _ => rfl
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Option.bind_eq_some_iff]
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h2, h1⟩, fun ⟨a, h1, h2⟩ => ⟨a, h2, h1⟩⟩
  refine DFunLike.congr_fun (f := (strandMap k g).comp (strandMap k f)) (algHom_ext fun c => ?_) x
  obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
  change strandMap k g (strandMap k f (chord k i j h)) = strandMap k _ (chord k i j h)
  rw [strandMap_chord, strandMap_chord, ← hsum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_sum, Finset.sum_congr rfl fun c _ => (hsum j _).symm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hab : a ≠ b := by
    rintro rfl
    exact h (Option.some_injective _ ((Finset.mem_filter.1 ha).2.symm.trans
      (Finset.mem_filter.1 hb).2))
  rw [dif_neg hab, strandMap_chord]

/-- The map on series works on each term. -/
theorem component_strandMapSeries (f : Fin n → Option (Fin m)) (d : ℕ)
    (x : GradedCompletion (gradedPart k m)) :
    GradedCompletion.component (gradedPart k n) d (strandMapSeries k f x) =
      strandMap k f (GradedCompletion.component (gradedPart k m) d x) :=
  GradedCompletion.component_map _ _ _ _

end Published2.HorizontalStrandMapSanity
