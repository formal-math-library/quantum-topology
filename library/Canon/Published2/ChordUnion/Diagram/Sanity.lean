/-
Tests for the disjoint union of two chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.Relabel
import Canon.Published2.ChordUnion.Diagram

/-!
# Tests for the disjoint union of two chord diagrams

* Values: the Gauss codes are listed one after the other, chords of the two diagrams stay different,
  the circles of the first diagram come first.
* Non-example: no chord joins a circle of the first diagram to one of the second.
* Properties: numbers of chords add; no circle at all is a unit; the union is associative, and
  commutative after an exchange of the circles.
-/

namespace Published2.ChordUnion.DiagramSanity

open ChordDiagram

variable {a b c : ℕ}

/-- Value. One chord next to two crossing chords. -/
theorem diagram_chord_cross :
    diagram (OnCircles.mk ![[0, 0]] (by decide)) (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) =
      OnCircles.mk ![[0, 0], [1, 2, 1, 2]] (by decide) := by
  rw [diagram_mk]
  decide

/-- Value. In the other order the crossing chords lie on the first circle. -/
theorem diagram_cross_chord :
    diagram (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) (OnCircles.mk ![[0, 0]] (by decide)) =
      OnCircles.mk ![[1, 2, 1, 2], [0, 0]] (by decide) := by
  rw [diagram_mk]
  decide

/-- Value. The first diagram may have several circles, joined by chords. -/
theorem diagram_two_circles :
    diagram (OnCircles.mk ![[0, 1], [0, 1]] (by decide)) (OnCircles.mk ![[0, 0]] (by decide)) =
      OnCircles.mk ![[0, 1], [0, 1], [2, 2]] (by decide) := by
  rw [diagram_mk]
  decide

/-- Non-example. Two chords that join two circles are no disjoint union of diagrams on one
circle. -/
theorem diagram_ne_joined (D E : OnCircles 1) :
    diagram D E ≠ OnCircles.mk ![[0, 1], [0, 1]] (by decide) := by
  obtain ⟨u, hu, rfl⟩ := D.exists_mk
  obtain ⟨v, hv, rfl⟩ := E.exists_mk
  rw [diagram_mk]
  intro h
  obtain ⟨r, f, -, hr⟩ := (OnCircles.mk_eq_mk_iff _ _).1 h
  have h0 : f 0 ∈ words u v (Fin.castAdd 1 0) := by
    rw [hr]
    exact List.mem_map_of_mem (List.mem_rotate.2 (by decide))
  have h1 : f 0 ∈ words u v (Fin.natAdd 1 0) := by
    rw [hr]
    exact List.mem_map_of_mem (List.mem_rotate.2 (by decide))
  rw [words_castAdd] at h0
  rw [words_natAdd] at h1
  obtain ⟨x, -, hx⟩ := List.mem_map.1 h0
  obtain ⟨y, -, hy⟩ := List.mem_map.1 h1
  omega

/-- Property. The number of chords of a disjoint union is the sum of the numbers of chords. -/
theorem order_diagram (D : OnCircles a) (E : OnCircles b) :
    (diagram D E).order = D.order + E.order := by
  obtain ⟨u, hu, rfl⟩ := D.exists_mk
  obtain ⟨v, hv, rfl⟩ := E.exists_mk
  rw [diagram_mk, order_mk_words]

/-- Property. A diagram next to no circle at all is the diagram itself. -/
theorem diagram_noCircle (D : OnCircles a) :
    diagram D (OnCircles.mk (fun _ : Fin 0 => []) isCode_empty) = D := by
  obtain ⟨u, hu, rfl⟩ := D.exists_mk
  rw [diagram_mk]
  have h : words u (fun _ : Fin 0 => []) = fun c => (u c).map fun x => 2 * x :=
    funext fun c => words_castAdd u _ c
  exact (Subtype.ext (congrArg codes h)).trans
    (OnCircles.mk_map hu _ fun _ _ _ _ h => injective_two_mul h)

/-- Property. Exchanging the two halves of the circles exchanges the two diagrams. -/
theorem reindex_diagram (D E : OnCircles a) :
    (diagram D E).reindex finAddFlip = diagram E D := by
  obtain ⟨u, hu, rfl⟩ := D.exists_mk
  obtain ⟨v, hv, rfl⟩ := E.exists_mk
  rw [diagram_mk, diagram_mk, OnCircles.reindex_mk]
  have e₁ : ∀ c : Fin a, finAddFlip.symm (Fin.castAdd a c) = Fin.natAdd a c := fun c =>
    (Equiv.symm_apply_eq _).2 (finAddFlip_apply_natAdd c a).symm
  have e₂ : ∀ c : Fin a, finAddFlip.symm (Fin.natAdd a c) = Fin.castAdd a c := fun c =>
    (Equiv.symm_apply_eq _).2 (finAddFlip_apply_castAdd c a).symm
  refine (OnCircles.mk_eq_mk_iff _ _).2 ⟨fun _ => 0,
    fun x => if x % 2 = 0 then x + 1 else x - 1, fun x _ y _ hxy => ?_, fun c => ?_⟩
  · dsimp only at hxy
    split_ifs at hxy <;> omega
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · rw [e₁, words_natAdd, words_castAdd, List.rotate_zero, List.map_map]
      exact List.map_congr_left fun x _ => by simp
    · rw [e₂, words_natAdd, words_castAdd, List.rotate_zero, List.map_map]
      exact List.map_congr_left fun x _ => by simp

/-- Property. The disjoint union is associative. -/
theorem diagram_assoc (D : OnCircles a) (E : OnCircles b) (F : OnCircles c) :
    cast (congrArg OnCircles (Nat.add_assoc a b c)) (diagram (diagram D E) F) =
      diagram D (diagram E F) := by
  have key : ∀ {m n : ℕ} (h : m = n) (w : Fin m → List ℕ) (hw : IsCode w)
      (w' : Fin n → List ℕ) (hw' : IsCode w') (f : ℕ → ℕ), Function.Injective f →
      (∀ i, w' (Fin.cast h i) = (w i).map f) →
      cast (congrArg OnCircles h) (OnCircles.mk w hw) = OnCircles.mk w' hw' := by
    rintro m _ rfl w hw w' hw' f hf h
    exact ((OnCircles.mk_eq_mk_iff hw hw').2
      ⟨fun _ => 0, f, fun _ _ _ _ h => hf h, fun i => (h i).trans (by rw [List.rotate_zero])⟩).symm
  obtain ⟨u, hu, rfl⟩ := D.exists_mk
  obtain ⟨v, hv, rfl⟩ := E.exists_mk
  obtain ⟨w, hw, rfl⟩ := F.exists_mk
  simp only [diagram_mk]
  refine key (Nat.add_assoc a b c) _ _ _ _
    (fun x => if x % 4 = 0 then x / 2 else if x % 4 = 2 then x - 1 else 2 * x + 1) ?_ fun i => ?_
  · intro x y hxy
    dsimp only at hxy
    split_ifs at hxy <;> omega
  · induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i =>
        have e : Fin.cast (Nat.add_assoc a b c) (Fin.castAdd c (Fin.castAdd b i)) =
          Fin.castAdd (b + c) i := rfl
        rw [e, words_castAdd, words_castAdd, words_castAdd, List.map_map, List.map_map]
        exact List.map_congr_left fun x _ => by
          simp only [Function.comp_apply]
          split_ifs <;> omega
      | right i =>
        have e : Fin.cast (Nat.add_assoc a b c) (Fin.castAdd c (Fin.natAdd a i)) =
          Fin.natAdd a (Fin.castAdd c i) := rfl
        rw [e, words_castAdd, words_natAdd, words_natAdd, words_castAdd, List.map_map, List.map_map,
          List.map_map]
        exact List.map_congr_left fun x _ => by
          simp only [Function.comp_apply]
          split_ifs <;> omega
    | right i =>
      have e : Fin.cast (Nat.add_assoc a b c) (Fin.natAdd (a + b) i) =
        Fin.natAdd a (Fin.natAdd b i) := Fin.ext (Nat.add_assoc a b i)
      rw [e, words_natAdd, words_natAdd, words_natAdd, List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => by
        simp only [Function.comp_apply]
        split_ifs <;> omega

end Published2.ChordUnion.DiagramSanity
