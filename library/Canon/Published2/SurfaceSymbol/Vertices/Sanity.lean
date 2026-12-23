/-
Tests for surface symbols with one vertex.
-/
import Canon.Published2.SurfaceSymbol.NormalForm
import Canon.Published2.SurfaceSymbol.Vertices
import Mathlib.Tactic

/-!
# Tests for surface symbols with one vertex
-/

namespace Published2.SurfaceSymbol.VerticesSanity

variable {ι α : Type*}

/-- A symbol has one vertex exactly if it has a vertex such that every property of vertices that
respects the gluing and holds there holds at all vertices. -/
theorem hasOneVertex_iff (w : ι → List (α × Bool)) :
    HasOneVertex w ↔ ∃ v, ∀ P : (Σ i, Fin (w i).length) → Prop,
      (∀ s t, ((w s.1).get s.2).1 = ((w t.1).get t.2).1 →
        (P (if ((w s.1).get s.2).2 then s else ⟨s.1, finRotate _ s.2⟩) ↔
          P (if ((w t.1).get t.2).2 then t else ⟨t.1, finRotate _ t.2⟩)) ∧
        (P (if ((w s.1).get s.2).2 then ⟨s.1, finRotate _ s.2⟩ else s) ↔
          P (if ((w t.1).get t.2).2 then ⟨t.1, finRotate _ t.2⟩ else t))) →
      P v → ∀ u, P u := by
  refine exists_congr fun v => ⟨fun h P hP hv u => ?_, fun h u => ?_⟩
  · have key : P v ↔ P u := by
      have hu := h u
      clear h hv
      induction hu with
      | rel p q hpq =>
        obtain ⟨s, t, hst, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hpq
        exacts [(hP s t hst).1, (hP s t hst).2]
      | refl p => rfl
      | symm p q _ ih => exact ih.symm
      | trans p q r _ _ ih ih' => exact ih.trans ih'
    exact key.1 hv
  · refine h (Relation.EqvGen _ v) (fun s t hst => ⟨⟨fun hs => ?_, fun ht => ?_⟩,
      ⟨fun hs => ?_, fun ht => ?_⟩⟩) (Relation.EqvGen.refl v) u
    · exact hs.trans _ _ _ (.rel _ _ ⟨s, t, hst, .inl ⟨rfl, rfl⟩⟩)
    · exact ht.trans _ _ _ (.symm _ _ (.rel _ _ ⟨s, t, hst, .inl ⟨rfl, rfl⟩⟩))
    · exact hs.trans _ _ _ (.rel _ _ ⟨s, t, hst, .inr ⟨rfl, rfl⟩⟩)
    · exact ht.trans _ _ _ (.symm _ _ (.rel _ _ ⟨s, t, hst, .inr ⟨rfl, rfl⟩⟩))

/-- A word given by a function on its places has one vertex if every property of its vertices that
respects the gluing and holds at the first vertex holds at all of them. -/
theorem hasOneVertex_ofFn {N : ℕ} [NeZero N] (f : Fin N → α × Bool)
    (h : ∀ P : Fin N → Prop, (∀ s t, (f s).1 = (f t).1 →
      (P (if (f s).2 then s else s + 1) ↔ P (if (f t).2 then t else t + 1)) ∧
      (P (if (f s).2 then s + 1 else s) ↔ P (if (f t).2 then t + 1 else t))) →
      P 0 → ∀ u, P u) :
    HasOneVertex fun _ : Unit => List.ofFn f := by
  have hl : N = (List.ofFn f).length := List.length_ofFn.symm
  have hr : ∀ {m : ℕ} (e : N = m) (s : Fin N),
      finRotate m (Fin.cast e s) = Fin.cast e (s + 1) := by
    rintro m rfl s
    simp [finRotate_apply]
  refine (hasOneVertex_iff _).2 ⟨⟨(), Fin.cast hl 0⟩, fun P hP h0 u => ?_⟩
  refine h (fun k => P ⟨(), Fin.cast hl k⟩) (fun s t hst => ?_) h0 (Fin.cast hl.symm u.2)
  have := hP ⟨(), Fin.cast hl s⟩ ⟨(), Fin.cast hl t⟩ (by
    rw [List.get_ofFn, List.get_ofFn]
    exact hst)
  simp only [hr, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self] at this
  split_ifs at this ⊢ <;> exact this

/-- A property of the numbers below `N` holds for all of them if it holds for zero and passes from
each number to the next. -/
theorem forall_of_step {N : ℕ} [NeZero N] {P : Fin N → Prop} (h0 : P 0)
    (h : ∀ s : Fin N, P s → P (s + 1)) (u : Fin N) : P u := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  refine Fin.induction h0 (fun i hi => ?_) u
  have := h _ hi
  rwa [Fin.coeSucc_eq_succ] at this

/-- Adding one to a number below `N` that is not the last. -/
theorem mk_add_one {N a : ℕ} [NeZero N] (h : a + 1 < N) :
    (⟨a, by omega⟩ : Fin N) + 1 = ⟨a + 1, h⟩ := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N)]
  exact Nat.mod_eq_of_lt h

/-- The symbol of the sum of `n + 1` projective planes has one vertex. -/
theorem hasOneVertex_crosscapWord (n : ℕ) :
    HasOneVertex fun _ : Unit => crosscapWord (n + 1) := by
  have hw : crosscapWord (n + 1) =
      List.ofFn fun k : Fin ((n + 1) * 2) => (k.divNat, true) := by
    rw [List.ofFn_mul, crosscapWord, List.flatMap, List.ofFn_eq_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp [List.ofFn_succ, Fin.ext_iff]
    omega
  rw [hw]
  refine hasOneVertex_ofFn _ fun P hP h0 => forall_of_step h0 fun s hs => ?_
  obtain ⟨s, h⟩ := s
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' s
  · rw [mk_add_one (by omega)]
    exact (hP ⟨2 * k, h⟩ ⟨2 * k + 1, by omega⟩ (by simp [Fin.ext_iff]; omega)).1.1 hs
  · have := (hP ⟨2 * k, by omega⟩ ⟨2 * k + 1, h⟩ (by simp [Fin.ext_iff]; omega)).2.1
    simp only [mk_add_one h, if_true] at this
    exact this hs

/-- The normal form of the symbol of an orientable surface of genus `g + 1` has one vertex. -/
theorem hasOneVertex_surfaceWord (g : ℕ) :
    HasOneVertex fun _ : Unit => FlatConnection.surfaceWord (g + 1) := by
  have hw : FlatConnection.surfaceWord (g + 1) = List.ofFn fun k : Fin ((g + 1) * 4) =>
      ((k.divNat, if k.modNat.1 % 2 = 0 then 0 else 1), decide (k.modNat.1 < 2)) := by
    rw [List.ofFn_mul, FlatConnection.surfaceWord, List.flatMap, List.ofFn_eq_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp [List.ofFn_succ, Fin.ext_iff]
    omega
  rw [hw]
  refine hasOneVertex_ofFn _ fun P hP h0 => forall_of_step h0 fun s hs => ?_
  obtain ⟨s, h⟩ := s
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ s = k * 4 + r :=
    ⟨s / 4, s % 4, Nat.mod_lt _ (by omega), (Nat.div_add_mod' s 4).symm⟩
  have h3 : k * 4 + 3 < (g + 1) * 4 := by omega
  have h02 := hP ⟨k * 4, by omega⟩ ⟨k * 4 + 2, by omega⟩ (by
    simp [Fin.ext_iff, Fin.divNat, Fin.modNat]
    omega)
  have h13 := hP ⟨k * 4 + 1, by omega⟩ ⟨k * 4 + 3, by omega⟩ (by
    simp [Fin.ext_iff, Fin.divNat, Fin.modNat]
    omega)
  have h1 : k * 4 + 1 < (g + 1) * 4 := by omega
  have h2 : k * 4 + 1 + 1 < (g + 1) * 4 := by omega
  simp [Fin.modNat, mk_add_one, h1, h2, h3] at h02 h13
  interval_cases r
  · change P (⟨k * 4, _⟩ + 1)
    rw [mk_add_one h1]
    exact h02.2.2 (h13.2.2 (h02.1.1 hs))
  · rw [mk_add_one h2]
    exact h02.2.1 hs
  · rw [mk_add_one h3]
    exact h13.2.1 hs
  · exact h13.1.1 (h02.2.2 (h13.2.2 hs))

/-- The symbol `aa⁻¹` of the sphere has two vertices. -/
theorem not_hasOneVertex_sphere : ¬ HasOneVertex fun _ : Unit => [((), true), ((), false)] := by
  rw [hasOneVertex_iff]
  rintro ⟨⟨_, v⟩, h⟩
  have h' := h (fun u => u.2 = v) (by clear h; decide +revert) rfl
  clear h
  revert h'
  decide +revert

/-- Two triangles with the boundary words `abc` and `a⁻¹b⁻¹c⁻¹` form a torus with one vertex. -/
theorem hasOneVertex_torus : HasOneVertex fun b : Bool => [((0 : Fin 3), b), (1, b), (2, b)] := by
  rw [hasOneVertex_iff]
  refine ⟨⟨true, (0 : Fin 3)⟩, fun P hP h0 => ?_⟩
  have h (i : Fin 3) := hP ⟨true, i⟩ ⟨false, i⟩ (by decide +revert)
  have ha : (P ⟨true, (0 : Fin 3)⟩ ↔ P ⟨false, (1 : Fin 3)⟩) ∧
    (P ⟨true, (1 : Fin 3)⟩ ↔ P ⟨false, (0 : Fin 3)⟩) := h 0
  have hb : (P ⟨true, (1 : Fin 3)⟩ ↔ P ⟨false, (2 : Fin 3)⟩) ∧
    (P ⟨true, (2 : Fin 3)⟩ ↔ P ⟨false, (1 : Fin 3)⟩) := h 1
  have hc : (P ⟨true, (2 : Fin 3)⟩ ↔ P ⟨false, (0 : Fin 3)⟩) ∧
    (P ⟨true, (0 : Fin 3)⟩ ↔ P ⟨false, (2 : Fin 3)⟩) := h 2
  have : ∀ (b : Bool) (i : Fin 3), P ⟨b, i⟩ := by
    intro b i
    fin_cases i <;> cases b <;> simp <;> tauto
  exact fun u => this u.1 u.2

/-- Two triangles with the same boundary word `abc` form a sphere with three vertices. -/
theorem not_hasOneVertex_triangles :
    ¬ HasOneVertex fun _ : Bool => [((0 : Fin 3), true), (1, true), (2, true)] := by
  rw [hasOneVertex_iff]
  rintro ⟨⟨_, v⟩, h⟩
  have h' := h (fun u => u.2 = v) (by clear h; decide +revert) rfl
  clear h
  revert h'
  decide +revert

/-- A symbol without sides has no vertex. -/
theorem not_hasOneVertex_nil : ¬ HasOneVertex fun _ : Unit => ([] : List (α × Bool)) :=
  fun ⟨v, _⟩ => v.2.elim0

end Published2.SurfaceSymbol.VerticesSanity
