import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.InfinityCat.SemiInert
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Published2.OperadicNerve.Active
import Canon.Published2.OperadicNerve.Inert

/-!
# Tests for active morphisms

* Identities and composites of active maps are active; a map that forgets an element is not.
* The maps that are both inert and active are the isomorphisms.
* Every map is an inert map followed by an active one, and inert maps lift uniquely against active
  ones.
* The inert maps are the semi-inert maps that take every value; the maps `ρ^i` are inert.
* The active maps are those of Segal's category of finite pointed sets.
-/

namespace Published2.OperadicNerveActiveSanity

universe u

open CategoryTheory InfinityCat Published2.OperadicNerve

variable {a b c d m n k : FinPtd.{u}}

/-- The identity is active. -/
theorem isActive_id (m : FinPtd.{u}) : IsActive (𝟙 m) := fun _ h => Option.some_ne_none _ h

/-- A composite of active maps is active. -/
theorem isActive_comp {f : m ⟶ n} {g : n ⟶ k} (hf : IsActive f) (hg : IsActive g) :
    IsActive (f ≫ g) := by
  intro i h
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
  exact hg j ((congrArg (·.bind g) hj).symm.trans h)

/-- The map from two elements to one that sends both to the element is active. -/
theorem isActive_fold : IsActive (m := .of 2) (n := .of 1) ![some 0, some 0] := by
  unfold IsActive
  decide

/-- The map from two elements to one that sends the first to the base point is not active. -/
theorem not_isActive_forget : ¬ IsActive (m := .of 2) (n := .of 1) ![none, some 0] := by
  unfold IsActive
  decide

/-- The isomorphisms are the maps that are inert and active. -/
theorem isIso_iff (f : m ⟶ n) : IsIso f ↔ IsInert f ∧ IsActive f := by
  constructor
  · intro hf
    have h1 (i) : (f i).bind (inv f) = some i := congrFun (IsIso.hom_inv_id f) i
    have h2 (j) : ((inv f) j).bind f = some j := congrFun (IsIso.inv_hom_id f) j
    refine ⟨fun j => ?_, fun i hi => ?_⟩
    · obtain ⟨i, hi, hij⟩ := Option.bind_eq_some_iff.1 (h2 j)
      refine ⟨i, hij, fun i' hi' => Option.some_injective _ ?_⟩
      rw [← h1 i', hi', ← hi]
      rfl
    · simpa [hi] using h1 i
  · rintro ⟨hi, ha⟩
    choose g hg hg' using hi
    refine ⟨fun j => some (g j), funext fun i => ?_, funext fun j => hg j⟩
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (ha i)
    change (f i).bind (fun j => some (g j)) = some i
    rw [hj]
    exact congrArg some (hg' j i hj).symm

/-- Every map is an inert map followed by an active one. -/
theorem exists_inert_comp_active (f : m ⟶ n) :
    ∃ (k : FinPtd.{u}) (g : m ⟶ k) (h : k ⟶ n), IsInert g ∧ IsActive h ∧ g ≫ h = f := by
  let e := Fintype.equivFin {i // f i ≠ none}
  refine ⟨.of (Fintype.card {i // f i ≠ none}),
    fun i => if h : f i ≠ none then some (e ⟨i, h⟩) else none, fun j => f (e.symm j),
    fun j => ⟨e.symm j, ?_, fun i hi => ?_⟩, fun j => (e.symm j).2, funext fun i => ?_⟩
  · simp [(e.symm j).2]
  · dsimp only at hi
    split_ifs at hi with h
    simp [← Option.some_injective _ hi]
  · change (if h : f i ≠ none then some (e ⟨i, h⟩) else none).bind (fun j => f (e.symm j)) = f i
    split_ifs with h
    · simp
    · exact (not_not.1 h).symm

/-- Inert maps lift uniquely against active ones. -/
theorem existsUnique_lift {g : a ⟶ b} {h : c ⟶ d} (hg : IsInert g) (hh : IsActive h) (u : a ⟶ c)
    (v : b ⟶ d) (w : u ≫ h = g ≫ v) : ∃! l : b ⟶ c, g ≫ l = u ∧ l ≫ h = v := by
  choose p hp hp' using hg
  have huv : ∀ j, (u (p j)).bind h = v j := fun j =>
    (congrFun w (p j)).trans (show (g (p j)).bind v = v j by rw [hp j]; rfl)
  refine ⟨fun j => u (p j), ⟨funext fun i => ?_, funext huv⟩, fun l hl => funext fun j => ?_⟩
  · change (g i).bind (fun j => u (p j)) = u i
    cases hi : g i with
    | some j => exact congrArg u (hp' j i hi).symm
    | none =>
      have h1 : (u i).bind h = none :=
        (congrFun w i).trans (show (g i).bind v = none by rw [hi]; rfl)
      cases hu : u i with
      | none => rfl
      | some k => exact absurd ((by rw [hu] at h1; exact h1) : h k = none) (hh k)
  · have h1 := congrFun hl.1 (p j)
    change (g (p j)).bind l = u (p j) at h1
    rw [hp j] at h1
    exact h1

/-- The map `ρ^i`, which keeps only the point `i`, is inert. -/
theorem isInert_rho (n : ℕ) (i : Fin n) : IsInert (FinPtd.rho.{u} n i) := by
  intro j
  refine ⟨i, ?_, fun k hk => ?_⟩
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact if_pos rfl
  · by_contra h
    have h1 : FinPtd.rho.{u} n i k = none := if_neg h
    exact Option.some_ne_none j (hk.symm.trans h1)

/-- The inert maps are the semi-inert maps that take every value. -/
theorem isInert_iff_isSemiInert (f : m ⟶ n) :
    IsInert f ↔ FinPtd.IsSemiInert f ∧ ∀ j, ∃ i, f i = some j := by
  refine ⟨fun h => ⟨fun i i' hii' hi => ?_, fun j => (h j).exists⟩, fun ⟨h, h'⟩ j => ?_⟩
  · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hi
    exact (h j).unique hj (hii' ▸ hj)
  · obtain ⟨i, hi⟩ := h' j
    exact ⟨i, hi, fun i' hi' => h i' i (hi'.trans hi.symm) (hi' ▸ Option.some_ne_none j)⟩

/-- A map is active exactly when it is active in Segal's category of finite pointed sets. -/
theorem isActive_iff_ofPartial {m n : ℕ} (f : Fin m → Option (Fin n)) :
    IsActive (m := .of m) (n := .of n) f ↔ FinPointed.IsActive (FinPointed.ofPartial f) := by
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · obtain _ | i := i
    · rfl
    · exact absurd hi (h i)
  · exact Option.some_ne_none i (h (some i) hi)

end Published2.OperadicNerveActiveSanity
