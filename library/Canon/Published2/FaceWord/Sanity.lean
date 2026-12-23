import Canon.Published2.FaceWord
import Mathlib.Data.List.Iterate
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Tests for boundary words of the faces of a combinatorial map

* The facial walk contains each half-edge of its face once.
* The boundary word of the map with one vertex and two crossing edges, a torus, is a commutator.
* On the sphere a loop bounds two faces, with the words `a` and `a⁻¹`, and an edge with two ends
  one, with the trivial word.
* Another start on the face gives a conjugate word, and homomorphisms respect the words.
-/

namespace Published2.FaceWordSanity

variable {Γ : CombinatorialMap} {G : Type*} [Group G]

/-- The facial walk consists of the half-edges of the face. -/
theorem mem_facialWalk_iff (h k : Γ.H) : k ∈ facialWalk Γ h ↔ Γ.facePerm.SameCycle h k := by
  rw [facialWalk, List.mem_iterate]
  constructor
  · rintro ⟨m, -, rfl⟩
    exact ⟨m, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩
  · intro hk
    obtain ⟨m, rfl⟩ := hk.exists_nat_pow_eq
    refine ⟨m % Function.minimalPeriod Γ.facePerm h, Nat.mod_lt _ ?_, ?_⟩
    · exact Function.minimalPeriod_pos_of_mem_periodicPts
        (Γ.facePerm.injective.mem_periodicPts h)
    · rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow]

/-- It contains each of them once. -/
theorem nodup_facialWalk (h : Γ.H) : (facialWalk Γ h).Nodup := by
  rw [facialWalk, ← List.range_map_iterate, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj hij
  exact Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.1 hi) (List.mem_range.1 hj) hij

/-- If the walk starts one half-edge later, the boundary word is conjugated. -/
theorem faceWord_facePerm (x : Γ.H → G) (h : Γ.H) :
    faceWord x (Γ.facePerm h) = (x h)⁻¹ * faceWord x h * x h := by
  have h1 := List.iterate_add Γ.facePerm h (Function.minimalPeriod Γ.facePerm h) 1
  rw [Function.iterate_minimalPeriod] at h1
  have h2 := congrArg (fun l => (l.map x).prod) h1
  simp only [List.iterate, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
    List.map_nil, List.prod_nil, mul_one] at h2
  rw [mul_assoc, faceWord, facialWalk,
    Function.minimalPeriod_apply (Γ.facePerm.injective.mem_periodicPts h)]
  exact eq_inv_mul_of_mul_eq h2

/-- Homomorphisms respect boundary words. -/
theorem map_faceWord {G' : Type*} [Group G'] (f : G →* G') (x : Γ.H → G) (h : Γ.H) :
    f (faceWord x h) = faceWord (f ∘ x) h := by
  rw [faceWord, map_list_prod, List.map_map, faceWord]

/-! ### Examples -/

theorem facialWalk_eq {h : Γ.H} {n : ℕ} (hn : 0 < n) (h1 : Γ.facePerm^[n] h = h)
    (h2 : ∀ m < n, 0 < m → Γ.facePerm^[m] h ≠ h) :
    facialWalk Γ h = List.iterate Γ.facePerm h n := by
  have h3 : Function.IsPeriodicPt Γ.facePerm n h := h1
  have : Function.minimalPeriod Γ.facePerm h = n :=
    le_antisymm (h3.minimalPeriod_le hn) <| not_lt.1 fun h4 =>
      h2 _ h4 (h3.minimalPeriod_pos hn) Function.iterate_minimalPeriod
  rw [facialWalk, this]

/-- One vertex with the half-edges `a`, `b`, `a⁻¹`, `b⁻¹` in this cyclic order. -/
abbrev torus : CombinatorialMap where
  H := Fin 4
  rot := Equiv.addRight 1
  opp := Equiv.addRight 2
  opp_opp := by decide
  opp_ne := by decide

/-- The one face of this map has the commutator of `a` and `b` as boundary word. -/
theorem faceWord_torus (a b : G) :
    faceWord (Γ := torus) ![a, b, a⁻¹, b⁻¹] (0 : Fin 4) = a * b * a⁻¹ * b⁻¹ := by
  have : facialWalk torus (0 : Fin 4) = [(0 : Fin 4), (1 : Fin 4), (2 : Fin 4), (3 : Fin 4)] :=
    facialWalk_eq (n := 4) (by decide) (by decide) (by decide)
  rw [faceWord, this]
  simp [mul_assoc]

/-- One vertex with the half-edges `a` and `a⁻¹`, a loop on the sphere. -/
abbrev loop : CombinatorialMap where
  H := Fin 2
  rot := Equiv.addRight 1
  opp := Equiv.addRight 1
  opp_opp := by decide
  opp_ne := by decide

/-- The two faces beside a loop on the sphere have the boundary words `a` and `a⁻¹`. -/
theorem faceWord_loop (a : G) :
    faceWord (Γ := loop) ![a, a⁻¹] (0 : Fin 2) = a ∧
      faceWord (Γ := loop) ![a, a⁻¹] (1 : Fin 2) = a⁻¹ := by
  have (i : Fin 2) : facialWalk loop i = [i] :=
    facialWalk_eq (n := 1) (by decide) (by revert i; decide) (by omega)
  rw [faceWord, faceWord, this, this]
  simp

/-- Two vertices and an edge between them on the sphere. -/
abbrev segment : CombinatorialMap where
  H := Fin 2
  rot := 1
  opp := Equiv.addRight 1
  opp_opp := by decide
  opp_ne := by decide

/-- The one face of this map runs along both sides of the edge: the boundary word is trivial. -/
theorem faceWord_segment (a : G) : faceWord (Γ := segment) ![a, a⁻¹] (0 : Fin 2) = 1 := by
  have : facialWalk segment (0 : Fin 2) = [(0 : Fin 2), (1 : Fin 2)] :=
    facialWalk_eq (n := 2) (by decide) (by decide) (by decide)
  rw [faceWord, this]
  simp

end Published2.FaceWordSanity
