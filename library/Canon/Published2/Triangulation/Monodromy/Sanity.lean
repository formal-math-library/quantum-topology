import Canon.Published2.Triangulation.Monodromy
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.Index
import Mathlib.Logic.Relation

/-!
# Tests for the monodromy action of a triangulated surface

The orbits of the action are the connected components of the surface. On a connected surface the
index of the map subgroup is the number of darts, and the map subgroup determines the triangulation.
It contains no element of order three, and it contains an element of order two exactly when the
surface has a boundary.
-/

namespace Published2.TriangulationMonodromyTests

open Monoid Multiplicative Triangulation

variable (Δ : CombinatorialTriangulation)

/-- The generator of order two goes across the edge. -/
theorem monodromy_inl (d : Δ.Face × Fin 3) :
    monodromy Δ (Coprod.inl (ofAdd 1)) d = Δ.dualPairing d := by
  rw [monodromy, Coprod.lift_apply_inl, cyclicHom_ofAdd_one]
  rfl

/-- The generator of order three turns the triangle. -/
theorem monodromy_inr (d : Δ.Face × Fin 3) :
    monodromy Δ (Coprod.inr (ofAdd 1)) d = (d.1, d.2 + 1) := by
  rw [monodromy, Coprod.lift_apply_inr, cyclicHom_ofAdd_one]
  rfl

/-- An element of the map subgroup is an element that fixes the dart. -/
theorem mem_mapSubgroup_iff {d : Δ.Face × Fin 3}
    {g : Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))} :
    g ∈ mapSubgroup Δ d ↔ monodromy Δ g d = d :=
  Iff.rfl

/-- One can get from a dart to any other side of the same triangle. -/
theorem exists_monodromy_eq (f : Δ.Face) (i j : Fin 3) :
    ∃ g, monodromy Δ g (f, i) = (f, j) := by
  have key : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by decide
  rcases key i j with rfl | rfl | rfl
  · exact ⟨1, by simp⟩
  · exact ⟨_, monodromy_inr Δ (f, i)⟩
  · exact ⟨Coprod.inr (ofAdd 1) * Coprod.inr (ofAdd 1), by
      rw [map_mul, Equiv.Perm.mul_apply, monodromy_inr, monodromy_inr]⟩

/-- The orbits of the action are the connected components of the surface: two darts are in the same
orbit when their triangles are joined by a chain of triangles with common edges. -/
theorem exists_monodromy_eq_iff (d d' : Δ.Face × Fin 3) :
    (∃ g, monodromy Δ g d = d') ↔
      Relation.ReflTransGen (fun f f' => ∃ i i', Δ.side f i = Δ.side f' i') d.1 d'.1 := by
  constructor
  · rintro ⟨g, rfl⟩
    induction g using Coprod.induction_on generalizing d with
    | inl m =>
      obtain rfl | rfl : m = 1 ∨ m = ofAdd 1 := by revert m; decide
      · simpa using Relation.ReflTransGen.refl
      · rw [monodromy_inl]
        exact .single ⟨_, _, (side_dualPairing Δ d).symm⟩
    | inr n =>
      obtain rfl | rfl | rfl : n = 1 ∨ n = ofAdd 1 ∨ n = ofAdd 1 * ofAdd 1 := by revert n; decide
      · simpa using Relation.ReflTransGen.refl
      · rw [monodromy_inr]
      · rw [map_mul, map_mul, Equiv.Perm.mul_apply, monodromy_inr, monodromy_inr]
    | mul x y hx hy =>
      rw [map_mul, Equiv.Perm.mul_apply]
      exact (hy d).trans (hx _)
  · obtain ⟨f, i⟩ := d
    obtain ⟨f', i'⟩ := d'
    intro h
    change Relation.ReflTransGen _ f f' at h
    induction h generalizing i' with
    | refl => exact exists_monodromy_eq Δ f i i'
    | @tail f₁ f₂ _ h ih =>
      obtain ⟨j, j', h⟩ := h
      obtain ⟨g, hg⟩ := ih j
      obtain ⟨k, hk⟩ := exists_monodromy_eq Δ f₂ j' i'
      by_cases hj : (f₂, j') = (f₁, j)
      · exact ⟨k * g, by rw [map_mul, Equiv.Perm.mul_apply, hg, ← hj, hk]⟩
      · exact ⟨k * (Coprod.inl (ofAdd 1) * g), by
          rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg, monodromy_inl,
            dualPairing_eq Δ hj h.symm, hk]⟩

/-- On a connected surface the index of the map subgroup is the number of darts, three for each
triangle. -/
theorem index_mapSubgroup {d : Δ.Face × Fin 3} (h : ∀ p, ∃ g, monodromy Δ g d = p) :
    (mapSubgroup Δ d).index = 3 * Nat.card Δ.Face := by
  let _ := MulAction.compHom (Δ.Face × Fin 3) (monodromy Δ)
  have : MulAction.IsPretransitive (Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))
      (Δ.Face × Fin 3) := (MulAction.isPretransitive_iff_orbit_eq_univ d).2
      (Set.eq_univ_of_forall h)
  exact (MulAction.index_stabilizer_of_transitive _ d).trans (by simp [mul_comm])

/-- The map subgroup contains no conjugate of the generator of order three. -/
theorem conj_inr_notMem (d : Δ.Face × Fin 3)
    (g : Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) :
    g * Coprod.inr (ofAdd 1) * g⁻¹ ∉ mapSubgroup Δ d := by
  rw [mem_mapSubgroup_iff, map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    monodromy_inr, ← Equiv.Perm.eq_inv_iff_eq]
  intro h
  exact absurd (congrArg Prod.snd h) (by simp)

/-- On a connected surface, the map subgroup contains a conjugate of the generator of order two
exactly when a side lies on the boundary. -/
theorem exists_conj_inl_mem_iff {d : Δ.Face × Fin 3} (h : ∀ p, ∃ g, monodromy Δ g d = p) :
    (∃ g, g * Coprod.inl (ofAdd 1) * g⁻¹ ∈ mapSubgroup Δ d) ↔ ∃ p, Δ.dualPairing p = p := by
  simp only [mem_mapSubgroup_iff, map_mul, map_inv, Equiv.Perm.mul_apply, monodromy_inl,
    ← Equiv.Perm.eq_inv_iff_eq]
  refine ⟨fun ⟨g, hg⟩ => ⟨_, hg⟩, fun ⟨p, hp⟩ => ?_⟩
  obtain ⟨g, rfl⟩ := h p
  exact ⟨g⁻¹, by rwa [map_inv, inv_inv]⟩

/-- **The map subgroup determines the triangulation.** Two connected triangulated surfaces with the
same map subgroup are isomorphic. -/
theorem exists_equiv_of_mapSubgroup_eq {Δ Δ' : CombinatorialTriangulation} {d : Δ.Face × Fin 3}
    {d' : Δ'.Face × Fin 3} (h : ∀ p, ∃ g, monodromy Δ g d = p)
    (h' : ∀ p, ∃ g, monodromy Δ' g d' = p) (he : mapSubgroup Δ d = mapSubgroup Δ' d') :
    ∃ e : Δ.Face × Fin 3 ≃ Δ'.Face × Fin 3, e d = d' ∧
      ∀ p, e (Δ.dualPairing p) = Δ'.dualPairing (e p) ∧
        e (p.1, p.2 + 1) = ((e p).1, (e p).2 + 1) := by
  have key (g k) : monodromy Δ g d = monodromy Δ k d ↔ monodromy Δ' g d' = monodromy Δ' k d' := by
    have h1 : k⁻¹ * g ∈ mapSubgroup Δ d ↔ k⁻¹ * g ∈ mapSubgroup Δ' d' := by rw [he]
    simpa only [mem_mapSubgroup_iff, map_mul, map_inv, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq] using h1
  choose f hf using h
  have hfe (g) : monodromy Δ' (f (monodromy Δ g d)) d' = monodromy Δ' g d' := (key _ _).1 (hf _)
  refine ⟨Equiv.ofBijective (fun p => monodromy Δ' (f p) d') ⟨fun p q hpq => ?_, fun p => ?_⟩,
    ?_, fun p => ⟨?_, ?_⟩⟩
  · rw [← hf p, ← hf q]
    exact (key _ _).2 hpq
  · obtain ⟨g, rfl⟩ := h' p
    exact ⟨monodromy Δ g d, hfe g⟩
  · have h1 := hfe 1
    rwa [map_one, map_one] at h1
  · have h1 := hfe (Coprod.inl (ofAdd 1) * f p)
    rwa [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hf, monodromy_inl,
      monodromy_inl] at h1
  · have h1 := hfe (Coprod.inr (ofAdd 1) * f p)
    rwa [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hf, monodromy_inr,
      monodromy_inr] at h1

/-- The torus with one puncture, made of two triangles. -/
abbrev torus : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The map subgroup of the torus with one puncture has index six, and it contains no element of
order two or three. -/
theorem index_mapSubgroup_torus (d : Fin 2 × Fin 3) : (mapSubgroup torus d).index = 6 ∧
    ∀ g, g * Coprod.inl (ofAdd 1) * g⁻¹ ∉ mapSubgroup torus d ∧
      g * Coprod.inr (ofAdd 1) * g⁻¹ ∉ mapSubgroup torus d := by
  have h (p : Fin 2 × Fin 3) : ∃ g, monodromy torus g d = p :=
    (exists_monodromy_eq_iff torus d p).2 (.single ⟨0, 0, rfl⟩)
  refine ⟨(index_mapSubgroup torus h).trans (by simp), fun g => ⟨fun hg => ?_,
    conj_inr_notMem torus d g⟩⟩
  obtain ⟨p, hp⟩ := (exists_conj_inl_mem_iff torus h).1 ⟨g, hg⟩
  have key : ∀ p : Fin 2 × Fin 3, (p.1 + 1, p.2) ≠ p := by decide
  exact key p ((dualPairing_eq torus (key p) rfl).symm.trans hp)

end Published2.TriangulationMonodromyTests
