/-
Tests for transverse orientations of normal surfaces.
-/
import Canon.Lemmas.Links3.NormalSurface.TwistedTetrahedron
import Canon.Published3.NormalSurface.TransverseOrientation
import Mathlib.Tactic

/-!
# Tests for `Published3.NormalSurface.IsTransverseOrientation`

* The numbers of the arcs around a corner of a face are those of the matching equations, which hold
  when there is a transverse orientation.
* The opposite of a transverse orientation is one too.
* Links of vertices and other normal surfaces of triangles have a transverse orientation.
* A Möbius band has none, and the annulus around it has one.
-/

namespace Published3.NormalSurface.TransverseOrientationSanity

open NormalSurfaces

variable {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}
  {s : ∀ t, (Σ k, Fin (x (t, k))) → Finset (Fin 4)}

/-- **Property of the source.** The numbers of the arcs around a corner of a face are those of the
matching equations. -/
theorem length_arcDiscs (t : Fin n) {a c : Fin 4} (h : c ≠ a) :
    (arcDiscs x t a c).length = arcsAt x t a c := by
  have h7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide
  rw [arcDiscs, h7, arcsAt, Finset.sum_filter, Fin.sum_univ_seven]
  fin_cases a <;> fin_cases c <;> first | exact absurd rfl h | simp [discSide]

/-- **Property of the source.** The opposite choice of sides is a transverse orientation too. -/
theorem isTransverseOrientation_compl (h : IsTransverseOrientation G x s) :
    IsTransverseOrientation G x fun t D => (s t D)ᶜ := by
  refine ⟨fun t D => (h.1 t D).symm.imp (fun h => (congrArg compl h).trans (compl_compl _))
    fun h => congrArg compl h, fun t a u σ hp c hc => (h.2 t a u σ hp c hc).imp fun D E h => ?_⟩
  simp only [Finset.mem_compl, h]

/-- **Property of the source.** A vector with a transverse orientation satisfies the matching
equations. -/
theorem satisfiesMatching (h : IsTransverseOrientation G x s) : SatisfiesMatching G x :=
  fun t a u σ hp c hc => by
    have hσ : σ c ≠ u.2 := fun he => hc (σ.injective (he.trans (G.pairing_opposite _ _ _ hp).symm))
    rw [← length_arcDiscs t hc, ← length_arcDiscs u.1 hσ]
    exact (h.2 t a u σ hp c hc).length_eq

/-- **Example.** A normal surface of triangles, such as the link of a vertex, has the transverse
orientation that turns each triangle to its corner. -/
theorem isTransverseOrientation_triangles (hx : SatisfiesMatching G x)
    (h : ∀ t k, 4 ≤ (k : Fin 7).val → x (t, k) = 0) :
    IsTransverseOrientation G x fun _ D => discSide D.1 := by
  have hD : ∀ t a c, ∀ D ∈ arcDiscs x t a c, c ∈ discSide D.1 := fun t a c D hD => by
    have hk : D.1.val < 4 := by
      by_contra hk
      exact (Fin.cast (h t D.1 (not_lt.1 hk)) D.2).elim0
    obtain ⟨k, -, hk'⟩ := List.mem_flatMap.1 hD
    dsimp only at hk'
    split_ifs at hk' with h1 h2 h3
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hk'
      have : ∀ (k : Fin 7) (c : Fin 4), k.val = c.val → c ∈ discSide k := by decide
      exact this k c h1
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hk'
      exact h3
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hk')
      exact absurd h2.1 (not_le.2 hk)
    · exact absurd hk' List.not_mem_nil
  refine ⟨fun _ _ => .inl rfl, fun t a u σ hp c hc => ?_⟩
  have hσ : σ c ≠ u.2 := fun he => hc (σ.injective (he.trans (G.pairing_opposite _ _ _ hp).symm))
  rw [List.forall₂_iff_zip, length_arcDiscs t hc, length_arcDiscs u.1 hσ]
  exact ⟨hx t a u σ hp c hc, fun {D E} h =>
    iff_of_true (hD t a c D (List.of_mem_zip h).1) (hD u.1 u.2 (σ c) E (List.of_mem_zip h).2)⟩

/-- **Example.** In the twisted tetrahedron the quadrilateral between the edges 01 and 23 is a
Möbius band with only one side, so it has no transverse orientation. -/
theorem not_isTransverseOrientation_moebius :
    ¬ ∃ s, IsTransverseOrientation twistedTetrahedron (fun p => if p.2 = 4 then 1 else 0) s := by
  rintro ⟨s, hs, h⟩
  have h1 := h 0 0 (0, 2) twistedMap rfl 1 (by decide)
  have h2 : arcDiscs (fun p : Fin 1 × Fin 7 => if p.2 = 4 then 1 else 0) 0 0 1 =
      [⟨4, 0, by decide⟩] := by decide
  have h3 : arcDiscs (fun p : Fin 1 × Fin 7 => if p.2 = 4 then 1 else 0) 0 2 (twistedMap 1) =
      [⟨4, 0, by decide⟩] := by decide
  rw [h2, h3, List.forall₂_cons] at h1
  rcases hs 0 ⟨4, 0, by decide⟩ with h4 | h4 <;> rw [h4] at h1 <;> exact absurd h1.1 (by decide)

/-- **Example.** Two parallel copies of the Möbius band in the twisted tetrahedron form an annulus,
the frontier of a neighbourhood of the Möbius band. It has the transverse orientation that turns
both copies away from each other. -/
theorem isTransverseOrientation_annulus :
    IsTransverseOrientation twistedTetrahedron (fun p => if p.2 = 4 then 2 else 0)
      fun _ D => if D.2.val = 0 then {0, 1} else {2, 3} := by
  let x : Fin 1 × Fin 7 → ℕ := fun p => if p.2 = 4 then 2 else 0
  let s (D : Σ k, Fin (x (0, k))) : Finset (Fin 4) := if D.2.val = 0 then {0, 1} else {2, 3}
  have h : ∀ a, ∀ p ∈ twistedTetrahedron.pairing (0, a), ∀ c, c ≠ a →
      List.Forall₂ (fun D E => c ∈ s D ↔ p.2 c ∈ s E) (arcDiscs x 0 a c)
        (arcDiscs x 0 p.1.2 (p.2 c)) := by decide
  refine ⟨by decide, fun t a u σ hp c hc => ?_⟩
  obtain rfl := Subsingleton.elim t 0
  obtain ⟨u, b⟩ := u
  obtain rfl := Subsingleton.elim u 0
  exact h a _ hp c hc

end Published3.NormalSurface.TransverseOrientationSanity
