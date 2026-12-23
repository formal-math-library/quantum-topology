import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Placement
import Mathlib.GroupTheory.Perm.Fin

/-!
# Signs of flags and the flag across a triangle

The sign of a flag is the sign of its tetrahedron times that of its order. It changes when two
vertices are exchanged, and when the last vertex is replaced by the one across the triangle of
the first three, as the two tetrahedra at a triangle induce opposite signs on it.

## Main definitions

* `flagSign F`, `permute F h`, `across F`.

## Main results

* `flagSign_permute`, `flagSign_across`;
* `exists_permute_of_place_eq`, `exists_permute_of_place_eq_of_zero`: flags which place given
  weights on one point.
-/

noncomputable section

open Set Function

namespace Canon.Kuperberg.TriangulationDiagram

open OrderedSimplicialComplex

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- The sign of the tetrahedron times the sign of the order. -/
def flagSign (F : Flag T) : ℤˣ :=
  T.sign F.1 * Equiv.Perm.sign F.2

/-- The flag with its vertices permuted. -/
def permute (F : Flag T) (h : Equiv.Perm (Fin 4)) : Flag T :=
  (F.1, F.2 * h)

theorem vertexAt_permute (F : Flag T) (h : Equiv.Perm (Fin 4)) (k : Fin 4) :
    vertexAt (permute F h) k = vertexAt F (h k) :=
  rfl

theorem flagSign_permute (F : Flag T) (h : Equiv.Perm (Fin 4)) :
    flagSign (permute F h) = flagSign F * Equiv.Perm.sign h := by
  simp [flagSign, permute, mul_assoc]

theorem place_permute (F : Flag T) (h : Equiv.Perm (Fin 4)) (f : Fin 4 → ℝ) :
    place (permute F h) f = place F (f ∘ h.symm) := by
  funext w
  simp only [place]
  exact Fintype.sum_equiv h _ _ fun k => by
    simp only [vertexAt_permute, comp_apply, Equiv.symm_apply_apply]
    congr

/-- The order preserving renumbering of the places other than `i` as those other than `j`, with
`i` sent to `j`. -/
def renumber (i j : Fin 4) : Equiv.Perm (Fin 4) :=
  (finSuccEquiv' i).trans (finSuccEquiv' j).symm

theorem renumber_self (i j : Fin 4) : renumber i j i = j := by
  simp [renumber]

theorem renumber_succAbove (i j : Fin 4) (l : Fin 3) :
    renumber i j (i.succAbove l) = j.succAbove l := by
  simp [renumber]

theorem sign_renumber (i j : Fin 4) :
    Equiv.Perm.sign (renumber i j) = (-1) ^ ((i : ℕ) + (j : ℕ)) := by
  revert i j
  decide

/-- The tetrahedron across the triangle of the first three vertices of a flag, with the place of
its new vertex. -/
def acrossCoface (F : Flag T) : T.Simplex 3 × Fin 4 :=
  coface T (F.1.face (F.2 3)) (-T.inducedSign (F.1, F.2 3))

/-- The flag across the triangle of the first three vertices. -/
def across (F : Flag T) : Flag T :=
  ((acrossCoface F).1, renumber (F.2 3) (acrossCoface F).2 * F.2)

theorem across_snd_three (F : Flag T) : (across F).2 3 = (acrossCoface F).2 :=
  renumber_self _ _

theorem vertexAt_across (F : Flag T) {k : Fin 4} (hk : k ≠ 3) :
    vertexAt (across F) k = vertexAt F k := by
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (x := F.2 k) (y := F.2 3) (F.2.injective.ne hk)
  show (acrossCoface F).1.1 (renumber _ _ (F.2 k)) = F.1.1 (F.2 k)
  rw [← hl, renumber_succAbove]
  exact congrFun (congrArg Subtype.val (coface_face T _ _)) l

theorem flagSign_across (F : Flag T) : flagSign (across F) = -flagSign F := by
  have h := inducedSign_coface T (F.1.face (F.2 3)) (-T.inducedSign (F.1, F.2 3))
  show T.sign (acrossCoface F).1 * Equiv.Perm.sign (_ * F.2) = _
  rw [map_mul, sign_renumber, pow_add]
  change T.sign (acrossCoface F).1 * (-1) ^ ((acrossCoface F).2 : ℕ) =
    -(T.sign F.1 * (-1) ^ (F.2 3 : ℕ)) at h
  calc T.sign (acrossCoface F).1 * ((-1) ^ (F.2 3 : ℕ) * (-1) ^ ((acrossCoface F).2 : ℕ) *
        Equiv.Perm.sign F.2)
      = T.sign (acrossCoface F).1 * (-1) ^ ((acrossCoface F).2 : ℕ) *
          ((-1) ^ (F.2 3 : ℕ) * Equiv.Perm.sign F.2) := by ac_rfl
    _ = -(T.sign F.1 * Equiv.Perm.sign F.2) := by
        rw [h, neg_mul, ← mul_assoc, mul_assoc (T.sign F.1), ← sq,
          Int.units_sq, mul_one]

theorem vertexAt_three_ne_across (F : Flag T) (k : Fin 4) :
    vertexAt F 3 ≠ vertexAt (across F) k := by
  intro h
  by_cases hk : k = 3
  · subst hk
    have hv : F.1.vertices = (acrossCoface F).1.vertices := by
      have e1 := Simplex.vertices_face F.1 (F.2 3)
      have e2 := Simplex.vertices_face (acrossCoface F).1 (acrossCoface F).2
      rw [show (acrossCoface F).1.face (acrossCoface F).2 = F.1.face (F.2 3) from
        coface_face T _ _, e1] at e2
      have h' : F.1.1 (F.2 3) = (acrossCoface F).1.1 (acrossCoface F).2 := by
        rw [← across_snd_three]; exact h
      rw [← Finset.insert_erase (s := F.1.vertices) (a := F.1.1 (F.2 3))
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        ← Finset.insert_erase (s := (acrossCoface F).1.vertices)
          (a := (acrossCoface F).1.1 (acrossCoface F).2)
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)), e2, h']
    have hτ := Simplex.eq_of_vertices_eq hv
    have hi : F.2 3 = (acrossCoface F).2 := by
      refine F.1.injective ?_
      have h' : F.1.1 (F.2 3) = (acrossCoface F).1.1 (acrossCoface F).2 := by
        rw [← across_snd_three]; exact h
      rwa [← hτ] at h'
    have hs := inducedSign_coface T (F.1.face (F.2 3)) (-T.inducedSign (F.1, F.2 3))
    rw [show coface T _ _ = acrossCoface F from rfl,
      show acrossCoface F = (F.1, F.2 3) from Prod.ext hτ.symm hi.symm] at hs
    rcases Int.units_eq_one_or (T.inducedSign (F.1, F.2 3)) with e | e <;> rw [e] at hs <;>
      exact absurd hs (by decide)
  · exact absurd (vertexAt_injective F (h.trans (vertexAt_across F hk))) (Ne.symm hk)

theorem place_across_of_eq_zero (F : Flag T) {f : Fin 4 → ℝ} (hf : f 3 = 0) :
    place (across F) f = place F f := by
  funext w
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases eq_or_ne k 3 with rfl | hk
  · simp [hf]
  · rw [vertexAt_across F hk]

theorem permute_eq_of_vertices_eq {F F' : Flag T}
    (h : F.1.vertices = F'.1.vertices) : ∃ p, F' = permute F p :=
  ⟨F.2⁻¹ * F'.2, Prod.ext (Simplex.eq_of_vertices_eq h).symm (by simp [permute])⟩

/-- Flags placing weights without zeros on one point differ by a permutation keeping the
weights. -/
theorem exists_permute_of_place_eq {F F' : Flag T} {f : Fin 4 → ℝ} (hf : ∀ k, f k ≠ 0)
    (h : place F f = place F' f) : ∃ p : Equiv.Perm (Fin 4), F' = permute F p ∧ f ∘ p = f := by
  have hsub : F'.1.vertices ⊆ F.1.vertices := fun w hw => by
    obtain ⟨k, rfl⟩ := exists_vertexAt_eq hw
    rcases place_apply_cases F f (vertexAt F' k) with ⟨l, hl, -⟩ | ⟨-, e⟩
    · exact hl ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rw [h, place_vertexAt] at e
      exact absurd e (hf k)
  obtain ⟨p, rfl⟩ := permute_eq_of_vertices_eq (Finset.eq_of_subset_of_card_le hsub
    (by rw [Simplex.card_vertices, Simplex.card_vertices])).symm
  refine ⟨p, rfl, funext fun k => ?_⟩
  have := congrFun h (vertexAt F (p k))
  rwa [place_vertexAt, ← vertexAt_permute, place_vertexAt] at this

/-- Flags placing weights with only the last one zero on one point differ by a permutation keeping
the weights and possibly by the change across the triangle. -/
theorem exists_permute_of_place_eq_of_zero {F F' : Flag T} {f : Fin 4 → ℝ}
    (hf : ∀ k, k ≠ 3 → f k ≠ 0) (hf3 : f 3 = 0) (h : place F f = place F' f) :
    ∃ p : Equiv.Perm (Fin 4), p 3 = 3 ∧ f ∘ p = f ∧
      (F' = permute F p ∨ F' = permute (across F) p) := by
  have key : ∀ k, k ≠ 3 → ∃ l, l ≠ 3 ∧ vertexAt F' l = vertexAt F k ∧ f l = f k := fun k hk => by
    have hw := congrFun h (vertexAt F k)
    rw [place_vertexAt] at hw
    rcases place_apply_cases F' f (vertexAt F k) with ⟨l, hl, e⟩ | ⟨-, e⟩ <;> rw [e] at hw
    · exact ⟨l, fun hl3 => hf k hk (by rw [hw, hl3, hf3]), hl, hw.symm⟩
    · exact absurd hw (hf k hk)
  -- the faces opposite the last vertices agree
  have hface : F.1.face (F.2 3) = F'.1.face (F'.2 3) := by
    refine Simplex.eq_of_vertices_eq (Finset.eq_of_subset_of_card_le (fun w hw => ?_)
      (by rw [Simplex.card_vertices, Simplex.card_vertices]))
    rw [Simplex.vertices_face, Finset.mem_erase] at hw ⊢
    obtain ⟨k, rfl⟩ := exists_vertexAt_eq hw.2
    obtain ⟨l, hl3, hl, -⟩ := key k fun e => hw.1 (by rw [e]; rfl)
    rw [← hl]
    exact ⟨fun e => hl3 (vertexAt_injective F' (by exact e)),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have fin : ∀ G : Flag T, G.1 = F'.1 → G.2 3 = F'.2 3 → (∀ k, k ≠ 3 → vertexAt G k =
      vertexAt F k) →
      ∃ p : Equiv.Perm (Fin 4), p 3 = 3 ∧ f ∘ p = f ∧ F' = permute G p := by
    intro G hτ h3 hG
    obtain ⟨p, hp⟩ := permute_eq_of_vertices_eq (F := G) (F' := F') (by rw [hτ])
    have hv : ∀ k, vertexAt F' k = vertexAt G (p k) := fun k => by rw [hp, vertexAt_permute]
    have hp3 : p 3 = 3 := vertexAt_injective G (by rw [← hv]; simp [vertexAt, hτ, h3])
    refine ⟨p, hp3, funext fun k => ?_, hp⟩
    rcases eq_or_ne k 3 with rfl | hk
    · simp [hp3]
    · have hk' : p k ≠ 3 := fun e => hk (p.injective (e.trans hp3.symm))
      obtain ⟨l, -, hl, hfl⟩ := key (p k) hk'
      rw [← hG (p k) hk', ← hv, (vertexAt_injective F').eq_iff] at hl
      rw [comp_apply, ← hfl, hl]
  by_cases hε : T.inducedSign (F'.1, F'.2 3) = T.inducedSign (F.1, F.2 3)
  · have e := eq_coface T (q := (F'.1, F'.2 3)) hface.symm hε
    rw [← eq_coface T (q := (F.1, F.2 3)) rfl rfl] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨p, hp3, hpf, hp⟩ := fin F e1.symm e2.symm fun _ _ => rfl
    exact ⟨p, hp3, hpf, .inl hp⟩
  · have e := eq_coface T (q := (F'.1, F'.2 3)) hface.symm
      (ε := -T.inducedSign (F.1, F.2 3)) (by
        rcases Int.units_eq_one_or (T.inducedSign (F'.1, F'.2 3)) with a | a <;>
          rcases Int.units_eq_one_or (T.inducedSign (F.1, F.2 3)) with b | b <;>
            rw [a, b] at hε ⊢ <;> first | rfl | exact absurd rfl hε)
    obtain ⟨p, hp3, hpf, hp⟩ := fin (across F) (congrArg Prod.fst e).symm
      ((across_snd_three F).trans (congrArg Prod.snd e).symm) fun k hk => vertexAt_across F hk
    exact ⟨p, hp3, hpf, .inr hp⟩

end Canon.Kuperberg.TriangulationDiagram

end
