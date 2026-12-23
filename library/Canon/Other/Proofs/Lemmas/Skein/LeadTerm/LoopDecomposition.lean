import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Basic
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.ConnectedParts

/-!
# Decomposition of standard colours into loops

Let two rules on the same discs carry leading-term data of one shape whose basis members are the
skeins of their colours, and let the skein of every connected crossingless diagram without turns be
that of a loop, the same loop for both rules. Then every standard colour is a sum of standard
colours of positive weight whose members are multiples of loops, and the member at the colour is a
multiple of their product.
-/

noncomputable section

namespace Canon.ChordCalculus.Rules

open StandardFaces

variable {β : Type*} [Fintype β] {k K K' : Type*} [Field k] [Ring K] [Algebra k K] [Ring K']
  [Algebra k K'] {C : Rules β k K} {C' : Rules β k K'}
  {S : Shape (β ⊕ Fin (Fintype.card (β × Bool) + 1))} {D : Data S k K} {D' : Data S k K'}
  {Γ : Type*} {g : Γ → K} {g' : Γ → K'}

/-- The member at a standard colour is, up to a scalar, the product of the members at standard
colours of positive weight that add up to it, each of them a multiple of a loop. -/
theorem exists_loop_decomposition (hpos : C'.pos = C.pos) (hdisc : C'.disc = C.disc)
    (hmon : colours C.pos_injective C.disc ≤ S.monoid) (hL : ∀ s ∈ S.L,
      s ∈ colours C.pos_injective C.disc)
    (hD : ∀ s : S.L, D.basis s = C.colourVal s) (hD' : ∀ s : S.L, D'.basis s = C'.colourVal s)
    (hloop : ∀ l, IsState C.disc l → IsCrossingless C.pos l → ¬HasTurn l → IsConnected C.disc l →
      ∃ γ, C.val l = g γ ∧ C'.val l = g' γ)
    (s : S.L) :
    ∃ L : List S.L,
      (s : β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ) = (L.map fun t : S.L =>
        (t : β ⊕ Fin (Fintype.card (β × Bool) + 1) → ℕ)).sum ∧
      (∀ t ∈ L, 0 < S.weight t ∧ ∃ (γ : Γ) (a b : k), a ≠ 0 ∧ b ≠ 0 ∧
        D.basis t = a • g γ ∧ D'.basis t = b • g' γ) ∧
      ∃ c : k, c ≠ 0 ∧ D.basis s = c • (L.map D.basis).prod := by
  obtain ⟨hl, hlc, hlt, hls⟩ := colourState_spec C.pos_injective C.disc_mono (hL s s.2)
  obtain ⟨P, hP, hsum, u, hu⟩ := C.exists_connected_parts hl hlc hlt
  rw [hls] at hsum hu
  have hmem : ∀ p ∈ P, colour C.pos p ∈ S.monoid := fun p hp =>
    hmon ((hP p hp).1.colour_mem_colours C.pos_injective (hP p hp).2.2.1)
  have hstd : ∀ p ∈ P, colour C.pos p ∈ S.L := fun p hp => by
    obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hp
    refine Shape.left_mem (hmem p hp)
      (t := (P₁.map (colour C.pos)).sum + (P₂.map (colour C.pos)).sum) ?_ ?_
    · refine add_mem (list_sum_mem fun x hx => ?_) (list_sum_mem fun x hx => ?_) <;>
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        exact hmem q (by simp [hq])
    · have h : colour C.pos p + ((P₁.map (colour C.pos)).sum + (P₂.map (colour C.pos)).sum) = s :=
          by
        rw [hsum, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        abel
      rw [h]
      exact s.2
  refine ⟨P.pmap (fun p hp => ⟨colour C.pos p, hstd p hp⟩) fun p hp => hp, ?_, ?_, ?_⟩
  · rw [List.map_pmap, List.pmap_eq_map]
    exact hsum
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_pmap.1 ht
    obtain ⟨hps, hpc, hpt, hpn⟩ := hP p hp
    refine ⟨Shape.weight_pos_of_ne_zero (hmem p hp) fun h => hpn.1 ?_, ?_⟩
    · refine List.eq_nil_of_length_eq_zero ?_
      rw [hps.length_eq_sum_colour (pos := C.pos), show colour C.pos p = 0 from h]
      simp
    obtain ⟨γ, hγ, hγ'⟩ := hloop p hps hpc hpt hpn
    obtain ⟨a, ha⟩ := C.unitMultiple_colourVal hps hpc hpt
    obtain ⟨b, hb⟩ := C'.unitMultiple_colourVal (l := p) (hdisc ▸ hps) (hpos ▸ hpc) hpt
    refine ⟨γ, ↑a⁻¹, ↑b⁻¹, a⁻¹.ne_zero, b⁻¹.ne_zero, ?_, ?_⟩
    · rw [hD, ← hγ, ha, smul_smul, Units.inv_mul, one_smul]
    · rw [hD', ← hγ', hb, smul_smul, Units.inv_mul, one_smul, hpos]
  · have hprod : ∀ Q : List (List (Port β × Port β)), (∀ q ∈ Q, q ∈ P) →
        ∃ w : k, w ≠ 0 ∧ (Q.map C.val).prod =
          w • (Q.map fun q => C.colourVal (colour C.pos q)).prod := by
      intro Q
      induction Q with
      | nil => exact fun _ => ⟨1, one_ne_zero, by simp⟩
      | cons q Q ih =>
        intro hQ
        obtain ⟨w, hw, e⟩ := ih fun r hr => hQ r (by simp [hr])
        obtain ⟨a, ha⟩ := C.unitMultiple_colourVal (hP q (hQ q (by simp))).1
          (hP q (hQ q (by simp))).2.1 (hP q (hQ q (by simp))).2.2.1
        refine ⟨a * w, mul_ne_zero a.ne_zero hw, ?_⟩
        rw [List.map_cons, List.prod_cons, ha, e, List.map_cons, List.prod_cons,
          smul_mul_smul_comm]
    obtain ⟨w, hw, e⟩ := hprod P fun q hq => hq
    refine ⟨u * w, mul_ne_zero u.ne_zero hw, ?_⟩
    rw [hD, hu, e, smul_smul, List.map_pmap]
    simp only [hD, List.pmap_eq_map]

end Canon.ChordCalculus.Rules

end
