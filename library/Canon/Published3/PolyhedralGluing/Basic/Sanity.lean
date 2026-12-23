import Canon.Published3.PolyhedralGluing.Basic
import Canon.CombinatorialMap.Basic
import Canon.Lemmas.Links3.PolyhedralGluing.Examples

/-!
# Tests for gluings of polyhedra

* The sides of a glued face are glued to the sides of another face, which follow each other in the
  opposite order.
* The surfaces of the polyhedra are combinatorial maps in the sense of `CombinatorialMapB`.
* The lens space `L(n, k)` is a ball whose surface has an upper and a lower face with `n` sides,
  glued by a rotation. Two of its edges are one edge of the manifold when they differ by a multiple
  of `k`.
* The links of the vertices form a surface in every gluing of polyhedra.
* Arcs of one face do not cross.
-/

namespace Published3.PolyhedralGluing.Sanity

open Equiv

universe u

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-- Property. A glued face is glued as a whole, and to another face. -/
theorem glue_ne_of_sameCycle {d e : D} (hd : G.glue d ≠ d) (h : G.next.SameCycle d e) :
    G.glue e ≠ e ∧ ¬ G.next.SameCycle d (G.glue e) :=
  ⟨G.glue_ne_of_sameCycle h hd,
    fun h1 => G.not_sameCycle_glue e (G.glue_ne_of_sameCycle h hd) (h.symm.trans h1)⟩

/-- Property. The gluing reverses the boundary of a glued face. -/
theorem glue_iterate_next {d : D} (hd : G.glue d ≠ d) (n : ℕ) :
    (G.next ^ n) (G.glue ((G.next ^ n) d)) = G.glue d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : G.glue ((G.next ^ n) d) ≠ (G.next ^ n) d := G.glue_ne_of_sameCycle ⟨n, by simp⟩ hd
    have h1 : (G.next ^ (n + 1)) d = G.next ((G.next ^ n) d) := by rw [pow_succ']; rfl
    have h2 (x : D) : (G.next ^ (n + 1)) x = (G.next ^ n) (G.next x) := by rw [pow_succ]; rfl
    rw [h2, h1, G.next_glue_next _ h, ih]

/-- Comparison. The surfaces of the polyhedra are a combinatorial map, whose dual turns from one
side of a face to the next, and every combinatorial map arises in this way. -/
theorem exists_combinatorialMap {D : Type u} [Finite D] (next flip : Perm D) :
    (∃ G : PolyhedralGluing D, G.next = next ∧ G.flip = flip) ↔
      ∃ (V E F : Type u) (M : CombinatorialMapB D V E F), M.dual.rot = next ∧ M.flip = flip := by
  constructor
  · rintro ⟨G, rfl, rfl⟩
    let edges : Setoid D :=
      { r := fun d d' => d' = d ∨ d' = G.flip d
        iseqv :=
          { refl := fun _ => Or.inl rfl
            symm := by
              rintro d _ (rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr (G.flip_flip d).symm
            trans := by
              rintro d _ _ (rfl | rfl) (rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact Or.inr rfl
              · exact Or.inl (G.flip_flip d) } }
    refine ⟨Quotient (Perm.SameCycle.setoid (G.flip * G.next⁻¹)), Quotient edges,
      Quotient (Perm.SameCycle.setoid ((G.flip * G.next⁻¹)⁻¹ * G.flip)),
      { rot := G.flip * G.next⁻¹
        flip := G.flip
        vert := Quotient.mk _
        edge := Quotient.mk _
        face := Quotient.mk _
        flip_flip := G.flip_flip
        flip_ne := G.flip_ne
        vert_surjective := Quotient.mk_surjective
        edge_surjective := Quotient.mk_surjective
        face_surjective := Quotient.mk_surjective
        vert_eq_iff := fun _ _ => Quotient.eq
        edge_eq_iff := fun _ _ => Quotient.eq
        face_eq_iff := fun _ _ => Quotient.eq }, ?_, rfl⟩
    change (G.flip * G.next⁻¹)⁻¹ * G.flip = G.next
    rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
  · rintro ⟨V, E, F, M, rfl, rfl⟩
    exact ⟨⟨M.dual.rot, M.flip, 1, M.flip_flip, M.flip_ne, fun _ => rfl, fun _ h => absurd rfl h,
      fun _ h => absurd rfl h⟩, rfl, rfl⟩

/-- Value. In the lens space `L(n, k)`, two sides are on one edge of the manifold when their
positions on the equator differ by a multiple of `k`. -/
theorem exists_closure_lens_iff (n : ℕ) [NeZero n] (k : ZMod n) (d e : ZMod n × Bool) :
    (∃ s ∈ Subgroup.closure {(lens n k).flip, (lens n k).glue}, s d = e) ↔
      e.1 - d.1 ∈ AddSubgroup.zmultiples k := by
  set H := Subgroup.closure {(lens n k).flip, (lens n k).glue}
  constructor
  · rintro ⟨s, hs, rfl⟩
    induction hs using Subgroup.closure_induction generalizing d with
    | mem s hs =>
      obtain rfl | rfl := hs
      · exact (sub_self d.1).symm ▸ zero_mem _
      · obtain ⟨i, _ | _⟩ := d
        · exact ⟨-1, by simp [lens]⟩
        · exact ⟨1, by simp [lens]⟩
    | one => exact (sub_self d.1).symm ▸ zero_mem _
    | mul s t _ _ hs ht =>
      rw [← sub_add_sub_cancel _ (t d).1]
      exact add_mem (hs (t d)) (ht d)
    | inv s _ hs =>
      simpa using neg_mem (hs (s⁻¹ d))
  · rintro ⟨m, hm⟩
    have h1 : ∀ (i : ZMod n) (b c : Bool), ∃ s ∈ H, s (i, b) = (i, c) := by
      intro i b c
      obtain rfl | rfl : c = b ∨ c = !b := by revert b c; decide
      · exact ⟨1, one_mem _, rfl⟩
      · exact ⟨_, Subgroup.subset_closure (Or.inl rfl), rfl⟩
    have h2 : ∀ i : ZMod n, ∃ s ∈ H, s (i, true) = (i + k, true) := by
      intro i
      exact ⟨_, mul_mem (Subgroup.subset_closure (Or.inl rfl))
        (Subgroup.subset_closure (Or.inr rfl)), rfl⟩
    have h3 : ∀ (m : ℤ) (i : ZMod n), ∃ s ∈ H, s (i, true) = (i + m • k, true) := by
      intro m i
      induction m with
      | zero => exact ⟨1, one_mem _, by simp⟩
      | succ m ih =>
        obtain ⟨s, hs, h⟩ := ih
        obtain ⟨t, ht, h'⟩ := h2 (i + (m : ℤ) • k)
        exact ⟨t * s, mul_mem ht hs, by rw [Perm.mul_apply, h, h', add_smul, one_smul, add_assoc]⟩
      | pred m ih =>
        obtain ⟨s, hs, h⟩ := ih
        obtain ⟨t, ht, h'⟩ := h2 (i + (-(m : ℤ) - 1) • k)
        refine ⟨t⁻¹ * s, mul_mem (inv_mem ht) hs, ?_⟩
        rw [Perm.mul_apply, h, Perm.inv_eq_iff_eq, h', sub_smul, one_smul, ← add_sub_assoc,
          sub_add_cancel]
    obtain ⟨s, hs, hs'⟩ := h1 d.1 d.2 true
    obtain ⟨t, ht, ht'⟩ := h3 m d.1
    obtain ⟨u, hu, hu'⟩ := h1 e.1 true e.2
    refine ⟨u * (t * s), mul_mem hu (mul_mem ht hs), ?_⟩
    have hm' : m • k = e.1 - d.1 := hm
    rw [Perm.mul_apply, Perm.mul_apply, hs', ht', hm', add_sub_cancel, hu']

/-- Value. The links of the vertices cut off all corners of the faces: from the second crossing on a
side an arc leads to the first crossing on the next side. -/
theorem vertexLink_arc (d : D) :
    G.vertexLink.arc ⟨d, (1 : Fin 2)⟩ = ⟨G.next d, (0 : Fin 2)⟩ :=
  rfl

/-- Property. Arcs do not cross: if there is one crossing on each side, no arc leads from a side to
the side after the next one. -/
theorem arc_fst_ne (A : G.DiscSystem) (hA : ∀ d, A.count d = 1) (p : Crossing A.count) :
    (A.arc p).1 ≠ G.next (G.next p.1) := by
  intro h
  have hext {p q : Crossing A.count} (h : p.1 = q.1) : p = q :=
    Crossing.ext_val h (by have := p.2.2; have := q.2.2; simp only [hA] at *; omega)
  have h1 (r : Crossing A.count) : G.nextPlace _ r.place = ⟨G.next r.1, 0⟩ :=
    G.nextPlace_of_eq (x := r.place) (by
      have := r.2.2
      simp only [Crossing.place, Fin.val_succ, hA] at *
      omega)
  have h2 (r : Crossing A.count) : G.nextPlace A.count ⟨r.1, 0⟩ = r.place :=
    (G.nextPlace_of_lt (x := ⟨r.1, 0⟩) (by simp [hA])).trans (Place.ext_val rfl (by
      have := r.2.2
      simp only [Crossing.place, Fin.val_succ, Fin.val_zero, hA] at *
      omega))
  let q : Crossing A.count := ⟨G.next p.1, ⟨0, by simp [hA]⟩⟩
  have hp2 : (G.nextPlace A.count)^[2] p.place = q.place := (congrArg _ (h1 p)).trans (h2 q)
  have hp3 : (G.nextPlace A.count)^[3] p.place = ⟨G.next q.1, 0⟩ := by
    rw [Function.iterate_succ_apply', hp2, h1]
  have hp4 : (G.nextPlace A.count)^[4] p.place = (A.arc p).place := by
    rw [Function.iterate_succ_apply', hp3, ← h2, h]
  have hq : q ≠ A.arc p := fun hq => by
    have h3 : p.1 = G.next p.1 := G.next.injective ((congrArg Sigma.fst hq).trans h)
    exact A.arc_ne p (hext (h.trans (by rw [← h3, ← h3])))
  have hpass : G.Passes A.count p.place (A.arc p).place q.place := by
    refine ⟨2, two_pos, hp2, fun j hj => ?_⟩
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact fun h => A.arc_ne p (Crossing.place_injective h).symm
    · exact fun h => (A.arc p).place_ne _ (h.symm.trans (h1 p))
    · exact fun h => hq (Crossing.place_injective (hp2.symm.trans h))
  obtain ⟨k, hk, hk1, hk2⟩ := A.passes_arc p q hpass
  have hk4 : k < 4 := lt_of_not_ge fun h => hk2 4 h hp4
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · exact (A.arc q).place_ne _ (hk1.symm.trans (h1 p))
  · exact A.arc_ne q (Crossing.place_injective (hk1.symm.trans hp2))
  · exact (A.arc q).place_ne _ (hk1.symm.trans hp3)

/-- Property. The arcs of a surface correspond across a glued face: from the side to which `d` is
glued arcs lead to the sides to which those from `d` lead. -/
theorem exists_arc_glue_iff (S : G.Surface) {d : D} (hd : G.glue d ≠ d) (e : D) :
    (∃ i, (S.arc ⟨G.glue d, i⟩).1 = G.glue e) ↔ ∃ i, (S.arc ⟨d, i⟩).1 = e := by
  have h : ∀ {d : D}, G.glue d ≠ d → ∀ {e : D}, (∃ i, (S.arc ⟨d, i⟩).1 = e) →
      ∃ i, (S.arc ⟨G.glue d, i⟩).1 = G.glue e := by
    rintro d hd e ⟨i, rfl⟩
    exact ⟨_, congrArg Sigma.fst (S.arc_glue ⟨d, i⟩ hd)⟩
  refine ⟨fun h1 => ?_, h hd⟩
  have h2 := h (by rw [G.glue_glue]; exact hd.symm) h1
  rwa [G.glue_glue, G.glue_glue] at h2

end Published3.PolyhedralGluing.Sanity
