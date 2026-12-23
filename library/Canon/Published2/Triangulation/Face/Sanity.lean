/-
Tests for the faces of a complex glued from tetrahedra.
-/
import Canon.Published2.Triangulation.Face

/-!
# Tests for the faces of a complex glued from tetrahedra
-/

namespace Published2.Triangulation.FaceSanity

open Set

variable {τ : Type*} (g : TetrahedralGluing τ)

variable {g} in
/-- Two faces of tetrahedra give the same `face` exactly when they are equal or glued together. -/
theorem face_eq_face_iff {t t' : τ} {a a' : Fin 4} :
    face g t a = face g t' a' ↔ (t', a') = (t, a) ∨ (t', a') = g.partner (t, a) := by
  constructor
  · intro h
    have hrel : ∀ x y, g.partner x = y → (x = (t, a) ∨ x = g.partner (t, a)) =
        (y = (t, a) ∨ y = g.partner (t, a)) := by
      rintro x _ rfl
      refine propext ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        · exact .inr rfl
        · exact .inl (g.partner_partner _)
      · rintro (h | h)
        · exact .inr (by rw [← h, g.partner_partner])
        · exact .inl (by rw [← g.partner_partner x, h, g.partner_partner])
    exact (iff_of_eq (congrArg (Quot.lift _ hrel) h)).1 (.inl rfl)
  · rintro (h | h)
    · exact congrArg (Quot.mk _) h.symm
    · exact Quot.sound h.symm

/-- Every face of the complex is the `face` that some tetrahedron gives. -/
theorem exists_face_eq (f : g.Face) : ∃ t a, face g t a = f := by
  obtain ⟨⟨t, a⟩, rfl⟩ := Quot.exists_rep f
  exact ⟨t, a, rfl⟩

/-- There are twice as many faces as tetrahedra. -/
theorem card_face [Finite τ] : Nat.card g.Face = 2 * Nat.card τ := by
  have hfib (f : g.Face) : Nat.card {x : τ × Fin 4 // face g x.1 x.2 = f} = 2 := by
    obtain ⟨t, a, rfl⟩ := exists_face_eq g f
    have : {x : τ × Fin 4 | face g x.1 x.2 = face g t a} = {(t, a), g.partner (t, a)} := by
      ext x
      exact eq_comm.trans face_eq_face_iff
    exact (congrArg ncard this).trans (ncard_pair (g.partner_ne _).symm)
  have : Finite g.Face := Quot.finite _
  have := Fintype.ofFinite g.Face
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv fun x : τ × Fin 4 => face g x.1 x.2)
  rw [Nat.card_sigma, Finset.sum_congr rfl fun f _ => hfib f, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fin, smul_eq_mul] at h
  omega

/-- The part of the glued complex that the face of the tetrahedron `t` opposite `a` covers. -/
def region (t : τ) (a : Fin 4) : Set g.space :=
  (fun x : stdSimplex ℝ (Fin 4) => Quot.mk g.Glued ⟨t, x⟩) '' {x | (x : Fin 4 → ℝ) a = 0}

theorem region_partner (f : τ × Fin 4) :
    region g (g.partner f).1 (g.partner f).2 = region g f.1 f.2 := by
  have key (f : τ × Fin 4) : region g f.1 f.2 ⊆ region g (g.partner f).1 (g.partner f).2 := by
    rintro _ ⟨x, hx, rfl⟩
    let e := g.vertexMap f
    have hy : (fun c => (x : Fin 4 → ℝ) (e.symm c)) ∈ stdSimplex ℝ (Fin 4) :=
      ⟨fun c => x.2.1 _, (Equiv.sum_comp e.symm _).trans x.2.2⟩
    refine ⟨⟨_, hy⟩, ?_, (Quot.sound ⟨f.2, hx, rfl, fun c => ?_⟩).symm⟩
    · show (x : Fin 4 → ℝ) (e.symm (g.partner f).2) = 0
      rw [← g.vertexMap_self f, Equiv.symm_apply_apply]
      exact hx
    · show (x : Fin 4 → ℝ) (e.symm (e c)) = _
      rw [Equiv.symm_apply_apply]
  refine subset_antisymm ?_ (key f)
  have := key (g.partner f)
  rwa [g.partner_partner] at this

/-- Two faces of tetrahedra give the same `face` exactly when they cover the same part of the
glued complex. -/
theorem face_eq_face_iff_region {t t' : τ} {a a' : Fin 4} :
    face g t a = face g t' a' ↔ region g t a = region g t' a' := by
  constructor
  · intro h
    obtain h | h := face_eq_face_iff.1 h
    · exact congrArg (fun f : τ × Fin 4 => region g f.1 f.2) h.symm
    · exact (region_partner g _).symm.trans
        (congrArg (fun f : τ × Fin 4 => region g f.1 f.2) h.symm)
  · -- the points inside the faces of tetrahedra that give this face are glued to no others
    intro h
    let P (x : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Prop :=
      ∃ b, (∀ c, (x.2 : Fin 4 → ℝ) c = 0 ↔ c = b) ∧ face g x.1 b = face g t a
    have hP : ∀ x y, g.Glued x y → P x = P y := by
      rintro x y ⟨b, hb, hpart, hv⟩
      have hface : face g x.1 b = face g y.1 (g.vertexMap (x.1, b) b) := by
        rw [face_eq_face_iff, ← hpart, g.vertexMap_self (x.1, b)]
        exact .inr rfl
      refine propext ⟨?_, ?_⟩
      · rintro ⟨b', hb', h'⟩
        obtain rfl := (hb' b).1 hb
        refine ⟨_, fun c => ?_, hface.symm.trans h'⟩
        obtain ⟨c, rfl⟩ := (g.vertexMap (x.1, b)).surjective c
        rw [hv, hb', EmbeddingLike.apply_eq_iff_eq]
      · rintro ⟨b', hb', h'⟩
        obtain rfl := (hb' _).1 ((hv b).trans hb)
        refine ⟨b, fun c => ?_, hface.trans h'⟩
        rw [← hv, hb', EmbeddingLike.apply_eq_iff_eq]
    have hx : (fun c => if c = a then 0 else 1 / 3 : Fin 4 → ℝ) ∈ stdSimplex ℝ (Fin 4) := by
      refine ⟨fun c => ?_, ?_⟩
      · show (0 : ℝ) ≤ if c = a then 0 else 1 / 3
        split_ifs <;> norm_num
      · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
          Finset.filter_ne' _ a, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
        norm_num
    have hmem : Quot.mk g.Glued ⟨t, _, hx⟩ ∈ region g t a := ⟨⟨_, hx⟩, if_pos rfl, rfl⟩
    rw [h] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    have hPx : P ⟨t, _, hx⟩ := by
      refine ⟨a, fun c => ?_, rfl⟩
      show (if c = a then 0 else 1 / 3 : ℝ) = 0 ↔ c = a
      split_ifs with hc <;> simp [hc]
    obtain ⟨b, hb, hb'⟩ := (iff_of_eq (congrArg (Quot.lift P hP) hyx)).2 hPx
    obtain rfl := (hb a').1 hy
    exact hb'.symm

end Published2.Triangulation.FaceSanity
