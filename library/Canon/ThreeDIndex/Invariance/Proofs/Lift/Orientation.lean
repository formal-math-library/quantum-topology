/-
The orientations that lifted tetrahedra induce on common triangles.
-/
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Pairing

/-!
# Orientations at common triangles

Two lifted sides with one triangle have the same orientation when the map of the vertices between
them is even; this passes across gluings, which are odd.  For tetrahedra with their vertices named
in a set of five points it is a condition on the signs of the two orders, so the orders around a
bipyramid are fixed by that of one tetrahedron and one such agreement.

## Main definitions

* `SpineCalculus.Development.SameSide`: two sides with one triangle and one orientation.

## Main results

* `SpineCalculus.Development.SameSide.nb`: it passes across gluings.
* `SpineCalculus.Development.sameSide_iff_sign`, `SpineCalculus.Development.sign_of_glued`
-/

noncomputable section

open Finset Function Equiv TuraevViro TuraevViro.GluedTetrahedra
open SpineCalculus.PolygonFlips

namespace SpineCalculus

/-- Permutations that agree at all points but one are equal. -/
theorem perm_eq_of_forall_ne {α : Type*} {e f : Perm α} {b : α}
    (h : ∀ a, a ≠ b → e a = f a) : e = f := by
  refine Equiv.ext fun a => ?_
  by_cases ha : a = b
  · subst ha
    obtain ⟨x, hx⟩ := e.surjective (f a)
    by_cases hxa : x = a
    · exact hxa ▸ hx
    · exact absurd (f.injective ((h x hxa).symm.trans hx)) hxa
  · exact h a ha

namespace Development

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} {G P : Type*} [Group G] [MulAction G P] {D : Development T G P}
  {D' : Development T' G P}

/-- The sides have one triangle and the map of the vertices between them is even. -/
def SameSide (D : Development T G P) (D' : Development T' G P) (s : (G × T.Tet) × Fin 4)
    (s' : (G × T'.Tet) × Fin 4) : Prop :=
  ∃ ρ : Perm (Fin 4), Perm.sign ρ = 1 ∧ ρ s.2 = s'.2 ∧
    ∀ a, a ≠ s.2 → D'.liftVert s'.1 (ρ a) = D.liftVert s.1 a

/-- Sides of one orientation are glued to sides of one orientation. -/
theorem SameSide.nb (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal)
    {s : (G × T.Tet) × Fin 4} {s' : (G × T'.Tet) × Fin 4} (h : SameSide D D' s s') :
    SameSide D D' (D.liftNb s) (D'.liftNb s') := by
  obtain ⟨L, b⟩ := s
  obtain ⟨L', b'⟩ := s'
  obtain ⟨ρ, hρ, hb, hv⟩ := h
  simp only at hb hv
  refine ⟨T'.gluingPerm L'.2 b' * ρ * (T.gluingPerm L.2 b)⁻¹, ?_, ?_, ?_⟩
  · simp [hρ, hT.sign_gluingPerm, hT'.sign_gluingPerm]
  · show _ = (T'.neighbourSide L'.2 b').2
    simp only [liftNb, Perm.mul_apply, Perm.inv_def]
    rw [← T.gluingPerm_apply_self L.2 b, Equiv.symm_apply_apply, hb, T'.gluingPerm_apply_self]
  · intro c hc
    obtain ⟨a, rfl⟩ := (T.gluingPerm L.2 b).surjective c
    have ha : a ≠ b := fun e => hc (e ▸ T.gluingPerm_apply_self _ _)
    simp only [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply]
    rw [D'.liftVert_liftNb L' (hb ▸ ρ.injective.ne ha), hv a ha, D.liftVert_liftNb L ha]

/-- Translates of sides of one orientation have one orientation. -/
theorem SameSide.mul (γ : G) {s : (G × T.Tet) × Fin 4} {s' : (G × T'.Tet) × Fin 4}
    (h : SameSide D D' s s') :
    SameSide D D' ((γ * s.1.1, s.1.2), s.2) ((γ * s'.1.1, s'.1.2), s'.2) := by
  obtain ⟨ρ, hρ, hb, hv⟩ := h
  exact ⟨ρ, hρ, hb, fun a ha => by rw [D'.liftVert_mul, D.liftVert_mul, hv a ha]⟩

/-! ### Named vertices -/

/-- The sign of the passage between the tetrahedra that miss `m` and `m'` among five points. -/
def transitionSign (m m' : Fin 5) : ℤˣ :=
  if ((m : ℕ) + m') % 2 = 0 then -1 else 1

/-- The passage between the names of the vertices in two such tetrahedra. -/
theorem exists_transition : ∀ m m' : Fin 5, m ≠ m' → ∃ C : Perm (Fin 4),
    Perm.sign C = transitionSign m m' ∧ ∀ x, m.succAbove x ≠ m' →
      m'.succAbove (C x) = m.succAbove x := by
  unfold transitionSign
  decide +kernel

variable {p : Fin 5 → P} (hp : Injective p)

/-- The order of the vertices of a tetrahedron among the five points. -/
theorem exists_order [DecidableEq P] {L : G × T.Tet} (hinj : Injective (D.liftVert L)) {m : Fin 5}
    (h : tetVerts D.liftVert L = univ.image (p ∘ m.succAbove)) :
    ∃ O : Perm (Fin 4), ∀ a, D.liftVert L a = p (m.succAbove (O a)) := by
  have hmem : ∀ a, ∃ x, p (m.succAbove x) = D.liftVert L a := fun a => by
    have : D.liftVert L a ∈ univ.image (p ∘ m.succAbove) := h ▸ mem_image_of_mem _ (mem_univ a)
    simpa using this
  choose O hO using hmem
  exact ⟨Equiv.ofBijective O (Finite.injective_iff_bijective.1 fun a b e =>
    hinj (by rw [← hO, e, hO])), fun a => (hO a).symm⟩

include hp

/-- **Named sides have one orientation exactly when the signs of the orders differ by that of the
passage.** -/
theorem sameSide_iff_sign {L : G × T.Tet} {L' : G × T'.Tet} {O O' : Perm (Fin 4)} {m m' : Fin 5}
    (hO : ∀ a, D.liftVert L a = p (m.succAbove (O a)))
    (hO' : ∀ a, D'.liftVert L' a = p (m'.succAbove (O' a))) (hm : m ≠ m') {b b' : Fin 4}
    (hb : m.succAbove (O b) = m') (hb' : m'.succAbove (O' b') = m) :
    SameSide D D' (L, b) (L', b') ↔ Perm.sign O' = transitionSign m m' * Perm.sign O := by
  obtain ⟨C, hC, hCx⟩ := exists_transition m m' hm
  have hne : ∀ a, a ≠ b → m.succAbove (O a) ≠ m' := fun a ha e =>
    ha (O.injective (m.succAbove_right_injective (e.trans hb.symm)))
  have key : ∀ {ρ : Perm (Fin 4)}, (∀ a, a ≠ b → D'.liftVert L' (ρ a) = D.liftVert L a) →
      ρ = O'⁻¹ * C * O := fun {ρ} hρ => perm_eq_of_forall_ne fun a ha => by
    have := hρ a ha
    rw [hO', hO, ← hCx _ (hne a ha)] at this
    simp [m'.succAbove_right_injective (hp this).symm]
  constructor
  · rintro ⟨ρ, hρ, -, hv⟩
    rw [key hv] at hρ
    simp only [Perm.sign_mul, Perm.sign_inv, hC] at hρ
    calc Perm.sign O' = Perm.sign O' * (Perm.sign O' * transitionSign m m' * Perm.sign O) := by
          rw [hρ, mul_one]
      _ = transitionSign m m' * Perm.sign O := by
          rw [← mul_assoc, ← mul_assoc, Int.units_mul_self, one_mul]
  · intro hs
    have hv : ∀ a, a ≠ b → D'.liftVert L' ((O'⁻¹ * C * O) a) = D.liftVert L a := fun a ha => by
      simp [hO', hO, hCx _ (hne a ha)]
    refine ⟨O'⁻¹ * C * O, ?_, ?_, hv⟩
    · simp only [Perm.sign_mul, Perm.sign_inv, hC, hs]
      rw [mul_assoc, Int.units_mul_self]
    · show (O'⁻¹ * C * O) b = b'
      by_contra hne'
      obtain ⟨a, ha⟩ := (O'⁻¹ * C * O).surjective b'
      have hab : a ≠ b := fun e => hne' (e ▸ ha)
      have := hv a hab
      rw [ha, hO', hb', hO] at this
      exact Fin.succAbove_ne m _ (hp this).symm

/-- **Glued tetrahedra among the five points have opposite orders up to the passage.** -/
theorem sign_of_glued (hT : T.IsOrientedIdeal) {L : G × T.Tet} {b : Fin 4} {O O' : Perm (Fin 4)}
    {m m' : Fin 5} (hO : ∀ a, D.liftVert L a = p (m.succAbove (O a)))
    (hO' : ∀ a, D.liftVert (D.liftNb (L, b)).1 a = p (m'.succAbove (O' a))) (hm : m ≠ m')
    (hb : m.succAbove (O b) = m') :
    Perm.sign O' = -(transitionSign m m' * Perm.sign O) := by
  obtain ⟨C, hC, hCx⟩ := exists_transition m m' hm
  have : T.gluingPerm L.2 b = O'⁻¹ * C * O := perm_eq_of_forall_ne fun a ha => by
    have h := D.liftVert_liftNb L ha
    rw [hO', hO, ← hCx _ fun e => ha (O.injective (m.succAbove_right_injective (e.trans hb.symm)))]
      at h
    simp [(m'.succAbove_right_injective (hp h)).symm]
  have h := congrArg Perm.sign this
  simp only [hT.sign_gluingPerm, Perm.sign_mul, Perm.sign_inv, hC] at h
  rcases Int.units_eq_one_or (Perm.sign O') with e | e <;> rw [e] at h ⊢
  · rw [one_mul] at h
    rw [← h, neg_neg]
  · rw [neg_one_mul, neg_mul, neg_inj] at h
    rw [← h]

end Development

end SpineCalculus

end
