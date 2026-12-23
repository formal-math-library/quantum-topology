import Canon.Other.Proofs.Lemmas.TQFT.Extended.CurveShapeMatch
import Canon.Other.Proofs.Lemmas.TQFT.Extended.DiffeoIso

/-!
# The shape determines a bordism up to isomorphism

Two bordisms between the same objects which join the ends in the same pairs and whose circles
correspond with the same signs are isomorphic: the matched map of their curves is a diffeomorphism
keeping the positions far out.

## Main results

* `MooreBordism.exists_diffeo_of_shape`: bordisms of one shape are diffeomorphic.
* `MooreBordism.nonempty_iso_of_shape`: bordisms of one shape are isomorphic.
-/

open Set Filter Topology Function CategoryTheory

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε}

namespace MooreBordism

variable {M N : MooreBordism X Y}

/-- A map moves each line over an end by a constant far out. -/
def ShiftsLines (f : ℝ × BordismAmbient → ℝ × BordismAmbient) (X Y : BordismPoints ε) : Prop :=
  (∀ x ∈ X.toSubmanifold.carrier, ∃ k : ℝ, ∀ᶠ s in atBot, f (s, x) = (s + k, x)) ∧
    ∀ y ∈ Y.toSubmanifold.carrier, ∃ k : ℝ, ∀ᶠ s in atTop, f (s, y) = (s + k, y)

/-- A map which moves each line over an end by a constant shifts the ends. -/
theorem ShiftsLines.isShiftAtEnds {f : ℝ × BordismAmbient → ℝ × BordismAmbient}
    (h : ShiftsLines f X Y) (M : MooreBordism X Y) :
    IsShiftAtEnds Prod.fst (1, 0) f M.toSubmanifold.carrier ∧
      ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (f p).2 = p.2 := by
  have key : ∀ R' : ℝ, ∃ R, M.length ≤ R ∧
      (∀ y ∈ Y.toSubmanifold.carrier, ∃ k : ℝ, ∀ s, R ≤ s → f (s, y) = (s + k, y) ∧ R' < s + k) ∧
      ∀ x ∈ X.toSubmanifold.carrier, ∃ k : ℝ, ∀ s, s ≤ -R → f (s, x) = (s + k, x) ∧ s +
          k < -R' := by
    intro R'
    choose k hk using h.1
    choose l hl using h.2
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_all_finite Y.finite_carrier).2
      fun y hy ↦ (show ∀ᶠ s in atTop, ∀ hy : y ∈ Y.toSubmanifold.carrier,
        f (s, y) = (s + l y hy, y) ∧ R' < s + l y hy by
      filter_upwards [hl y hy, eventually_gt_atTop (R' - l y hy)] with s h₁ h₂ hy'
      exact ⟨h₁, by linarith⟩))
    obtain ⟨B, hB⟩ := eventually_atBot.1 ((eventually_all_finite X.finite_carrier).2
      fun x hx ↦ (show ∀ᶠ s in atBot, ∀ hx : x ∈ X.toSubmanifold.carrier,
        f (s, x) = (s + k x hx, x) ∧ s + k x hx < -R' by
      filter_upwards [hk x hx, eventually_lt_atBot (-R' - k x hx)] with s h₁ h₂ hx'
      exact ⟨h₁, by linarith⟩))
    refine ⟨max M.length (max T (-B)), le_max_left _ _, fun y hy ↦ ⟨l y hy, fun s hs ↦ ?_⟩,
      fun x hx ↦ ⟨k x hx, fun s hs ↦ ?_⟩⟩
    · exact hT s ((le_max_left _ _).trans ((le_max_right _ _).trans hs)) y hy hy
    · exact hB s (by linarith [le_max_right T (-B), le_max_right M.length (max T (-B))]) x hx hx
  have hmem : ∀ p ∈ M.toSubmanifold.carrier,
      (M.length ≤ p.1 → p.2 ∈ Y.toSubmanifold.carrier) ∧
        (p.1 ≤ 0 → p.2 ∈ X.toSubmanifold.carrier) := fun p hp ↦
    ⟨fun h' ↦ ((M.mem_iff_of_length_le h').1.1 hp).2, fun h' ↦ ((M.mem_iff_of_neg h').1.1 hp).2⟩
  refine ⟨fun R' ↦ ?_, ?_⟩
  · obtain ⟨R, hR, hY, hX⟩ := key R'
    refine ⟨R, fun p hp ↦ ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩⟩
    · obtain ⟨k, hk⟩ := hY p.2 ((hmem p hp).1 (hR.trans hlt.le))
      refine ⟨by rw [(hk p.1 hlt.le).1]; exact (hk p.1 hlt.le).2, fun a ha ↦ ?_⟩
      rw [show p + a • ((1, 0) : ℝ × BordismAmbient) = (p.1 + a, p.2) by simp [Prod.ext_iff],
        (hk (p.1 + a) (by linarith)).1, (hk p.1 hlt.le).1]
      simp [add_right_comm]
    · obtain ⟨k, hk⟩ := hX p.2 ((hmem p hp).2 (by linarith [M.length_nonneg]))
      refine ⟨by rw [(hk p.1 hlt.le).1]; exact (hk p.1 hlt.le).2, fun a ha ↦ ?_⟩
      rw [show p + a • ((1, 0) : ℝ × BordismAmbient) = (p.1 + a, p.2) by simp [Prod.ext_iff],
        (hk (p.1 + a) (by linarith)).1, (hk p.1 hlt.le).1]
      simp [add_right_comm]
  · obtain ⟨R, hR, hY, hX⟩ := key 0
    refine ⟨R, fun p hp hlt ↦ ?_⟩
    rcases lt_abs.1 hlt with hl | hl
    · obtain ⟨k, hk⟩ := hY p.2 ((hmem p hp).1 (hR.trans hl.le))
      rw [(hk p.1 hl.le).1]
    · obtain ⟨k, hk⟩ := hX p.2 ((hmem p hp).2 (by linarith [M.length_nonneg]))
      rw [(hk p.1 (by linarith)).1]

/-- A left inverse of a map which moves lines by constants moves them back. -/
theorem ShiftsLines.of_leftInvOn {f g : ℝ × BordismAmbient → ℝ × BordismAmbient}
    (h : ShiftsLines f X Y) (M : MooreBordism X Y) (hgf : LeftInvOn g f M.toSubmanifold.carrier) :
    ShiftsLines g X Y := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h.1 x hx
    obtain ⟨T, hT⟩ := eventually_atBot.1 hk
    refine ⟨-k, eventually_atBot.2 ⟨min (T + k) k, fun s hs ↦ ?_⟩⟩
    have hp : ((s - k, x) : ℝ × BordismAmbient) ∈ M.toSubmanifold.carrier :=
      (M.mem_iff_of_neg (by simp only; linarith [min_le_right (T + k) k])).1.2 ⟨trivial, hx⟩
    rw [← hgf hp |>.trans (by rw [sub_eq_add_neg] : ((s - k, x) : ℝ × BordismAmbient) =
        (s + -k, x)),
      hT (s - k) (by linarith [min_le_left (T + k) k]), sub_add_cancel]
  · obtain ⟨k, hk⟩ := h.2 y hy
    obtain ⟨T, hT⟩ := eventually_atTop.1 hk
    refine ⟨-k, eventually_atTop.2 ⟨max (T + k) (M.length + k), fun s hs ↦ ?_⟩⟩
    have hp : ((s - k, y) : ℝ × BordismAmbient) ∈ M.toSubmanifold.carrier :=
      (M.mem_iff_of_length_le (by simp only; linarith [le_max_right (T + k) (M.length + k)])).1.2
        ⟨trivial, hy⟩
    rw [← hgf hp |>.trans (by rw [sub_eq_add_neg] : ((s - k, y) : ℝ × BordismAmbient) =
        (s + -k, y)),
      hT (s - k) (by linarith [le_max_left (T + k) (M.length + k)]), sub_add_cancel]

/-- Bordisms which join the ends in the same pairs, with circles corresponding with their signs,
are diffeomorphic by a map keeping the positions far out. -/
theorem exists_diffeo_of_shape (h : ∀ z z', M.Linked z z' → N.Linked z z')
    (e : M.circles ≃ N.circles)
    (he : ∀ (C : M.circles) a, M.HasCircleSign C a → N.HasCircleSign (e C) a) :
    ∃ φ : M.Diffeo N, ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2 := by
  obtain ⟨m, hm⟩ := exists_curveMatch h e he
  have hs : ShiftsLines m.toFun X Y :=
    ⟨fun _ hx ↦ m.exists_shift_source hm hx, fun _ hy ↦ m.exists_shift_target hm hy⟩
  obtain ⟨hshift, hfix⟩ := hs.isShiftAtEnds M
  exact ⟨m.toDiffeo hshift ((hs.of_leftInvOn M m.toFun_symm_toFun).isShiftAtEnds N).1, hfix⟩

/-- Bordisms which join the ends in the same pairs, with circles corresponding with their signs,
are isomorphic. -/
theorem nonempty_iso_of_shape (h : ∀ z z', M.Linked z z' → N.Linked z z')
    (e : M.circles ≃ N.circles)
    (he : ∀ (C : M.circles) a, M.HasCircleSign C a → N.HasCircleSign (e C) a) :
    Nonempty (M ≅ N) :=
  let ⟨φ, hfix⟩ := exists_diffeo_of_shape h e he
  TwoCell.nonempty_iso_of_diffeo φ hfix

end MooreBordism

end Canon
