import Canon.Published2.SideLabelling.Flip
import Canon.Published2.SideLabelling.Flippable
import Canon.Published2.SideLabelling.Isomorphism.Sanity
import Canon.Lemmas.Surface.SignedAdjacency.Flip
import Canon.Surface.IdealTriangulation.Moves
import Canon.Topology.Surface.MarkedSurface.Triangulation

/-!
# Tests of flips

* An edge can be flipped exactly when it is flippable, and the flip can be undone by a flip.
* If no edge is a side of three triangles, the result of a flip is unique up to an isomorphism.
* The diagonal exchanges of ideal triangulations of a surface, and those of the library's
  combinatorial triangulations, are flips.
* Values: the flip of a quadrilateral, which is not the quadrilateral that one started with; a
  folded edge has no flip.
-/

namespace Published2.SideLabelling.FlipSanity

open Surface

variable {F E F' E' F'' E'' : Type*}

/-- The labelling after the exchange of the diagonal is a flip. -/
theorem isFlip_flipSide [DecidableEq F] (side : F → Fin 3 → E) {f g : F} {i j : Fin 3} (hf : f ≠ g)
    (h : side f i = side g j) :
    IsFlip side (flipSide side f i g j) (Equiv.refl E) (side f i) := by
  refine ⟨f, i, g, j, hf, rfl, h.symm, Equiv.refl F, fun h => ⟨0, fun k => ?_⟩⟩
  rw [add_zero]
  unfold flipSide
  congr

/-- An edge can be flipped exactly when it is flippable. -/
theorem exists_isFlip_iff (side : F → Fin 3 → E) (e : E) :
    (∃ side' : F → Fin 3 → E, IsFlip side side' (Equiv.refl E) e) ↔ IsFlippable side e := by
  classical
  constructor
  · rintro ⟨_, f, i, g, j, hf, hi, hj, _⟩
    exact ⟨f, g, hf, ⟨i, hi⟩, j, hj⟩
  · rintro ⟨f, g, hf, ⟨i, hi⟩, j, hj⟩
    exact ⟨_, hi ▸ isFlip_flipSide side hf (hi.trans hj.symm)⟩

/-- A diagonal exchange of ideal triangulations of a surface in a quadrilateral is a flip. -/
theorem isFlip_of_isDiagonalExchange {S : Type*} [TopologicalSpace S] [DecidableEq F]
    {T T' : IdealTriangulation S F E} {f g : F} {i j : Fin 3} (hf : f ≠ g)
    (h : T.IsDiagonalExchange T' f i g j) :
    IsFlip T.side T'.side (Equiv.refl E) (T.side f i) := by
  rw [h.2.2.1]
  exact isFlip_flipSide T.side hf h.2.1

/-- The flip of a combinatorial triangulation is a flip. -/
theorem isFlip_flip (Δ : CombinatorialTriangulation) [DecidableEq Δ.Face] {f g : Δ.Face}
    {i j : Fin 3} (hf : f ≠ g) (h : Δ.side f i = Δ.side g j) :
    IsFlip Δ.side (Δ.flip f g i j).side (Equiv.refl Δ.Edge) (Δ.side f i) := by
  have key (a : Δ.Face) (k : Fin 3) : Δ.side (Δ.flipSides f g i j (a, k)).1
      (Δ.flipSides f g i j (a, k)).2 = flipSide Δ.side f i g j a k := by
    have h1 := fin_three_add_one_ne i
    have h2 := fin_three_add_two_ne_add_one i
    have h3 := fin_three_add_two_ne_add_one j
    unfold flipSide CombinatorialTriangulation.flipSides
    simp only [Equiv.trans_apply, Equiv.swap_apply_def, Prod.mk.injEq, if_neg hf]
    split_ifs <;> simp_all
  rw [show (Δ.flip f g i j).side = _ from funext fun a => funext (key a)]
  exact isFlip_flipSide Δ.side hf h

/-- A flip can be undone by a flip. -/
theorem symm {side : F → Fin 3 → E} {side' : F' → Fin 3 → E'} {σ : E ≃ E'} {e : E}
    (h : IsFlip side side' σ e) : IsFlip side' side σ.symm (σ e) := by
  classical
  obtain ⟨f, i, g, j, hf, hi, hj, φ, h⟩ := h
  choose r hr using h
  have hne : φ f ≠ φ g := φ.injective.ne hf
  have e0 (k l : Fin 3) : k + (l - k) = l := by abel
  have e1 (k l : Fin 3) : k + 1 + (l - k) = l + 1 := by abel
  have e2 (k l : Fin 3) : k + 2 + (l - k) = l + 2 := by abel
  have c1 (k l : Fin 3) : k + l + 1 = k + 1 + l := by abel
  have c2 (k l : Fin 3) : k + l + 2 = k + 2 + l := by abel
  refine ⟨φ f, i + r f, φ g, j + r g, hne, ?_, ?_, (φ.symm.trans (Equiv.swap f g)), fun a => ?_⟩
  · rw [hr, flipSide_fst _ _ _ _ _ hf, hi]
  · rw [hr, flipSide_snd _ _ _ _ _ hf, hj]
  obtain ⟨a, rfl⟩ := φ.surjective a
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  by_cases haf : a = f
  · subst haf
    refine ⟨j - (i + r a), fun k => ?_⟩
    rw [Equiv.swap_apply_left, Equiv.eq_symm_apply]
    rcases fin_three_cases (i + r a) k with rfl | rfl | rfl
    · rw [e0, flipSide_fst _ _ _ _ _ hne, hr, flipSide_fst _ _ _ _ _ hf, hi, hj]
    · rw [e1, flipSide_fst_add_one _ _ _ _ _ hne, c2, hr, flipSide_fst_add_two _ _ _ _ _ hf]
    · rw [e2, flipSide_fst_add_two _ _ _ _ _ hne, c1, hr, flipSide_snd_add_one _ _ _ _ _ hf]
  by_cases hag : a = g
  · subst hag
    refine ⟨i - (j + r a), fun k => ?_⟩
    rw [Equiv.swap_apply_right, Equiv.eq_symm_apply]
    rcases fin_three_cases (j + r a) k with rfl | rfl | rfl
    · rw [e0, flipSide_snd _ _ _ _ _ hne, hr, flipSide_snd _ _ _ _ _ hf, hi, hj]
    · rw [e1, flipSide_snd_add_one _ _ _ _ _ hne, c2, hr, flipSide_snd_add_two _ _ _ _ _ hf]
    · rw [e2, flipSide_snd_add_two _ _ _ _ _ hne, c1, hr, flipSide_fst_add_one _ _ _ _ _ hf]
  refine ⟨-r a, fun k => ?_⟩
  rw [Equiv.swap_apply_of_ne_of_ne haf hag, Equiv.eq_symm_apply,
    flipSide_of_ne _ _ _ _ _ (φ.injective.ne haf) (φ.injective.ne hag),
    ← flipSide_of_ne side f i g j haf hag, ← hr, neg_add_cancel_right]

/-- If no edge is a side of three triangles, a flip has only one result. -/
theorem unique {side : F → Fin 3 → E} {side' : F' → Fin 3 → E'} {side'' : F'' → Fin 3 → E''}
    {σ : E ≃ E'} {τ : E ≃ E''} {e : E}
    (hs : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r)
    (h : IsFlip side side' σ e) (h' : IsFlip side side'' τ e) :
    IsIsomorphism side' side'' (σ.symm.trans τ) := by
  classical
  obtain ⟨f, i, g, j, hf, hi, hj, h⟩ := h
  obtain ⟨f', i', g', j', hf', hi', hj', h'⟩ := h'
  refine IsomorphismSanity.IsIsomorphism.trans (IsomorphismSanity.IsIsomorphism.symm h) ?_
  have h1 := hs (f, i) (g, j) (f', i') (hi.trans hj.symm) (hj.trans hi'.symm)
  have h2 := hs (f, i) (g, j) (g', j') (hi.trans hj.symm) (hj.trans hj'.symm)
  have key : flipSide side f i g j = flipSide side f' i' g' j' := by
    simp only [Prod.mk.injEq] at h1 h2
    rcases h1 with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd h1.1 hf
    · rcases h2 with h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd h2.1 hf
      · exact absurd rfl hf'
      · exact flipSide_comm
    · rcases h2 with h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd h2.1 hf
      · rfl
      · exact absurd rfl hf'
  rwa [key]

/-- **Example.** The quadrilateral with the sides `1, 2, 3, 4`, whose diagonal `0` cuts off `1, 2`
and `3, 4`, is flipped to the one whose diagonal cuts off `2, 3` and `4, 1`. -/
theorem isFlip_quadrilateral :
    IsFlip ![![0, 1, 2], ![0, 3, 4]] ![![0, 2, 3], ![0, 4, 1]] (Equiv.refl (Fin 5)) 0 := by
  have h := isFlip_flipSide (![![0, 1, 2], ![0, 3, 4]] : Fin 2 → Fin 3 → Fin 5) (f := 0) (g := 1)
    (i := 0) (j := 0) (by decide) rfl
  rwa [show flipSide ![![0, 1, 2], ![0, 3, 4]] 0 0 1 0 = ![![0, 2, 3], ![0, 4, (1 : Fin 5)]] by
    decide] at h

/-- **Non-example.** The quadrilateral is not the flip of itself. -/
theorem not_isFlip_quadrilateral :
    ¬ IsFlip ![![0, 1, 2], ![0, 3, 4]] ![![0, 1, 2], ![0, 3, 4]] (Equiv.refl (Fin 5)) 0 := by
  intro h
  have h' := unique (by decide) h isFlip_quadrilateral
  revert h'
  unfold IsIsomorphism
  decide

/-- **Non-example.** The folded edge of a triangle has no flip. -/
theorem not_isFlip_folded (side' : F' → Fin 3 → E') (σ : Fin 2 ≃ E') :
    ¬ IsFlip (fun _ : Unit => ![0, 0, 1]) side' σ 0 := by
  rintro ⟨f, i, g, j, hf, _⟩
  exact hf rfl

end Published2.SideLabelling.FlipSanity
