import Canon.Lemmas.BorderedKnot.OppositeCrossing
import Canon.Lemmas.Links2.BorderedKnot.BoxEntries
import Canon.Published2.BorderedKnot.BoxDD
import Canon.Published2.DDBimodule.Sanity

/-!
# Tests of box tensor products with type `DD` bimodules

* The identity bimodule is neutral.
* With the canonical type `DD` bimodule, a crossing has its partial Kauffman states as generators.
* Arrows of a positive and of a negative crossing, as in the figures of the source.
-/

namespace Published2.BorderedKnot.BoxDDSanity

open _root_.BorderedKnot SliceAlgebra Terms
open scoped TensorProduct

variable {m k m₂ k₂ m₁ k₁ i : ℕ} {S S₂ S₁ : Finset ℕ}

/-- The identity bimodule is neutral. -/
theorem boxDD_identityBimodule (Y : DDOperations m₂ k₂ S₂ m₁ k₁ S₁) (hY : Y.IsDDBimodule) :
    ∃ e : (boxDD (DABimodule.identityBimodule m₂ k₂ S₂) Y).Gen ≃ Y.Gen, ∀ x,
      (boxDD (DABimodule.identityBimodule m₂ k₂ S₂) Y).left x = Y.left (e x) ∧
      (boxDD (DABimodule.identityBimodule m₂ k₂ S₂) Y).right x = Y.right (e x) ∧
      ∀ y, (boxDD (DABimodule.identityBimodule m₂ k₂ S₂) Y).coefficient x y =
        Y.coefficient (e x) (e y) := by
  classical
  refine ⟨⟨fun x => x.1.2, fun y => ⟨(Y.left y, y), rfl⟩,
    fun x => Subtype.ext (Prod.ext x.2.symm rfl), fun _ => rfl⟩, fun x => ⟨x.2, rfl, fun y => ?_⟩⟩
  exact DDBimodule.Sanity.boxMatrix_identityBimodule _ _ _ hY.1 x y

/-- The generators for a crossing are its partial Kauffman states. -/
theorem exists_equiv : ∃ e : (boxDD (positiveCrossing m k S i) (canonicalDD m k S)).Gen ≃
    CrossingState m k i, ∀ x,
      (boxDD (positiveCrossing m k S i) (canonicalDD m k S)).left x = (e x).lower ∧
      (boxDD (positiveCrossing m k S i) (canonicalDD m k S)).right x = complement (e x).upper :=
  ⟨⟨fun x => x.1.1, fun g => ⟨(g, g.upper), rfl⟩, fun x => Subtype.ext (Prod.ext rfl x.2),
    fun _ => rfl⟩, fun x => ⟨rfl, congrArg complement x.2.symm⟩⟩

/-- At a positive crossing of two strands the north corner is joined to the west corner by
`U₂ ⊗ R₁`. -/
theorem positive_north_west (x y : (boxDD (positiveCrossing 2 1 S 1) (canonicalDD 2 1 S)).Gen)
    (hx : x.1.1.corner = .north) (hy : y.1.1.corner = .west) :
    (boxDD (positiveCrossing 2 1 S 1) (canonicalDD 2 1 S)).coefficient x y =
      (idempotent x.1.1.lower * varU 2 * idempotent y.1.1.lower) ⊗ₜ
        (idempotent (complement x.1.1.upper) * rightShift 1 *
          idempotent (complement y.1.1.upper)) := by
  classical
  obtain ⟨hb, hb'⟩ := (states_of_corner x.1.1).1 hx
  obtain ⟨ha, ha'⟩ := (states_of_corner y.1.1).2 hy
  have hl' : x.1.1.lower = y.1.1.lower := Subtype.ext (hb'.trans ha'.symm)
  obtain ⟨p, hδ, hl, hr, hw, hg⟩ := exists_arrow (S := S) _ _ ha hb
  have hδ' : (canonicalDD 2 1 S).coefficient x.1.2 y.1.2 = _ :=
    (congrArg₂ (canonicalDD 2 1 S).coefficient x.2.symm y.2.symm).trans hδ
  refine (boxMatrix_of_single (positiveCrossing 2 1 S 1) _ _ _ x y hδ' fun bs hbs => ?_).trans
    (congrArg₂ _ ?_ ?_)
  · rcases bs with _ | ⟨c, _ | ⟨d, _ | ⟨c', r⟩⟩⟩
    · simp [positiveCrossing, hy]
    · exact absurd rfl hbs
    · simp [positiveCrossing, crossingTwo, hx]
    · exact CrossingLocal.op_long _ _ _ (by simp)
  · have h : (positiveCrossing 2 1 S 1).op x.1.1 [p] y.1.1 =
        crossingOutput 1 x.1.1 y.1.1 p.totalWeight p.gens ∅ := by
      simp [positiveCrossing, crossingOne, crossingMoves, hx, hy, DAOperations.Composable, hl, hr]
    rw [h, sandwich_varU, if_pos hl', ← pureOf_eq_mono]
    change pureOf x.1.1.lower y.1.1.lower _ ((p.gens \ ∅).image _) = _
    rw [← hl', hg, Finset.sdiff_self, Finset.image_empty]
    congr 1
    funext t
    by_cases h1 : t = 1
    · simp [h1, hx, hy, Corner.grading, PureElement.totalWeight, hw, hg]
    · by_cases h2 : t = 2
      · simp [h2, hx, hy, Corner.grading, PureElement.totalWeight, hw, hg]
      · simp [h1, h2, PureElement.totalWeight, hw, hg, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [show (canonicalDD 2 1 S).right x.1.2 = complement x.1.1.upper from congrArg _ x.2.symm,
      ← mul_assoc, ← mul_assoc, idempotent_mul_idempotent, if_pos rfl]

/-- At a negative crossing the south corner is joined to the west corner by `R_i ⊗ 1`. -/
theorem negative_south_west (x y : (boxDD (negativeCrossing m k S i) (canonicalDD m k S)).Gen)
    (hx : x.1.1.corner = .south) (hy : y.1.1.corner = .west) (h : x.1.1.upper = y.1.1.upper) :
    (boxDD (negativeCrossing m k S i) (canonicalDD m k S)).coefficient x y =
      (idempotent x.1.1.lower * rightShift i * idempotent y.1.1.lower) ⊗ₜ
        idempotent (complement x.1.1.upper) := by
  classical
  refine (boxMatrix_of_nil (negativeCrossing m k S i) _ _ _ x y (x.2.symm.trans (h.trans y.2))
    fun bs hbs => ?_).trans (congrArg₂ _ (negativeCrossing_south_west hx hy h.symm)
      (congrArg (fun z => idempotent (complement z)) x.2.symm))
  refine (congrArg opposite ?_).trans (map_zero _)
  rcases e : bs.reverse.map PureElement.opposite with _ | ⟨c, _ | ⟨d, _ | ⟨c', r⟩⟩⟩
  · exact absurd e (by simpa using hbs)
  · simp [positiveCrossing, crossingOne, crossingMoves, hx, hy]
  · simp [positiveCrossing, crossingTwo, hy]
  · exact CrossingLocal.op_long _ _ _ (by simp)

end Published2.BorderedKnot.BoxDDSanity
