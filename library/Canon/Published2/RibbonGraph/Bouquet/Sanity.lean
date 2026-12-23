import Canon.Published2.RibbonGraph.Bouquet
import Canon.Combinatorics.RibbonGraph.BollobasRiordan.Sanity
import Canon.Lemmas.CombinatorialMap.SmallMaps

/-!
# Tests for bouquets of loops on the sphere
-/

namespace Published2.RibbonGraph.BouquetSanity

open Combinatorics.RibbonGraph Combinatorics.RibbonGraph.BollobasRiordanSanity Equiv Equiv.Perm

/-- The bouquet lies on the sphere: its `n` loops cut it into `n + 1` faces, and its genus is
zero. -/
theorem genus_bouquet (n : ℕ) :
    Nat.card (bouquet n).Edge = n ∧ (bouquet n).numBoundary Set.univ = n + 1 ∧
      (bouquet n).genus = 0 := by
  have hE : Nat.card (bouquet n).Edge = n := by
    have h := two_mul_card_edge (bouquet n)
    rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
    omega
  have hg := two_mul_genus (bouquet n)
  rw [numComponentsOn_of_unit, hE, Nat.card_unique] at hg
  have hb : n + 1 ≤ (bouquet n).numBoundary Set.univ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hu : (Set.univ : Set (bouquet 0).Edge) = ∅ := by
        rw [Set.univ_eq_empty_iff]
        exact (Nat.card_eq_zero.1 hE).resolve_right fun h => h.not_finite inferInstance
      rw [hu, numBoundary_empty, Nat.card_unique]
    · set φ := (bouquet n).next * (bouquet n).flipOn Set.univ with hφ
      have fix : ∀ i, φ (i, true) = (i, true) := fun i => by
        rw [hφ, mul_apply, flipOn_univ]
        rfl
      have hinj : Function.Injective fun o : Option (Fin n) =>
          (Quotient.mk (SameCycle.setoid φ) (o.elim (⟨0, hn⟩, false) fun i => (i, true))) := by
        rintro (_ | i) (_ | j) e
        · rfl
        · exact absurd ((Quotient.exact e : φ.SameCycle _ _).symm.eq_of_left (fix j)) (by simp)
        · exact absurd ((Quotient.exact e : φ.SameCycle _ _).eq_of_left (fix i)) (by simp)
        · have h := (Quotient.exact e : φ.SameCycle _ _).eq_of_left (fix i)
          exact congrArg some (congrArg Prod.fst h)
      have h := Nat.card_le_card_of_injective _ hinj
      rw [Finite.card_option, Nat.card_fin] at h
      exact h.trans (Nat.le_add_right _ _)
  exact ⟨hE, by omega, by omega⟩

/-- Every loop bounds a face of its own: the half-edge after its beginning is its end. -/
theorem next_flip (n : ℕ) (i : Fin n) :
    (bouquet n).next ((bouquet n).flip (i, true)) = (i, true) := rfl

/-- The bouquet of two loops is the figure eight on the sphere. -/
theorem bouquet_two : ∃ e : Fin 2 × Bool ≃ Fin 4, ∀ p,
    e ((bouquet 2).next p) = CombinatorialMapB.figureEightSphere.rot (e p) ∧
      e ((bouquet 2).flip p) = CombinatorialMapB.figureEightSphere.flip (e p) := by
  refine ⟨⟨fun p => if p.1 = 0 then (if p.2 then 1 else 0) else if p.2 then 3 else 2,
    ![(0, false), (0, true), (1, false), (1, true)], by decide, by decide⟩, by decide⟩

/-- The bouquet of one loop is the loop on the sphere. -/
theorem bouquet_one : ∃ e : Fin 1 × Bool ≃ Fin 2, ∀ p,
    e ((bouquet 1).next p) = CombinatorialMapB.loopSphere.rot (e p) ∧
      e ((bouquet 1).flip p) = CombinatorialMapB.loopSphere.flip (e p) :=
  ⟨⟨fun p => if p.2 then 1 else 0, ![(0, false), (0, true)], by decide, by decide⟩, by decide⟩

/-- Non-example: the two loops of the torus, whose ends alternate, are no bouquet on the sphere. -/
theorem not_bouquet_torus : ¬ ∃ e : Fin 2 × Bool ≃ Fin 4, ∀ p,
    e ((bouquet 2).next p) = Combinatorics.RibbonGraph.Sanity.eightTorus.next (e p) ∧
      e ((bouquet 2).flip p) = Combinatorics.RibbonGraph.Sanity.eightTorus.flip (e p) := by
  rintro ⟨e, he⟩
  have h : ∀ i, Combinatorics.RibbonGraph.Sanity.eightTorus.next
      (Combinatorics.RibbonGraph.Sanity.eightTorus.flip i) ≠ i := by decide
  refine h (e (0, true)) ?_
  rw [← (he _).2, ← (he _).1]
  rfl

end Published2.RibbonGraph.BouquetSanity
