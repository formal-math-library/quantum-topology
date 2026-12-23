import Canon.PrTensor.Presentation.Proofs.GridPoints.GridWords

/-!
# Cells of grids at unit boxes are universal

In a grid of the Morita 4-category the products are Deligne–Kelly products and the points of the
planes without colours generate freely.  So the cell of a subset at a unit box is a universal
functor of the cells of the colours in the subset.

## Main result

* `BraidedDualizability.BrTensModel.isUniversalWord_cell`: the cells at unit boxes are universal.
-/

universe u

noncomputable section

open CategoryTheory PrTensor

namespace BraidedDualizability.BrTensModel

open TensModel
open ComparisonTheorems.TCPresentation.Points (colour_induction isColourSum_removeColour singleColour)

variable {k : Type u} [Field k] {n r s N : ℕ} {L : GridData k n (Fin (r + 1)) (Fin (s + 1))}
  {e : Fin N ≃ Fin n × Fin r × Fin s}

/-- **The cells at unit boxes are universal**: in a grid of the Morita 4-category, the cell of a
subset at a unit box is a Deligne–Kelly product of the cells of the colours in the subset. -/
theorem isUniversalWord_cell (hL : L.IsMorita) (S : Fin n → Bool) {i j : Fin (r + 1)} (h : i ≤ j)
    {p q : Fin (s + 1)} (g : p ≤ q) (hij : Fin.val j = i + 1) (hpq : Fin.val q = p + 1) :
    (gridChart L e).IsUniversalWord (D := (((L.plane S).row p q g).hom i j h).toPr)
      (fun c : Fin N => Uses e S i j p q c) (GridPoint.cellFunctor L S h g) := by
  obtain ⟨a, rfl, rfl⟩ : ∃ a : Fin r, i = a.castSucc ∧ j = a.succ :=
    ⟨⟨i, by omega⟩, rfl, Fin.ext hij⟩
  obtain ⟨b, rfl, rfl⟩ : ∃ b : Fin s, p = b.castSucc ∧ q = b.succ :=
    ⟨⟨p, by omega⟩, rfl, Fin.ext hpq⟩
  have single : ∀ c : Fin n × Fin r × Fin s, (gridChart L e).IsUniversalWord
      (D := (boxCode L c).toPr) (fun c' : Fin N => Uses e (singleColour c.1) c.2.1.castSucc
        c.2.1.succ c.2.2.castSucc c.2.2.succ c') (GridPoint.cellFunctor L (singleColour c.1)
          (Fin.castSucc_lt_succ (i := c.2.1)).le (Fin.castSucc_lt_succ (i := c.2.2)).le) :=
    e.surjective.forall.2 fun c => ⟨Pi.eval (fun c : Fin N => (boxCode L (e c)).Obj) c,
      (isUniversalOf_eval (C := (gridFamily L e).cat) c).congr
        fun c' => (usesBox_id_iff e c' c).symm, ⟨Iso.refl _⟩⟩
  induction S using colour_induction with
  | h₀ E hE =>
    exact PrOp2.Chart.isUniversalWord_const (fun (c : Fin N) hc => by simpa [hE (e c).1] using hc.1)
      (hL.isFreeOn hE _ _ _ _ _ _) (NatIso.ofComponents (fun x => x.oneIso hE _ _)
        fun f => (Category.id_comp _).trans (f.oneIso_comm hE _ _).symm)
  | h₁ t S ht ih =>
    have σ := isColourSum_removeColour ht
    exact (single (t, a, b)).prod (fun c : Fin N => by
        have := (σ (e c).1).2
        unfold Uses
        rw [this, Bool.or_eq_true]
        tauto)
      (fun (c : Fin N) hc hc' => by simpa [hc.1, hc'.1] using (σ (e c).1).1) ih
      (hL.isDeligneProduct σ _ _ _ _ _ _) (NatIso.ofComponents (fun x => x.mulIso σ _ _)
        fun f => (f.mulIso_comm σ _ _).symm)

end BraidedDualizability.BrTensModel
