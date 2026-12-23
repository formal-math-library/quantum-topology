import Canon.Published2.ChordDiagram.IntersectionGraph
import Canon.Published2.Matching.Crossings
import Canon.Skein.Spider.TemperleyLieb
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Tests for the number of crossings of a matching
-/

namespace Published2.Matching.CrossingsSanity

open CircularChordDiagram IntersectionGraph

/-- Of the three matchings of four points, the one that joins every second point has one
crossing. -/
theorem crossings_four :
    crossings ![(1 : Fin 4), 0, 3, 2] = 0 ∧ crossings ![(2 : Fin 4), 3, 0, 1] = 1 ∧
      crossings ![(3 : Fin 4), 2, 1, 0] = 0 := by
  decide

/-- The three long diagonals of a hexagon have three crossings. -/
theorem crossings_six : crossings ![(3 : Fin 6), 4, 5, 0, 1, 2] = 3 := by
  decide

/-- **Noncrossing matchings** are those without crossings. -/
theorem crossings_eq_zero_iff {n : ℕ} (f : Fin n → Fin n) (hf : Function.Involutive f)
    (hne : ∀ i, f i ≠ i) :
    crossings f = 0 ↔ ∃ m : Spider.CrossinglessMatching n, m.partner = f := by
  rw [crossings, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    exact ⟨⟨f, hf, hne, fun i j hij => h (Finset.mem_univ (i, j)) hij⟩, rfl⟩
  · rintro ⟨m, rfl⟩ p -
    exact m.noncrossing p.1 p.2

/-- **Chord diagrams.** The number of crossings is the number of edges of the intersection graph. -/
theorem crossings_eq_ncard_edgeSet {n : ℕ} (σ : Pairing n) :
    crossings σ.toPerm = (intersectionGraph σ).edgeSet.ncard := by
  have hσ : ∀ x, σ.toPerm (σ.toPerm x) = x := fun x => Equiv.Perm.ext_iff.1 σ.2.1 x
  let c : Fin (2 * n) → Chord σ := fun x => ⟨s(x, σ.toPerm x), x, rfl⟩
  have hc : ∀ x, c (σ.toPerm x) = c x := fun x =>
    Subtype.ext (by simp only [c, hσ, Sym2.eq_swap])
  have hcc : ∀ x y, c x = c y →
      x = y ∧ σ.toPerm x = σ.toPerm y ∨ x = σ.toPerm y ∧ σ.toPerm x = y := fun x y h =>
    Sym2.eq_iff.1 (congrArg Subtype.val h)
  have himg : (intersectionGraph σ).edgeSet = (fun p : Fin (2 * n) × Fin (2 * n) => s(c p.1, c p.2)) ''
      {p | p.1 < p.2 ∧ p.2 < σ.toPerm p.1 ∧ σ.toPerm p.1 < σ.toPerm p.2} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨a₁, a₂, b₁, b₂, ha, hb, h⟩
        have hend : ∀ (d : Chord σ) (x y : Fin (2 * n)), d.1 = s(x, y) →
            y = σ.toPerm x ∧ d = c x := by
          rintro ⟨_, z, rfl⟩ x y h
          rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨(hσ _).symm, (hc _).symm⟩
        obtain ⟨rfl, rfl⟩ := hend a a₁ a₂ ha
        obtain ⟨rfl, rfl⟩ := hend b b₁ b₂ hb
        rcases h with h | h
        · exact ⟨(a₁, b₁), h, rfl⟩
        · exact ⟨(b₁, a₁), h, Sym2.eq_swap⟩
      · rintro ⟨⟨x, y⟩, ⟨h1, h2, h3⟩, h⟩
        have hxy : (intersectionGraph σ).Adj (c x) (c y) :=
          ⟨x, σ.toPerm x, y, σ.toPerm y, rfl, rfl, Or.inl ⟨h1, h2, h3⟩⟩
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxy
        · exact hxy.symm
  rw [himg, Set.InjOn.ncard_image, crossings, ← Set.ncard_coe_finset]
  · congr 1
    ext p
    simp
  · rintro ⟨x, y⟩ ⟨h1, h2, h3⟩ ⟨x', y'⟩ ⟨h1', h2', h3'⟩ h
    dsimp only at h1 h2 h3 h1' h2' h3'
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
      rcases Sym2.eq_iff.1 h with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
      · have h4 := hcc _ _ h4
        have h5 := hcc _ _ h5
        simp only [Fin.lt_def, Fin.ext_iff] at h1 h2 h3 h1' h2' h3' h4 h5
        dsimp only
        omega

end Published2.Matching.CrossingsSanity
