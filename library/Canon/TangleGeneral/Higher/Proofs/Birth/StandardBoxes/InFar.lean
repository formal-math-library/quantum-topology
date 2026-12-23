import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InNumbers

/-!
# Walls at the corners of walls in to the targets

Over natural starts of straight moves the walls out have the numbers asked for by natural zooms
and intervals to move in to.  So where at a time a natural path is between walls over these
intervals within the width, and its profile has the condition of walls over the zoomed walls out,
it is between walls at the corners of walls in from these to the intervals.

## Main results

* `TangleGeneral.Higher.InTargets.isWalledIn`: **walls at the corners.**
-/

open CategoryTheory Opposite Matrix Set HigherBord
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.InTargets

variable {k n i : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}}
  {ι : Type} [Fintype ι] {S : SimplexData X} (G : InTargets S d) {a₀ : ι}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts S d a₀ R) (g : NaturalFunction X) (ax : Fin (k + n))
  {p : Fin (n + 1)} {sgn : ℝ} {T' : Type} [TopologicalSpace T'] [CompactSpace T']
  (Q : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) T')
  (hQ : ∀ {L} (D : S.Data L), (Q D).IsSaddle p sgn)
  (hQc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → Q D = Q D')
  (hQn : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    Q (S.comap f D) = (Q D).comap (simplexParameter f))
  (f : NaturalFunction X) (hn : 0 < n) (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n)

/-- The radius is nonnegative and smooth, and so is the number. -/
theorem numbers_nonneg {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    let M := (T.radius (G.radiusBound g)).value (S.toSimplex D)
    let N := (T.number (G.radiusBound g) hax hn hp (G.numberBound T g ax Q hQ hQc hQn f)).value
      (S.toSimplex D)
    ExtSimplex.IsSmooth M ∧ ExtSimplex.IsSmooth N ∧ (∀ s, 0 ≤ M s) ∧ ∀ s, 0 ≤ N s := by
  intro M N
  obtain ⟨hN, -, h⟩ := T.number_spec (G.radiusBound g) hax hn hp
    (G.numberBound T g ax Q hQ hQc hQn f) D
  exact ⟨(T.radius_spec _ D).1, hN, fun s ↦ (h s).2.2.1, fun s ↦ (h s).2.1⟩

/-- The zoomed walls out with the numbers. -/
def zoomedOut {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (c : Fin (k + (n + 1)) → ExtSimplex L.unop.len → ℝ) :
    ∀ r, IntSimplex (d.unop r).len L.unop.len :=
  have h := G.numbers_nonneg T g ax Q hQ hQc hQn f hn hp hax D
  zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D)
    (outIntervals p (outPlaces p c (T.intervals D) h.2.1 h.1 h.2.2.2 h.2.2.1) (T.intervals D)
      fun _ ↦ 1)

/-- **Walls at the corners of walls in** from the zoomed walls out to the targets. -/
theorem isWalledIn {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (c : Fin (k + (n + 1)) → ExtSimplex L.unop.len → ℝ) (τ : T')
    (hfold : ∀ t, IsWalledFold (fun r ↦ sideOf (c r) (T.intervals D r)) ((Q D).member (t, τ)
      (fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).a j t)
      fun r j ↦ (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c r).b j t))
    (hend : ∀ t, ∃ B₀ : WallBudget,
      let E := (Q D).member (t, τ) (fun r j ↦ (G.target D r).a j t) fun r j ↦ (G.target D r).b j t
      IsWalled p (fun r ↦ sideOf (c r) (T.intervals D r)) B₀ E ∧
        IsWalledFold (fun r ↦ sideOf (c r) (T.intervals D r)) E ∧
          -G.width.value (S.toSimplex D) t ≤ B₀.left ∧ B₀.right ≤ G.width.value (S.toSimplex D) t)
    (hends : ∀ r, sideOf (c r) (T.intervals D r) 0 = false ∧
      sideOf (c r) (T.intervals D r) (Fin.last _) = true) :
    IsWalledIn p (Q D) τ (fun r ↦ sideOf (c r) (T.intervals D r))
      (G.zoomedOut T g ax Q hQ hQc hQn f hn hp hax D c) (G.target D) := by
  obtain ⟨hM, hN, hM₀, hN₀⟩ := G.numbers_nonneg T g ax Q hQ hQc hQn f hn hp hax D
  choose N₁ hspec using fun t ↦ G.number_spec T g ax Q hQ hQc hQn f hn hp hax D t
  have hW := fun t ↦ G.window_holds T g ax hax D t
  exact isWalledIn_zoom_out (hQ D) τ hN hM hN₀ hM₀ (G.smooth_shift D) (G.smooth_size D) (G.pos D)
    (W := G.window T g ax D) (N₁ := N₁) (fun t ↦ (hspec t).1) (fun t ↦ (hspec t).2.1)
    (fun t ↦ (hW t).1) (fun t ↦ (hW t).2.1) (fun t ↦ (hW t).2.2.1)
    (fun t ↦ ⟨(hspec t).2.2.1, (hspec t).2.2.2.1⟩) hfold
    (fun t ↦
      let ⟨B₀, h₁, h₂, h₃, h₄⟩ := hend t
      ⟨B₀, h₁, h₂, (hW t).2.2.2.1.trans h₃, h₄.trans (hW t).2.2.2.2⟩)
    hends

end TangleGeneral.Higher.InTargets
