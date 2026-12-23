import Canon.TangleGeneral.Higher.Proofs.Birth.CovectorMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.DualEndBound
import Canon.TangleGeneral.Higher.Proofs.Birth.RaisedWeight

/-!
# The common weight of the moves to a framing

Raising the weight, moving the covectors, the restarted move and the move of framings each ask for
a weight above margins closed upwards, and the end of the last one for a weight above a bound.  One
weight serves all.  The margins of the move of framings forget its factors, so they are chosen
before the weight which becomes these factors.

## Main definitions

* `TangleGeneral.Higher.legWeightMargins`: the margins together.
* `TangleGeneral.Higher.legWeight`: **the weight.**

## Main results

* `TangleGeneral.Higher.legWeight_spec`: **what it gives.**
* `TangleGeneral.Higher.mem_boundSet_div_of_covectorMargins`: second derivatives over it.
* `TangleGeneral.Higher.allows_dualMargins_of_unitFactor_eq`,
  `TangleGeneral.Higher.allows_dualEndMargins_of_unitFactor_eq`: **the margins forget the factors.**
-/

open CategoryTheory Opposite Matrix Set HigherBord
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Weight

variable {X : SSet.{0}} (R₁ R₂ R₃ R₄ : SmoothMargins X ℝ)
  (h₁ : ∀ ⦃L⦄ (x : X.obj L) (s : ExtSimplex L.unop.len), IsUpperSet {Λ | R₁.Allows x s Λ})
  (h₂ : ∀ ⦃L⦄ (x : X.obj L) (s : ExtSimplex L.unop.len), IsUpperSet {Λ | R₂.Allows x s Λ})
  (h₃ : ∀ ⦃L⦄ (x : X.obj L) (s : ExtSimplex L.unop.len), IsUpperSet {Λ | R₃.Allows x s Λ})
  (h₄ : ∀ ⦃L⦄ (x : X.obj L) (s : ExtSimplex L.unop.len), IsUpperSet {Λ | R₄.Allows x s Λ})
  (ν f : NaturalFunction X)

/-- **The margins together**: the four margins and the values above a bound. -/
def legWeightMargins : SmoothMargins X ℝ :=
  (((R₁.andAbove R₂ h₁ h₂).andAbove R₃ (fun _ x s ↦ isUpperSet_andAbove _ _ _ _ x s) h₃).andAbove
      R₄ (fun _ x s ↦ isUpperSet_andAbove _ _ _ _ x s) h₄).andAbove (aboveMargins ν)
    (fun _ x s ↦ isUpperSet_andAbove _ _ _ _ x s) fun _ x s ↦ isUpperSet_aboveMargins ν x s

/-- **The common weight**, above the weight `f` at the start of the raise. -/
def legWeight {L : SimplexCategoryᵒᵖ} (x : X.obj L) : (Fin (L.unop.len + 1) → ℝ) → ℝ :=
  raisedWeight (legWeightMargins R₁ R₂ R₃ R₄ h₁ h₂ h₃ h₄ ν)
    (fun _ x s ↦ isUpperSet_andAbove _ _ _ _ x s) f x

/-- It is smooth and positive. -/
theorem contDiff_legWeight {L : SimplexCategoryᵒᵖ} (x : X.obj L) :
    ContDiff ℝ ∞ (legWeight R₁ R₂ R₃ R₄ h₁ h₂ h₃ h₄ ν f x) ∧
      ∀ u, 0 < legWeight R₁ R₂ R₃ R₄ h₁ h₂ h₃ h₄ ν f x u :=
  ⟨contDiff_raisedWeight _ _ _ x, raisedWeight_pos _ _ _ x⟩

/-- **It is natural.** -/
theorem legWeight_map {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (x : X.obj L)
    (s : ExtSimplex L'.unop.len) :
    legWeight R₁ R₂ R₃ R₄ h₁ h₂ h₃ h₄ ν f (X.map φ x) s.1 =
      legWeight R₁ R₂ R₃ R₄ h₁ h₂ h₃ h₄ ν f x (ExtSimplex.map φ.unop.toOrderHom s).1 :=
  raisedWeight_map _ _ _ φ x s

/-- **It is above the weight at the start and the bound, and one above values which all the margins
allow.** -/
theorem legWeight_spec {L : SimplexCategoryᵒᵖ} (x : X.obj L) (s : ExtSimplex L.unop.len) :
    let M := legWeight R₁ R₂ R₃ R₄ h₁ h₂ h₃ h₄ ν f x s.1
    f.value x s ≤ M ∧ ν.value x s ≤ M ∧ R₁.Allows x s (M - 1) ∧ R₂.Allows x s (M - 1) ∧
      R₃.Allows x s (M - 1) ∧ R₄.Allows x s (M - 1) := by
  intro M
  obtain ⟨hf, ⟨⟨⟨h, h'⟩, h''⟩, h'''⟩, hν⟩ := raisedWeight_spec
    (legWeightMargins R₁ R₂ R₃ R₄ h₁ h₂ h₃ h₄ ν) (fun _ x s ↦ isUpperSet_andAbove _ _ _ _ x s) f x s
  have hν' : ν.value x s < M - 1 := hν
  exact ⟨hf, by linarith, h, h', h'', h'''⟩

end Weight

section Margins

variable {k n i : ℕ} {ι : Type*} [Fintype ι] {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {ax : Fin (k + n)} {X : SSet.{0}}

/-- **Second derivatives up to the bound over a weight one above allowed values** are allowed on
the way of covectors. -/
theorem mem_boundSet_div_of_covectorMargins
    {R : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → (Fin (L.unop.len + 1) → ℝ) → ι →
      Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → StraightFrame k n i L.unop.len}
    {ℓ₀ ℓ₁ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L →
      ExtSimplex L.unop.len → Fin (n + 1) → Fin (k + n) → ℝ}
    {t : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ}
    {hF : ∀ ⦃L⦄ (x : X.obj L), IsStraightFrame (R x) (F x)} {hℓ₀ hℓ₁ ht hmap hzero}
    {b : NaturalFunction X} {L : SimplexCategoryᵒᵖ} {x : X.obj L} {s : ExtSimplex L.unop.len}
    {M : ℝ} (hM : (covectorMargins (g := g) (ax := ax) F ℓ₀ ℓ₁ t hF hℓ₀ hℓ₁ ht hmap hzero b).Allows
      x s (M - 1)) {c : ℝ} (hc : |c| ≤ b.value x s) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (s, c / M) ∈ (F x).boundSet ax g (covectorLine (ℓ₀ x) (ℓ₁ x) τ) (t x) := by
  simpa using mem_boundSet_of_covectorMargins F ℓ₀ ℓ₁ t hF hℓ₀ hℓ₁ ht hmap hzero b hM hc hτ

variable {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}
  {E E' : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → DualEnds k n i L.unop.len}

/-- The second derivatives allowed on the way of framings forget the factors. -/
theorem dualBoundSet_of_unitFactor_eq
    {ℓ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L →
      ExtSimplex L.unop.len → ℝ → Fin (n + 1) → Fin (k + n) → ℝ}
    {L : SimplexCategoryᵒᵖ} {x : X.obj L} (h : (E' x).unitFactor = (E x).unitFactor) :
    dualBoundSet R₀ a₀ ax g E' ℓ x = dualBoundSet R₀ a₀ ax g E ℓ x := by
  simp only [dualBoundSet, h]

/-- **The margins of a move of framings forget its factors.** -/
theorem allows_dualMargins_of_unitFactor_eq
    {ℓ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L →
      ExtSimplex L.unop.len → ℝ → Fin (n + 1) → Fin (k + n) → ℝ}
    {hE : ∀ ⦃L⦄ (x : X.obj L), IsDualEnds R₀ a₀ (E x)}
    {hE' : ∀ ⦃L⦄ (x : X.obj L), IsDualEnds R₀ a₀ (E' x)} {hℓ hℓ' hmap hmap' hzero hzero'}
    {b : NaturalFunction X} {L : SimplexCategoryᵒᵖ} {x : X.obj L} {s : ExtSimplex L.unop.len}
    {Λ : ℝ} (h : (E' x).unitFactor = (E x).unitFactor)
    (hΛ : (dualMargins (g := g) (ax := ax) E ℓ hE hℓ hmap hzero b).Allows x s Λ) :
    (dualMargins (g := g) (ax := ax) E' ℓ hE' hℓ' hmap' hzero' b).Allows x s Λ := by
  show IsFlatEnough (dualBoundSet R₀ a₀ ax g E' ℓ x) _ _ _ _ _
  rw [dualBoundSet_of_unitFactor_eq h]
  exact hΛ

/-- **So do the margins of its second clock.** -/
theorem allows_dualEndMargins_of_unitFactor_eq
    {hE : ∀ ⦃L⦄ (x : X.obj L), IsDualEnds R₀ a₀ (E x)}
    {hE' : ∀ ⦃L⦄ (x : X.obj L), IsDualEnds R₀ a₀ (E' x)} {hmap hmap'}
    {b : NaturalFunction X} {L : SimplexCategoryᵒᵖ} {x : X.obj L} {s : ExtSimplex L.unop.len}
    {Λ : ℝ} (h : (E' x).unitFactor = (E x).unitFactor)
    (hΛ : (dualEndMargins E hE hmap b).Allows x s Λ) :
    (dualEndMargins E' hE' hmap' b).Allows x s Λ := by
  have e : ∀ E : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → DualEnds k n i L.unop.len,
      dualEndSet R₀ a₀ E x = dualEndSet R₀ a₀ (fun _ y ↦ (E y).unitFactor) x := fun _ ↦ rfl
  have hset : dualEndSet R₀ a₀ E' x = dualEndSet R₀ a₀ E x := by
    rw [e E', e E]
    simp only [dualEndSet, h]
  show IsFlatEnough (dualEndSet R₀ a₀ E' x) _ _ _ _ _
  rw [hset]
  exact hΛ

end Margins

end TangleGeneral.Higher

end
