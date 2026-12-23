import Canon.TangleGeneral.Higher.Proofs.Birth.AxisSecondBound
import Canon.TangleGeneral.Higher.Proofs.Birth.LegWeight
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InNumbers
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetBound

/-!
# The numbers of the moves to the chosen maps of a meet

Over the window of walls out which serves all later moves the second derivatives of the profiles at
both ends of a move of framings have a natural bound.  One natural weight, above the weight at the
start, is enough for this bound for moving covectors, for the restarted move and for the move of
framings and its second clock, and at the end keeps it within the cone of the chosen maps.  The
margins read the ends with the factors one, so the weight is chosen before it becomes their factor.

## Main definitions

* `TangleGeneral.Higher.InTargets.endsBound`: **the bound over the window.**
* `TangleGeneral.Higher.meetLegWeight`: **the weight.**

## Main results

* `TangleGeneral.Higher.InTargets.abs_le_endsBound`: the bound along the axes of the moves.
* `TangleGeneral.Higher.meetLegWeight_spec`: **what the weight gives.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

namespace InTargets

variable {k n i : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}}
  {S : SimplexData X} (G : InTargets S d) {ι : Type} [Fintype ι] {a₀ : ι}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts S d a₀ R) (g : NaturalFunction X) (ax : Fin (k + n))
  {κ : Type} [Fintype κ] {R₀ : κ → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {b₀ : κ}
  (E : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → DualEnds k n i L.unop.len)
  (hE : ∀ ⦃L⦄ (x : X.obj L), IsDualEnds R₀ b₀ (E x))
  (hmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L) (s : ExtSimplex L'.unop.len),
    (E (X.map f x)).fixed s.1 = (E x).fixed (ExtSimplex.map f.unop.toOrderHom s).1)

/-- **The bound of the second derivatives at both ends over the window.** -/
def endsBound : NaturalFunction X :=
  windowSecondBound (S := S) (P₀ := fun D ↦ (E (S.toSimplex D)).startProfile)
    (P₁ := fun D ↦ (E (S.toSimplex D)).endProfile) (fun D ↦ G.window T g ax D)
    (fun h ↦ G.window_congr T g ax h) (fun f D ↦ G.window_natural T g ax f D)
    (fun _ ↦ (hE _).contDiff_startProfile) (fun _ ↦ (hE _).contDiff_endProfile)
    (fun h s Y ↦ by rw [h]; exact ⟨rfl, rfl⟩)
    fun f D s Y ↦ by
      have e := hmap f (S.toSimplex D) s
      rw [← S.toSimplex_comap] at e
      exact ⟨congrArg (fun E ↦ E.startProfile (Y, 0)) e, congrArg (fun E ↦ E.endProfile (Y, 0)) e⟩

/-- **It bounds the numbers between zero and the second derivatives** of all profiles between
those at the ends, at the points of the axis in a box over the window. -/
theorem abs_le_endsBound {L : SimplexCategoryᵒᵖ} {R' : (Fin (L.unop.len + 1) → ℝ) → κ →
      Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : StraightFrame k n i L.unop.len} (h : IsStraightFrame R' F) (hn : 0 < n)
    (hax : (ax : ℕ) + 1 = k + n) (c₀ : κ) (D : S.Data L) {s : ExtSimplex L.unop.len}
    (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ x, (R' s.1 c₀ *ᵥ x) a = F.lift s.1 x r)
    {J : ∀ a, IntSimplex (d.unop a).len L.unop.len} {τ Y : ℝ}
    (hY : (F.axisPoint ax τ Y s.1, s) ∈ boxFamily J)
    (hlo : (G.window T g ax D).left s ≤ (J ax.castSucc).a 0 s)
    (hhi : (J ax.castSucc).b (Fin.last _) s ≤ (G.window T g ax D).right s) {θ c : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ uIcc 0 (deriv (deriv fun Z ↦ (1 - θ) * (E (S.toSimplex D)).startProfile (Z, s.1) +
      θ * (E (S.toSimplex D)).endProfile (Z, s.1)) Y)) :
    |c| ≤ (G.endsBound T g ax E hE hmap).value (S.toSimplex D) s :=
  h.abs_le_windowSecondBound (P₀ := fun D ↦ (E (S.toSimplex D)).startProfile)
    (P₁ := fun D ↦ (E (S.toSimplex D)).endProfile) (fun D ↦ G.window T g ax D)
    (fun h ↦ G.window_congr T g ax h) (fun f D ↦ G.window_natural T g ax f D)
    (fun _ ↦ (hE _).contDiff_startProfile) (fun _ ↦ (hE _).contDiff_endProfile)
    (fun h s Y ↦ by rw [h]; exact ⟨rfl, rfl⟩)
    (fun f D s Y ↦ by
      have e := hmap f (S.toSimplex D) s
      rw [← S.toSimplex_comap] at e
      exact ⟨congrArg (fun E ↦ E.startProfile (Y, 0)) e, congrArg (fun E ↦ E.endProfile (Y, 0)) e⟩)
    D hn hax c₀ hR hY hlo hhi hθ hc

end InTargets

section Weight

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} (hone : ∃ a, g a = 1)
  {ax : Fin (k + (m + 1))} {X : SSet.{0}} {S : SimplexData X}
  (u : ∀ {L}, S.Data L → (meetFrameSet p g : SSet.{0}).obj L)
  (hu : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → u D = u D')
  (hun : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    u (S.comap f D) = (meetFrameSet p g : SSet.{0}).map f (u D))
  (bd f : NaturalFunction X)
  {R₁ R₂ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ}
  (F₁ F₂ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → StraightFrame k (m + 1) (p : ℕ) L.unop.len)
  (hF₁ : ∀ ⦃L⦄ (x : X.obj L), IsStraightFrame (R₁ x) (F₁ x))
  (hF₂ : ∀ ⦃L⦄ (x : X.obj L), IsStraightFrame (R₂ x) (F₂ x))
  (ℓ₀ ℓ₁ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L →
    ExtSimplex L.unop.len → Fin (m + 1 + 1) → Fin (k + (m + 1)) → ℝ)
  (t : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → ExtSimplex L.unop.len → Fin (k + (m + 2)) → ℝ)
  (hℓ₀ : ∀ ⦃L⦄ (x : X.obj L), Continuous (ℓ₀ x)) (hℓ₁ : ∀ ⦃L⦄ (x : X.obj L), Continuous (ℓ₁ x))
  (ht : ∀ ⦃L⦄ (x : X.obj L), Continuous (t x))
  (hmap₁ : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (φ : L ⟶ L') (x : X.obj L) (s : ExtSimplex L'.unop.len),
    (F₁ (X.map φ x)).fixed s.1 = (F₁ x).fixed (ExtSimplex.map φ.unop.toOrderHom s).1 ∧
      ℓ₀ (X.map φ x) s = ℓ₀ x (ExtSimplex.map φ.unop.toOrderHom s) ∧
      ℓ₁ (X.map φ x) s = ℓ₁ x (ExtSimplex.map φ.unop.toOrderHom s) ∧
      t (X.map φ x) s = t x (ExtSimplex.map φ.unop.toOrderHom s))
  (hmap₂ : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (φ : L ⟶ L') (x : X.obj L) (s : ExtSimplex L'.unop.len),
    (F₂ (X.map φ x)).fixed s.1 = (F₂ x).fixed (ExtSimplex.map φ.unop.toOrderHom s).1 ∧
      ℓ₁ (X.map φ x) s = ℓ₁ x (ExtSimplex.map φ.unop.toOrderHom s) ∧
      ℓ₁ (X.map φ x) s = ℓ₁ x (ExtSimplex.map φ.unop.toOrderHom s) ∧
      t (X.map φ x) s = t x (ExtSimplex.map φ.unop.toOrderHom s))
  (hzero₁ : ∀ ⦃L⦄ (x : X.obj L) s τ,
    ((s, τ), (0 : ℝ)) ∈ covectorBoundSet g ax F₁ ℓ₀ ℓ₁ t x)
  (hzero₂ : ∀ ⦃L⦄ (x : X.obj L) s τ,
    ((s, τ), (0 : ℝ)) ∈ covectorBoundSet g ax F₂ ℓ₁ ℓ₁ t x)
  {R₀ : ι → Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ} {a₀ : ι}
  (E : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → DualEnds k (m + 1) (p : ℕ) L.unop.len)
  (hE : ∀ ⦃L⦄ (x : X.obj L), IsDualEnds R₀ a₀ (E x))
  (ℓ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L →
    ExtSimplex L.unop.len → ℝ → Fin (m + 1 + 1) → Fin (k + (m + 1)) → ℝ)
  (hℓ : ∀ ⦃L⦄ (x : X.obj L), Continuous fun q : ExtSimplex L.unop.len × ℝ ↦ ℓ x q.1 q.2)
  (hmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (φ : L ⟶ L') (x : X.obj L) (s : ExtSimplex L'.unop.len),
    (E (X.map φ x)).fixed s.1 = (E x).fixed (ExtSimplex.map φ.unop.toOrderHom s).1 ∧
      ℓ (X.map φ x) s = ℓ x (ExtSimplex.map φ.unop.toOrderHom s))
  (hzero : ∀ ⦃L⦄ (x : X.obj L) s, ∀ τ ∈ Icc (0 : ℝ) 1,
    ((s, τ), (0 : ℝ)) ∈ dualBoundSet R₀ a₀ ax g E ℓ x)

/-- **The weight of the moves to the chosen maps**, above the weight at the start and the factor of
the flat weights: one above what moving covectors, the restarted move and the move of framings with
its second clock ask for the bound, and above the bound of the factor at the models of the maps. -/
def meetLegWeight {L : SimplexCategoryᵒᵖ} (x : X.obj L) : (Fin (L.unop.len + 1) → ℝ) → ℝ :=
  legWeight (covectorMargins F₁ ℓ₀ ℓ₁ t hF₁ hℓ₀ hℓ₁ ht hmap₁ hzero₁ bd)
    (covectorMargins F₂ ℓ₁ ℓ₁ t hF₂ hℓ₁ hℓ₁ ht hmap₂ hzero₂ bd)
    (dualMargins E ℓ hE hℓ hmap hzero bd)
    (dualEndMargins E hE (fun _ _ φ x s ↦ (hmap φ x s).1) bd)
    (fun _ x s ↦ isUpperSet_covectorMargins F₁ ℓ₀ ℓ₁ t hF₁ hℓ₀ hℓ₁ ht hmap₁ hzero₁ bd x s)
    (fun _ x s ↦ isUpperSet_covectorMargins F₂ ℓ₁ ℓ₁ t hF₂ hℓ₁ hℓ₁ ht hmap₂ hzero₂ bd x s)
    (fun _ x s ↦ isUpperSet_dualMargins E ℓ hE hℓ hmap hzero bd x s)
    (fun _ x s ↦ isUpperSet_dualEndMargins E hE (fun _ _ φ x s ↦ (hmap φ x s).1) bd x s)
    (meetFactorBound hone u hu hun bd)
    (NaturalFunction.map₂ (fun a _ ↦ max a (6 * ((m : ℝ) + 2))) (by fun_prop) f f) x

/-- It is smooth and positive. -/
theorem contDiff_meetLegWeight {L : SimplexCategoryᵒᵖ} (x : X.obj L) :
    ContDiff ℝ ∞ (meetLegWeight hone u hu hun bd f F₁ F₂ hF₁ hF₂ ℓ₀ ℓ₁ t hℓ₀ hℓ₁ ht hmap₁ hmap₂
        hzero₁ hzero₂ E hE ℓ hℓ hmap hzero x) ∧
      ∀ v, 0 < meetLegWeight hone u hu hun bd f F₁ F₂ hF₁ hF₂ ℓ₀ ℓ₁ t hℓ₀ hℓ₁ ht hmap₁ hmap₂
        hzero₁ hzero₂ E hE ℓ hℓ hmap hzero x v :=
  contDiff_legWeight _ _ _ _ _ _ _ _ _ _ x

/-- **It is natural.** -/
theorem meetLegWeight_map {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (x : X.obj L)
    (s : ExtSimplex L'.unop.len) :
    meetLegWeight hone u hu hun bd f F₁ F₂ hF₁ hF₂ ℓ₀ ℓ₁ t hℓ₀ hℓ₁ ht hmap₁ hmap₂
        hzero₁ hzero₂ E hE ℓ hℓ hmap hzero (X.map φ x) s.1 =
      meetLegWeight hone u hu hun bd f F₁ F₂ hF₁ hF₂ ℓ₀ ℓ₁ t hℓ₀ hℓ₁ ht hmap₁ hmap₂
        hzero₁ hzero₂ E hE ℓ hℓ hmap hzero x (ExtSimplex.map φ.unop.toOrderHom s).1 :=
  legWeight_map _ _ _ _ _ _ _ _ _ _ φ x s

/-- **What it gives**: it is above the weight at the start and the factor of the flat weights,
second derivatives within the bound
over it are allowed on the way of the covectors and at the restart, the margins of ends with the
same fields and any factors allow one less, and at the models the bound is within the cone. -/
theorem meetLegWeight_spec {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len) :
    let x := S.toSimplex D
    let M := meetLegWeight hone u hu hun bd f F₁ F₂ hF₁ hF₂ ℓ₀ ℓ₁ t hℓ₀ hℓ₁ ht hmap₁ hmap₂
      hzero₁ hzero₂ E hE ℓ hℓ hmap hzero x s.1
    (f.value x s ≤ M ∧ 6 * ((m : ℝ) + 2) ≤ M) ∧
      (∀ c, |c| ≤ bd.value x s →
        (∀ τ ∈ Icc (0 : ℝ) 1,
          (s, c / M) ∈ (F₁ x).boundSet ax g (covectorLine (ℓ₀ x) (ℓ₁ x) τ) (t x)) ∧
          (s, c / M) ∈ (F₂ x).boundSet ax g (ℓ₁ x) (t x)) ∧
      (∀ (E' : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → DualEnds k (m + 1) (p : ℕ) L.unop.len)
        (hE' : ∀ ⦃L⦄ (x : X.obj L), IsDualEnds R₀ a₀ (E' x)) (hmap' : _) (hzero' : _),
        (E' x).unitFactor = (E x).unitFactor →
          (dualMargins (g := g) (ax := ax) E' ℓ hE' hℓ hmap' hzero' bd).Allows x s (M - 1) ∧
            (dualEndMargins E' hE' (fun _ _ φ x s ↦ (hmap' φ x s).1) bd).Allows x s (M - 1)) ∧
      bd.value x s * axisEntry (meetMap p hone (startDir (smoothPoint (u D) s).1)) ^ 2 ≤
        meetConeBound * M := by
  intro x M
  obtain ⟨hf, hν, h₁, h₂, h₃, h₄⟩ := legWeight_spec
    (covectorMargins F₁ ℓ₀ ℓ₁ t hF₁ hℓ₀ hℓ₁ ht hmap₁ hzero₁ bd)
    (covectorMargins F₂ ℓ₁ ℓ₁ t hF₂ hℓ₁ hℓ₁ ht hmap₂ hzero₂ bd)
    (dualMargins E ℓ hE hℓ hmap hzero bd)
    (dualEndMargins E hE (fun _ _ φ x s ↦ (hmap φ x s).1) bd)
    (fun _ x s ↦ isUpperSet_covectorMargins F₁ ℓ₀ ℓ₁ t hF₁ hℓ₀ hℓ₁ ht hmap₁ hzero₁ bd x s)
    (fun _ x s ↦ isUpperSet_covectorMargins F₂ ℓ₁ ℓ₁ t hF₂ hℓ₁ hℓ₁ ht hmap₂ hzero₂ bd x s)
    (fun _ x s ↦ isUpperSet_dualMargins E ℓ hE hℓ hmap hzero bd x s)
    (fun _ x s ↦ isUpperSet_dualEndMargins E hE (fun _ _ φ x s ↦ (hmap φ x s).1) bd x s)
    (meetFactorBound hone u hu hun bd)
    (NaturalFunction.map₂ (fun a _ ↦ max a (6 * ((m : ℝ) + 2))) (by fun_prop) f f) x s
  have hf' : max (f.value x s) (6 * ((m : ℝ) + 2)) ≤ M := hf
  refine ⟨⟨(le_max_left _ _).trans hf', (le_max_right _ _).trans hf'⟩, fun c hc ↦ ⟨fun τ hτ ↦ mem_boundSet_div_of_covectorMargins h₁ hc hτ, ?_⟩,
    fun E' hE' hmap' hzero' e ↦ ⟨allows_dualMargins_of_unitFactor_eq e h₃,
      allows_dualEndMargins_of_unitFactor_eq e h₄⟩, mul_axisEntry_sq_le hone u hu hun bd D s hν⟩
  have e : covectorLine (ℓ₁ x) (ℓ₁ x) 0 = ℓ₁ x := funext fun v ↦ by simp [covectorLine]
  exact e ▸ mem_boundSet_div_of_covectorMargins h₂ hc (τ := 0) (left_mem_Icc.2 zero_le_one)

end Weight

end TangleGeneral.Higher
