import Canon.TangleGeneral.Higher.Proofs.Birth.LegWidth
import Canon.TangleGeneral.Higher.Proofs.Birth.ScaleMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightAxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightChoices

/-!
# The magnification of a straight move of births

Over the times at which a straight line from an inflected profile to the cubic at the end of a move
takes values within a reach of that at the inflection, the second derivatives along the line are
bounded by formulas in the reach and the width outside which the given profile has left it: the
cubic at the end has a slope of at most a half, so it leaves the reach beyond two more than it.
For natural frames of straight moves the magnifications with which second derivatives up to a
bound are allowed are margins closed upwards, as asked of the flattening.

## Main definitions

* `TangleGeneral.Higher.straightBound D W`: the bound.
* `TangleGeneral.Higher.legStraightBound`: that of a new leg.
* `TangleGeneral.Higher.straightMargins`: **the magnifications.**

## Main results

* `TangleGeneral.Higher.abs_le_straightBound`: the second derivatives are within the bound.
* `TangleGeneral.Higher.mem_boundSet_of_straightMargins`: **they are allowed.**
* `TangleGeneral.Higher.isUpperSet_straightMargins`: the margins are closed upwards.
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Bound

variable {μ : ℝ → ℝ} {x₀ C X : ℝ}

/-- With a third derivative up to a constant the second derivative grows at most at that rate from
the inflection. -/
theorem IsInflectedProfile.abs_deriv_deriv_le (h : IsInflectedProfile μ x₀)
    (hC : ∀ Y, iteratedDeriv 3 μ Y ≤ C) : |deriv (deriv μ) X| ≤ C * |X - x₀| := by
  have e : iteratedDeriv 2 μ = deriv (deriv μ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd : Differentiable ℝ (iteratedDeriv 2 μ) :=
    h.contDiff.differentiable_iteratedDeriv 2 (by norm_num)
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun Y _ ↦ hd Y)
    (fun Y _ ↦ by
      rw [← iteratedDeriv_succ, Real.norm_eq_abs, abs_of_pos (h.third Y)]
      exact hC Y)
    (mem_univ x₀) (mem_univ X)
  simpa [e, h.inflection, Real.norm_eq_abs] using this

/-- The slope at the end is at most a half in size. -/
theorem abs_modelSlope_le (c A B : ℝ) : |modelSlope c A B| ≤ 1 / 2 := by
  have hS : 0 < 2 * (1 + A ^ 2 + B ^ 2 + c ^ 2) ^ 2 := by positivity
  rw [modelSlope, abs_div, abs_of_pos hS, div_le_iff₀ hS, abs_pow]
  have hc : |c| ≤ 1 + c ^ 2 := by nlinarith [sq_abs c, sq_nonneg (|c| - 1)]
  have h₁ : |c| ^ 3 ≤ (1 + c ^ 2) ^ 2 := by
    calc |c| ^ 3 = |c| * c ^ 2 := by rw [← sq_abs]; ring
      _ ≤ (1 + c ^ 2) * (1 + c ^ 2) := mul_le_mul hc (by linarith) (sq_nonneg c) (by positivity)
      _ = _ := (sq _).symm
  have h₂ : (1 + c ^ 2) ^ 2 ≤ (1 + A ^ 2 + B ^ 2 + c ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg A, sq_nonneg B]) 2
  linarith

/-- A cubic with a slope of at most a half leaves a reach beyond two more than it. -/
theorem inflectionCubic_outside {e c D : ℝ} (hc : |c| ≤ 1 / 2) (hD : 0 ≤ D)
    (hX : 2 + D ≤ |X - x₀|) :
    (X < x₀ ∧ inflectionCubic x₀ e c X ≤ e - D) ∨ (x₀ < X ∧ e + D ≤ inflectionCubic x₀ e c X) := by
  obtain ⟨hc₀, hc₁⟩ := abs_le.1 hc
  set y := |X - x₀| with hy
  have key : D ≤ y * (c + y ^ 2 / 2) :=
    le_trans (by linarith) (le_mul_of_one_le_right (abs_nonneg _) (by nlinarith))
  rcases abs_choice (X - x₀) with e' | e' <;> rw [hy, e'] at key <;> rw [hy, e'] at hX
  · exact Or.inr ⟨by linarith, by simp only [inflectionCubic]; linarith⟩
  · exact Or.inl ⟨by linarith, by simp only [inflectionCubic]; linarith⟩

/-- **The bound** of the second derivatives of a straight move with reach `D` from a profile which
has left it outside the width `W`. -/
def straightBound (D W : ℝ) : ℝ :=
  (24 * D / W ^ 3 + 3) * (W + 2 + D)

variable {P : Type*} {g : ℝ × P → ℝ} {s : P} {D W t c : ℝ}

/-- **The second derivatives on the line are within the bound** where its values are in the
reach. -/
theorem abs_le_straightBound (h : IsInflectedProfile (fun Y ↦ g (Y, s)) x₀) (hD : 0 ≤ D)
    (hW : 0 ≤ W) (hthird : ∀ Y, iteratedDeriv 3 (fun Y ↦ g (Y, s)) Y ≤ 24 * D / W ^ 3 + 3)
    (hout : ∀ Y, W ≤ |Y - x₀| → (Y ≤ x₀ ∧ g (Y, s) ≤ g (x₀, s) - D) ∨
      (x₀ ≤ Y ∧ g (x₀, s) + D ≤ g (Y, s)))
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hX : (1 - t) * g (X, s) + t * modelProfile g (X, s) ∈ Ioo (g (x₀, s) - D) (g (x₀, s) + D))
    (hc : c ∈ uIcc 0 (deriv (deriv fun Y ↦ (1 - t) * g (Y, s) + t * modelProfile g (Y, s)) X)) :
    |c| ≤ straightBound D W := by
  have hν : IsInflectedProfile (fun Y ↦ modelProfile g (Y, s)) x₀ :=
    (isInflectedProfile_modelProfile h).1
  have e := modelProfile_eq h
  obtain ⟨ht₀, ht₁⟩ := ht
  have hr : |X - x₀| < W + 2 + D := by
    by_contra! hle
    have h₁ := hout X (by linarith)
    have h₂ := inflectionCubic_outside (e := g (x₀, s))
      (abs_modelSlope_le (deriv (fun Y ↦ g (Y, s)) x₀)
        (deriv (deriv fun Y ↦ g (Y, s)) (x₀ + 1)) (deriv (deriv fun Y ↦ g (Y, s)) (x₀ - 1)))
      hD (x₀ := x₀) (X := X) (by linarith)
    rw [← congrFun e X] at h₂
    rcases h₂ with ⟨hl, h₂⟩ | ⟨hl, h₂⟩
    · have := (h₁.resolve_right fun h ↦ absurd h.1 hl.not_ge).2
      nlinarith [hX.1]
    · have := (h₁.resolve_left fun h ↦ absurd h.1 hl.not_ge).2
      nlinarith [hX.2]
  have hsum : (fun Y ↦ (1 - t) * g (Y, s) + t * modelProfile g (Y, s)) =
      (fun Y ↦ (1 - t) * g (Y, s)) + fun Y ↦ t * modelProfile g (Y, s) := rfl
  have h₃ : ∀ Y, iteratedDeriv 3 (fun Y ↦ modelProfile g (Y, s)) Y = 3 := fun Y ↦ by
    have hd : ∀ (a Y : ℝ), HasDerivAt (fun Y ↦ a + 3 * (Y - x₀) ^ 2 / 2) (3 * (Y - x₀)) Y :=
      fun a Y ↦ ((((((hasDerivAt_id Y).sub_const x₀).pow 2).const_mul 3).div_const 2).const_add
        a).congr_deriv (by simp; ring)
    rw [e, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      funext (deriv_inflectionCubic _ _ _), deriv_eq (hd _)]
    simp
  have key := (h.blend hν ⟨ht₀, ht₁⟩).abs_deriv_deriv_le (X := X)
    (C := 24 * D / W ^ 3 + 3) fun Y ↦ by
      rw [hsum, iteratedDeriv_add (contDiff_const.mul h.contDiff).contDiffAt
        (contDiff_const.mul hν.contDiff).contDiffAt, iteratedDeriv_const_mul_field,
        iteratedDeriv_const_mul_field, h₃]
      have : 0 ≤ 24 * D / W ^ 3 := by positivity
      nlinarith [hthird Y]
  refine le_trans (le_trans ?_ key)
    (mul_le_mul_of_nonneg_left hr.le (by positivity))
  simpa using abs_sub_left_of_mem_uIcc hc

end Bound

section Margins

variable {k n i : ℕ} {X : SSet.{0}} {ι : Type*} [Fintype ι] {ax : Fin (k + n)}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {R : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (F : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → StraightFrame k n i L.unop.len)
  (ℓ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L →
    ExtSimplex L.unop.len → Fin (n + 1) → Fin (k + n) → ℝ)
  (t : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ)
  (hF : ∀ ⦃L⦄ (x : X.obj L), IsStraightFrame (R x) (F x))
  (hℓ : ∀ ⦃L⦄ (x : X.obj L), Continuous (ℓ x)) (ht : ∀ ⦃L⦄ (x : X.obj L), Continuous (t x))
  (hmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L) (s : ExtSimplex L'.unop.len),
    (F (X.map f x)).fixed s.1 = (F x).fixed (ExtSimplex.map f.unop.toOrderHom s).1 ∧
      ℓ (X.map f x) s = ℓ x (ExtSimplex.map f.unop.toOrderHom s) ∧
      t (X.map f x) s = t x (ExtSimplex.map f.unop.toOrderHom s))
  (hzero : ∀ ⦃L⦄ (x : X.obj L) s, (s, 0) ∈ (F x).boundSet ax g (ℓ x) (t x))
  (b : NaturalFunction X)

/-- **The magnifications of straight moves**: over their forms second derivatives up to the bound
are allowed. -/
def straightMargins : SmoothMargins X ℝ :=
  flatEnoughMargins
    (fun _ x ↦ (fun q ↦ (q.1.1, q.2)) ⁻¹' (F x).boundSet ax g (ℓ x) (t x)) b b b
    (fun _ x ↦ ((hF x).isOpen_boundSet (hℓ x) (ht x)).preimage
      (continuous_fst.fst.prodMk continuous_snd))
    (fun _ _ f x s _ c ↦ (F x).mem_boundSet_congr c
      (hmap f x s).1 (hmap f x s).2.1 (hmap f x s).2.2)
    fun _ x s _ _ ↦ hzero x s

/-- They are closed upwards. -/
theorem isUpperSet_straightMargins {L : SimplexCategoryᵒᵖ} (x : X.obj L)
    (s : ExtSimplex L.unop.len) :
    IsUpperSet {Λ | (straightMargins F ℓ t hF hℓ ht hmap hzero b).Allows x s Λ} :=
  isUpperSet_flatEnoughMargins _ _ _ _ _ _ _ x s

/-- **With them the second derivatives up to the bound are allowed** over the magnified form. -/
theorem mem_boundSet_of_straightMargins {L : SimplexCategoryᵒᵖ} {x : X.obj L}
    {s : ExtSimplex L.unop.len} {Λ c : ℝ}
    (hΛ : (straightMargins F ℓ t hF hℓ ht hmap hzero b).Allows x s Λ)
    (hc : |c| ≤ b.value x s) : (s, c / (1 + Λ)) ∈ (F x).boundSet ax g (ℓ x) (t x) := by
  rcases (abs_nonneg c).trans hc |>.eq_or_lt with e | e
  · simp [abs_nonpos_iff.1 (hc.trans e.ge), hzero]
  · have := hΛ.2 _ left_mem_uIcc (c / b.value x s)
      ⟨by rw [le_div_iff₀ e]; linarith [neg_abs_le c], by rw [div_le_one e]; exact le_of_abs_le hc⟩
    simpa [div_mul_cancel₀ _ e.ne'] using this

end Margins

section Leg

variable {k n : ℕ} {p : Fin (n + 1)} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)

/-- **The bound of the second derivatives of the straight move of a new leg.** -/
def legStraightBound : NaturalFunction (Z : SSet) where
  value _ z := ⟨fun s ↦ straightBound (levelReach (lastTwoIntervals (reachedFamily r z).I) s.1)
      ((legWidth r hfold hn hcharts hdown).value z s),
    (((legThird r hfold hn hcharts hdown).value z).continuous.add continuous_const).mul
      ((((legWidth r hfold hn hcharts hdown).value z).continuous.add continuous_const).add
        ((isShrinkRoom_legWidth r hfold hn hcharts hdown z).contDiff_reach.continuous.comp
          continuous_subtype_val))⟩
  value_map _ _ f z s := by
    simp only [ContinuousMap.coe_mk, levelReach, pointValue_val,
      (reachedProfile_map r hfold f z s).2.2, NaturalFunction.value_map]

end Leg

end TangleGeneral.Higher
