import Canon.TangleGeneral.Higher.Proofs.Birth.DualBound

/-!
# The margins of a path of covectors along straight frames

Covectors which move straight to others which project to the same multiples of the rows allow
vanishing second derivatives at all times.  As the allowed second derivatives are open, all of them
up to a natural bound are allowed over large factors of the form, at all times at once, and these
factors are margins closed upwards.

## Main definitions

* `TangleGeneral.Higher.covectorLine`: the covectors on the way.
* `TangleGeneral.Higher.covectorBoundSet`: the second derivatives allowed on the way.
* `TangleGeneral.Higher.covectorMargins`: **the factors.**

## Main results

* `TangleGeneral.Higher.IsStraightFrame.mem_covectorBoundSet_zero`: zero is allowed.
* `TangleGeneral.Higher.mem_boundSet_of_covectorMargins`: **with the factors all second
  derivatives up to the bound are allowed.**
-/

open CategoryTheory Opposite Matrix Set HigherBord
open CobordismGeneral.Generation (rowDir)
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

/-- The covectors on the straight way to others. -/
def covectorLine (ℓ₀ ℓ₁ : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ) (c : ℝ) :
    ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ :=
  fun s ↦ (1 - c) • ℓ₀ s + c • ℓ₁ s

variable {ι : Type*} [Fintype ι] {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {ax : Fin (k + n)}

/-- **Zero is allowed on the way** when both covectors project to the same multiples of the rows
and the slopes read them. -/
theorem IsStraightFrame.mem_covectorBoundSet_zero
    {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {F : StraightFrame k n i l}
    (h : IsStraightFrame R F) {s : ExtSimplex l} (hi : i ≤ n) (a₀ : ι)
    (hax : ∀ x, 0 < (R s.1 a₀ *ᵥ x) (Fin.last i) → 0 < F.lift s.1 x ax)
    {ℓ₀ ℓ₁ : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ}
    {t : ExtSimplex l → Fin (k + (n + 1)) → ℝ} {e : Fin (i + 1) → ℝ} (he : ∀ a, 0 < e a)
    (h₀ : ∀ a : Fin (i + 1), rowProjection (F.rows s.1) *ᵥ
      ℓ₀ s (a.castLE (Nat.succ_le_succ hi)) = (e a)⁻¹ • F.rows s.1 a)
    (h₁ : ∀ a : Fin (i + 1), rowProjection (F.rows s.1) *ᵥ
      ℓ₁ s (a.castLE (Nat.succ_le_succ hi)) = (e a)⁻¹ • F.rows s.1 a)
    (hslope : ∀ a x (b : Fin (i + 1)), i + 1 ≤ n + (b : ℕ) →
      F.plane s.1 (F.lift s.1 x) = F.lift s.1 x →
      e b * (R s.1 a *ᵥ x) b = (Fin.snoc (fun c : Fin n ↦ (g a *ᵥ fun r ↦
        Real.exp (t s r.castSucc / 2) * F.lift s.1 x r) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ)
          (rowDir b)) (c : ℝ) : (s, 0) ∈ F.boundSet ax g (covectorLine ℓ₀ ℓ₁ c) t :=
  h.mem_boundSet_zero_of_axis_pos hi a₀ hax he (fun a ↦ by
    simp only [covectorLine, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul, h₀, h₁]
    module) hslope

variable {X : SSet.{0}} (g ax) (F : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → StraightFrame k n i L.unop.len)
  (ℓ₀ ℓ₁ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L →
    ExtSimplex L.unop.len → Fin (n + 1) → Fin (k + n) → ℝ)
  (t : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ)

/-- **The second derivatives allowed at a parameter and a time of the way** of the covectors. -/
def covectorBoundSet {L : SimplexCategoryᵒᵖ} (x : X.obj L) :
    Set ((ExtSimplex L.unop.len × ℝ) × ℝ) :=
  {q | (q.1.1, q.2) ∈ (F x).boundSet ax g (covectorLine (ℓ₀ x) (ℓ₁ x) q.1.2) (t x)}

variable {g ax} {R : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, X.obj L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (hF : ∀ ⦃L⦄ (x : X.obj L), IsStraightFrame (R x) (F x))
  (hℓ₀ : ∀ ⦃L⦄ (x : X.obj L), Continuous (ℓ₀ x)) (hℓ₁ : ∀ ⦃L⦄ (x : X.obj L), Continuous (ℓ₁ x))
  (ht : ∀ ⦃L⦄ (x : X.obj L), Continuous (t x))
  (hmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : X.obj L) (s : ExtSimplex L'.unop.len),
    (F (X.map f x)).fixed s.1 = (F x).fixed (ExtSimplex.map f.unop.toOrderHom s).1 ∧
      ℓ₀ (X.map f x) s = ℓ₀ x (ExtSimplex.map f.unop.toOrderHom s) ∧
      ℓ₁ (X.map f x) s = ℓ₁ x (ExtSimplex.map f.unop.toOrderHom s) ∧
      t (X.map f x) s = t x (ExtSimplex.map f.unop.toOrderHom s))

omit [Fintype ι] in
include hmap in
/-- **It is natural.** -/
theorem mem_covectorBoundSet_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : X.obj L)
    (s : ExtSimplex L'.unop.len) (τ c : ℝ) :
    ((s, τ), c) ∈ covectorBoundSet g ax F ℓ₀ ℓ₁ t (X.map f x) ↔
      ((ExtSimplex.map f.unop.toOrderHom s, τ), c) ∈ covectorBoundSet g ax F ℓ₀ ℓ₁ t x :=
  StraightFrame.mem_boundSet_congr c (hmap f x s).1
    (by simp only [covectorLine, (hmap f x s).2.1, (hmap f x s).2.2.1]) (hmap f x s).2.2.2

include hF hℓ₀ hℓ₁ ht hmap in
/-- **It is open.** -/
theorem isOpen_covectorBoundSet {L : SimplexCategoryᵒᵖ} (x : X.obj L) :
    IsOpen (covectorBoundSet g ax F ℓ₀ ℓ₁ t x) := by
  set x' := X.map (splitVertex L) x
  have hτ : Continuous fun s : ExtSimplex (L.unop.len + 1) ↦ s.1 (Fin.last _) :=
    (continuous_apply _).comp continuous_subtype_val
  have hO : IsOpen ((F x').boundSet ax g
      (fun s ↦ covectorLine (ℓ₀ x') (ℓ₁ x') (s.1 (Fin.last _)) s) (t x')) :=
    (hF x').isOpen_boundSet
      (((continuous_const.sub hτ).smul (hℓ₀ x')).add (hτ.smul (hℓ₁ x'))) (ht x')
  have hpre := hO.preimage (f := fun q : (ExtSimplex L.unop.len × ℝ) × ℝ ↦
    (splitLast q.1.1 q.1.2, q.2)) ((continuous_splitLast.comp continuous_fst).prodMk continuous_snd)
  convert hpre using 1
  ext ⟨⟨s, τ⟩, c⟩
  have hs : ExtSimplex.map (splitVertex L).unop.toOrderHom (splitLast s τ) = s :=
    map_splitLast _ _
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hmap (splitVertex L) x (splitLast s τ)
  rw [hs] at h₀ h₁ h₂ h₃
  refine (StraightFrame.mem_boundSet_congr (F := F x) (F' := F x') c h₀ ?_ h₃).symm
  show covectorLine (ℓ₀ x') (ℓ₁ x') ((splitLast s τ).1 (Fin.last _)) (splitLast s τ) = _
  simp only [covectorLine, splitLast_last]
  rw [h₁, h₂]

variable (hzero : ∀ ⦃L⦄ (x : X.obj L) s τ,
    ((s, τ), (0 : ℝ)) ∈ covectorBoundSet g ax F ℓ₀ ℓ₁ t x)
  (b : NaturalFunction X)

/-- **The factors**: over them the second derivatives up to the bound are allowed on the way. -/
def covectorMargins : SmoothMargins X ℝ :=
  flatEnoughMargins (fun _ x ↦ covectorBoundSet g ax F ℓ₀ ℓ₁ t x)
    ⟨fun _ _ ↦ ContinuousMap.const _ 0, fun _ _ _ _ _ ↦ rfl⟩
    ⟨fun _ _ ↦ ContinuousMap.const _ 1, fun _ _ _ _ _ ↦ rfl⟩ b
    (fun _ x ↦ isOpen_covectorBoundSet F ℓ₀ ℓ₁ t hF hℓ₀ hℓ₁ ht hmap x)
    (fun _ _ f x s τ c ↦ mem_covectorBoundSet_map F ℓ₀ ℓ₁ t hmap f x s τ c)
    fun _ x s τ _ ↦ hzero x s τ

/-- They are closed upwards. -/
theorem isUpperSet_covectorMargins {L : SimplexCategoryᵒᵖ} (x : X.obj L)
    (s : ExtSimplex L.unop.len) :
    IsUpperSet {Λ | (covectorMargins F ℓ₀ ℓ₁ t hF hℓ₀ hℓ₁ ht hmap hzero b).Allows x s Λ} :=
  isUpperSet_flatEnoughMargins _ _ _ _ _ _ _ x s

/-- **With them the second derivatives up to the bound are allowed** over the factor on the
way. -/
theorem mem_boundSet_of_covectorMargins {L : SimplexCategoryᵒᵖ} {x : X.obj L}
    {s : ExtSimplex L.unop.len} {Λ c : ℝ}
    (hΛ : (covectorMargins F ℓ₀ ℓ₁ t hF hℓ₀ hℓ₁ ht hmap hzero b).Allows x s Λ)
    (hc : |c| ≤ b.value x s) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (s, c / (1 + Λ)) ∈ (F x).boundSet ax g (covectorLine (ℓ₀ x) (ℓ₁ x) τ) (t x) := by
  rcases (abs_nonneg c).trans hc |>.eq_or_lt with e | e
  · simpa [covectorBoundSet, abs_nonpos_iff.1 (hc.trans e.ge)] using hzero x s τ
  · have := hΛ.2 τ (by simpa [uIcc_of_le (zero_le_one' ℝ)] using hτ) (c / b.value x s)
      ⟨by rw [le_div_iff₀ e]; linarith [neg_abs_le c], by rw [div_le_one e]; exact le_of_abs_le hc⟩
    simpa [covectorBoundSet, div_mul_cancel₀ _ e.ne'] using this

end TangleGeneral.Higher

end
