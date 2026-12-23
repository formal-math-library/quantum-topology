import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.TangleGeneral.VertexHomotopy
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Margins

/-!
# The families of a slot squeeze towards their centres

At chosen rates the new families of a slot of the step of Morse points map to squeezed ones of
the same slot, whose points lie in given open sets around the centres.  Ramps of the rates, first
of the trimming and of the last time and then of the rows, cut regularly all along, so the squeeze
is homotopic to forgetting the choices, which is a weak equivalence.

## Main definitions

* `TangleGeneral.Higher.squeezeProj T hj`: the families with chosen rates to those of the slot.
* `TangleGeneral.Higher.morseSqueezeMap T hj`: the squeeze at the chosen rates.

## Main results

* `TangleGeneral.Higher.mem_near_morseSqueezeMap`: the squeezed families are near the centres.
* `TangleGeneral.Higher.mk_morseSqueezeMap`: the homotopy.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open CobordismGeneral.Generation (rowCount kernelSign)
open TangleGeneral.Generation (OffBoundary)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

/-- Narrow folds only read the ends of the boxes and the rates at the parameter. -/
theorem IsNarrowFold.congr_ends {n d j l : ℕ} {K : Fin (d + 1) → ℕ}
    {σ : PBordSimplex 0 n (d + 1) K l} {ε : ℝ}
    {c lo lo' hi hi' g : ExtSimplex l → Fin (d + 1) → ℝ} {s : ExtSimplex l} {α β : ℝ}
    (h : IsNarrowFold σ j ε c lo hi g s α β) (e₁ : lo' s = lo s) (e₂ : hi' s = hi s) :
    IsNarrowFold σ j ε c lo' hi' g s α β := by
  unfold IsNarrowFold lowerEnd at h ⊢
  rwa [e₁, e₂]

section Ramp

variable {l m : ℕ}

/-- The progress of the trimming and of the last time at given values at the vertices. -/
def firstProgress (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) : ℝ :=
  Real.smoothTransition (2 * ExtSimplex.affine w s)

/-- The progress of the rows, which starts when the first one ends. -/
def secondProgress (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) : ℝ :=
  Real.smoothTransition (2 * ExtSimplex.affine w s - 1)

/-- A value on the segment between two others stays in an interval. -/
theorem add_mul_mem_Ioc {a b x y u : ℝ} (hx : x ∈ Ioc a b) (hy : y ∈ Ioc a b) (hu₀ : 0 ≤ u)
    (hu₁ : u ≤ 1) : x + u * (y - x) ∈ Ioc a b :=
  (convex_Ioc a b).add_smul_sub_mem hx hy ⟨hu₀, hu₁⟩

variable (w : Fin (l + 1) → ℝ)

/-- **The ramp of rates** from one half and one to given ones. -/
def SqueezeRates.ramp (R : SqueezeRates l) : SqueezeRates l where
  trim s := 1 / 2 + firstProgress w s * (R.trim s - 1 / 2)
  last s := 1 + firstProgress w s * (R.last s - 1)
  rows s := 1 + secondProgress w s * (R.rows s - 1)
  smooth_trim := (ExtSimplex.isSmooth_const _).add ((((ExtSimplex.isSmooth_const (2 : ℝ)).mul
    (ExtSimplex.isSmooth_affine w)).comp_contDiff Real.smoothTransition.contDiff).mul
      (R.smooth_trim.sub (ExtSimplex.isSmooth_const _)))
  smooth_last := (ExtSimplex.isSmooth_const _).add ((((ExtSimplex.isSmooth_const (2 : ℝ)).mul
    (ExtSimplex.isSmooth_affine w)).comp_contDiff Real.smoothTransition.contDiff).mul
      (R.smooth_last.sub (ExtSimplex.isSmooth_const _)))
  smooth_rows := (ExtSimplex.isSmooth_const _).add (((((ExtSimplex.isSmooth_const (2 : ℝ)).mul
    (ExtSimplex.isSmooth_affine w)).sub (ExtSimplex.isSmooth_const 1)).comp_contDiff
      Real.smoothTransition.contDiff).mul (R.smooth_rows.sub (ExtSimplex.isSmooth_const _)))
  trim_mem s := add_mul_mem_Ioc ⟨one_half_pos, le_rfl⟩ (R.trim_mem s)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  last_mem s := add_mul_mem_Ioc ⟨one_pos, le_rfl⟩ (R.last_mem s)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  rows_mem s := add_mul_mem_Ioc ⟨one_pos, le_rfl⟩ (R.rows_mem s)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

variable {w} (R : SqueezeRates l)

/-- The ramp pulls back. -/
theorem SqueezeRates.comp_ramp (f : Fin (m + 1) → Fin (l + 1)) :
    (R.ramp w).comp f = (R.comp f).ramp (w ∘ f) := by
  ext s <;> simp [ramp, firstProgress, secondProgress, ExtSimplex.affine_map, Function.comp_def]

/-- The ramp at one is the given rates. -/
theorem SqueezeRates.ramp_one : R.ramp (fun _ ↦ 1) = R := by
  have h₁ : Real.smoothTransition 2 = 1 := Real.smoothTransition.one_of_one_le one_le_two
  have h₂ : Real.smoothTransition (2 - 1) = 1 := by norm_num
  ext s <;> simp [ramp, firstProgress, secondProgress, ExtSimplex.affine_one, h₁, h₂]

/-- Where the rows have moved the trimming and the last time are the given ones. -/
theorem SqueezeRates.ramp_of_rows_ne {s : ExtSimplex l} (h : (R.ramp w).rows s ≠ 1) :
    (R.ramp w).trim s = R.trim s ∧ (R.ramp w).last s = R.last s := by
  have h₀ : secondProgress w s ≠ 0 := fun e ↦ h (by simp [ramp, e])
  have h₁ : firstProgress w s = 1 := Real.smoothTransition.one_of_one_le <| not_lt.1 fun hlt ↦
    h₀ (Real.smoothTransition.zero_of_nonpos (by linarith))
  simp [ramp, h₁]

/-- The rows never shrink more than to the given rate. -/
theorem SqueezeRates.rows_le_ramp (s : ExtSimplex l) : R.rows s ≤ (R.ramp w).rows s := by
  have := Real.smoothTransition.le_one (2 * ExtSimplex.affine w s - 1)
  simp only [ramp, secondProgress]
  nlinarith [(R.rows_mem s).2]

end Ramp

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V} {h₀ : IsGoodOffHorizontal π G₀}
  {hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v} {j : ℕ}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J}
  {Y : SSet.{0}} {q : Y ⟶ morseSlot h₀ hle j t} (T : SqueezeTarget q) (hj : j ≤ n + 1)

/-- The chosen rates are forgotten. -/
def squeezeForget : (squeezeMargins T hj).marked ⟶ Y :=
  (squeezeMargins T hj).proj ≫ (rowMargins T hj).proj ≫ (trimMargins q).proj

/-- **The families with chosen rates** as families of the slot. -/
def squeezeProj : (squeezeMargins T hj).marked ⟶ morseSlot h₀ hle j t :=
  squeezeForget T hj ≫ q

variable {T hj} {L L' : SimplexCategoryᵒᵖ} (u : (squeezeMargins T hj).marked.obj L)
  (w : Fin (L.unop.len + 1) → ℝ)

/-- **The ramp is regular all along.** -/
theorem isMorseRate_ramp (s : ExtSimplex L.unop.len) :
    IsMorseRate h₀ hle j ((squeezeProj T hj).app L u).1 ((targetRates u).ramp w) s := by
  by_cases hrows : ((targetRates u).ramp w).rows s = 1
  · exact Or.inl hrows
  obtain ⟨htrim, hlast⟩ := (targetRates u).ramp_of_rows_ne hrows
  refine Or.inr ?_
  rw [hlast]
  refine (IsNarrowFold.congr_ends (u.2.2 s).2.2 ?_ ?_).mono_rows ((targetRates u).rows_le_ramp s)
    fun i ↦ ((isCentredFamily_morseCentre h₀ hle j _ hj).rowGap_pos s i).le
  all_goals funext i; simp only [trimLower, trimUpper, htrim]; rfl

/-- A stage of the squeeze of a family of the slot. -/
def squeezeStage : (morseSlot h₀ hle j t).obj L :=
  ⟨squeezedMorse h₀ hle j hj ((squeezeProj T hj).app L u).1 ((targetRates u).ramp w)
      (isMorseRate_ramp u w),
    (slot_squeezedMorse h₀ hle j hj _ _ (isMorseRate_ramp u w)).trans
      ((squeezeProj T hj).app L u).2⟩

/-- The stages pull back. -/
theorem map_squeezeStage (f : L ⟶ L') :
    (morseSlot h₀ hle j t).map f (squeezeStage u w) =
      squeezeStage ((squeezeMargins T hj).marked.map f u) (w ∘ f.unop.toOrderHom) :=
  Subtype.ext <| (map_squeezedMorse h₀ hle j hj _ _ (isMorseRate_ramp u w) f).trans
    (squeezedMorse_congr h₀ hle j hj _ _ _
      (congrArg Subtype.val (NatTrans.naturality_apply (squeezeProj T hj) f u) :).symm
      (((targetRates u).comp_ramp f.unop.toOrderHom).trans (by rw [targetRates_map])))

/-- The stages start at the family. -/
theorem squeezeStage_zero : squeezeStage u (fun _ ↦ 0) = (squeezeProj T hj).app L u :=
  Subtype.ext <| squeezedMorse_one h₀ hle j hj _ _ _
    (fun s ↦ by simp [SqueezeRates.ramp, firstProgress, ExtSimplex.affine_zero])
    (fun s ↦ by simp [SqueezeRates.ramp, firstProgress, ExtSimplex.affine_zero])
    fun s ↦ by
      simp [SqueezeRates.ramp, secondProgress, ExtSimplex.affine_zero,
        Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]

variable (T hj) in
/-- **The squeeze at the chosen rates.** -/
def morseSqueezeMap : (squeezeMargins T hj).marked ⟶ morseSlot h₀ hle j t where
  app _ := ↾fun u ↦ squeezeStage u fun _ ↦ 1
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun u ↦
    (map_squeezeStage u (fun _ ↦ 1) f).symm

variable (T hj) in
/-- **The squeeze is homotopic to forgetting the choices.** -/
theorem mk_morseSqueezeMap :
    HigherCat.HomotopyClass.mk (morseSqueezeMap T hj) =
      HigherCat.HomotopyClass.mk (squeezeProj T hj) :=
  (mk_eq_of_vertexValues (f₀ := squeezeProj T hj) (f₁ := morseSqueezeMap T hj)
    (fun _ w u ↦ squeezeStage u w) (fun f w u ↦ map_squeezeStage u w f)
    (fun _ u ↦ squeezeStage_zero u) fun _ _ ↦ rfl).symm

/-- **The squeezed families lie in the open sets.** -/
theorem mem_near_morseSqueezeMap {x : Total 0 (k + (n + 1)) L.unop.len}
    (hx : x ∈ (morseStepFamily h₀ hle j ((morseSqueezeMap T hj).app L u).1).M) :
    (x.2.1, x.2.2) ∈ T.near ((squeezeForget T hj).app L u) := by
  refine mem_of_mem_squeezedMorse h₀ hle j hj _ _ (isMorseRate_ramp u fun _ ↦ 1) (fun s ↦ ?_) hx
  rw [SqueezeRates.ramp_one]
  exact isLowInside_targetRates u s

end TangleGeneral.Higher
