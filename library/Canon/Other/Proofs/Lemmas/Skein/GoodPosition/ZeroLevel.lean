import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.LevelInvariance
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.ShiftSteps

/-!
# Invariance from the zero levels

Levels of bands can be moved to zero by diffeomorphisms of the surface, so a value of tangles
admissible at the zero levels gives an invariant of isotopy as soon as it is constant along
admissible steps there and takes one value on a tangle admissible at a second level of one band and
on its image under a shift of that level to zero.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} [Finite ι] {b : ι → LevelBand F} {V : Type*}

/-- The shift of one band alone. -/
def singleShift [DecidableEq ι] (e : ι) (σ : LevelShift) : ι → LevelShift :=
  update (fun _ => LevelShift.refl) e σ

variable (b) in
/-- A value constant along steps admissible at the zero levels. -/
def IsStepInvariant (v : StatedTangle F → V) : Prop :=
  ∀ α β, StatedTangle.IsAdmissibleStep b (fun _ => 0) α β → v α = v β

variable (b) in
/-- A value constant along steps admissible at the zero levels, and equal on a tangle admissible
also at a level `d > 0` of one band and on its image when that level is shifted to zero. -/
structure IsZeroLevelInvariant [DecidableEq ι] (hb : Pairwise (Disjoint on fun e => (b e).range))
    (v : StatedTangle F → V) : Prop where
  eq_of_step : IsStepInvariant b v
  eq_of_shift : ∀ (e : ι) (d : ℝ) (σ : LevelShift) (α : StatedTangle F), 0 < d → σ.toFun d = 0 →
    IsAdmissible b (fun _ => 0) α.strands → IsAdmissibleAt (b e) d α.strands →
    v (α.map (bandsDiffeomorph hb (singleShift e σ))) = v α

variable {hb : Pairwise (Disjoint on fun e => (b e).range)}

variable (hb) in
/-- The value of a tangle at levels, read after moving these levels to zero. -/
def levelValue (v : StatedTangle F → V) (r : ι → ℝ) (α : StatedTangle F) : V :=
  v (α.map (bandsDiffeomorph hb fun e => (LevelShift.exists_shift (r e) 0).choose))

variable {v : StatedTangle F → V} (hP : IsStepInvariant b v)
include hP

/-- The value at levels may be read with any shifts of these levels to zero. -/
lemma levelValue_eq {r : ι → ℝ} {α : StatedTangle F} (h : IsAdmissible b r α.strands)
    (σ : ι → LevelShift) (hσ : ∀ e, (σ e).toFun (r e) = 0) :
    levelValue hb v r α = v (α.map (bandsDiffeomorph hb σ)) := by
  refine (hP _ _ ?_).symm
  have hs := fun e => (LevelShift.exists_shift (r e) 0).choose_spec
  have := isAdmissibleStep_of_eq_levels hb σ
    (fun e => (LevelShift.exists_shift (r e) 0).choose) h fun e => by rw [hσ e, hs e]
  simpa only [hσ] using this

/-- The value at levels is the value itself at the zero levels. -/
lemma levelValue_zero {α : StatedTangle F} (h : IsAdmissible b (fun _ => 0) α.strands) :
    levelValue hb v (fun _ => 0) α = v α :=
  (levelValue_eq hP h (fun _ => LevelShift.refl) fun _ => rfl).trans
    (hP _ _ (isAdmissibleStep_refl_map hb _ (fun _ _ => rfl) α h)).symm

/-- The value at levels is constant along steps admissible at these levels. -/
lemma levelValue_eq_of_step {r : ι → ℝ} {α β : StatedTangle F}
    (h : StatedTangle.IsAdmissibleStep b r α β) : levelValue hb v r α = levelValue hb v r β := by
  refine hP _ _ ?_
  have := isAdmissibleStep_map hb (fun e => (LevelShift.exists_shift (r e) 0).choose) h
  simpa only [(LevelShift.exists_shift _ 0).choose_spec] using this

omit hP
variable [DecidableEq ι] (hv : IsZeroLevelInvariant b hb v)
include hv

/-- Changing the level in one band does not change the value. -/
lemma levelValue_update {r : ι → ℝ} {e : ι} {c : ℝ} (hc : r e < c) {α : StatedTangle F}
    (h : IsAdmissible b r α.strands) (h' : IsAdmissible b (update r e c) α.strands) :
    levelValue hb v r α = levelValue hb v (update r e c) α := by
  set σ := fun e => (LevelShift.exists_shift (r e) 0).choose
  have hσ : ∀ e, (σ e).toFun (r e) = 0 := fun e => (LevelShift.exists_shift (r e) 0).choose_spec
  set d := (σ e).toFun c
  have hd : 0 < d := (hσ e).symm.trans_lt ((σ e).strictMono hc)
  obtain ⟨τ, hτ⟩ := LevelShift.exists_shift d 0
  set β := α.map (bandsDiffeomorph hb σ)
  have hβ : IsAdmissible b (fun _ => 0) β.strands := by
    simpa only [hσ] using isAdmissible_map hb σ h
  have hβd : IsAdmissibleAt (b e) d β.strands := by
    simpa using isAdmissible_map hb σ h' e
  have hcomp : (β.map (bandsDiffeomorph hb (singleShift e τ))).strands =
      (α.map (bandsDiffeomorph hb fun i => (singleShift e τ i).comp (σ i))).strands := by
    funext x s
    exact ((β.strands_map _ x s).trans (congrArg _ (α.strands_map _ x s))).trans
      ((framedMap_comp hb (singleShift e τ) σ _).trans (α.strands_map _ x s).symm)
  have hlev : ∀ i, ((singleShift e τ i).comp (σ i)).toFun (update r e c i) = 0 := fun i => by
    by_cases hi : i = e
    · subst hi
      simp [singleShift, LevelShift.comp, d, hτ]
    · simp [singleShift, LevelShift.comp, update_of_ne hi, hσ, LevelShift.refl]
  rw [levelValue_eq hv.eq_of_step h' _ hlev, show levelValue hb v r α = v β from rfl,
    ← hv.eq_of_shift e d τ β hd hτ hβ hβd]
  refine hv.eq_of_step _ _ (StatedTangle.isAdmissibleStep_of_isRenumbering (a := Equiv.refl _)
    (a' := Equiv.refl _) (t := fun _ => false) ?_
    (fun i e => congrArg (fun b => α.state (i, b)) (Bool.false_xor e)) ?_)
  · intro x s _
    rcases x with i | i <;> exact (congrFun (congrFun hcomp _) s).symm
  · intro i
    have := isAdmissible_map hb (fun i => (singleShift e τ i).comp (σ i)) h' i
    simp only [hlev] at this
    rw [hcomp]
    exact this

/-- The values at levels form a level invariant. -/
theorem isLevelInvariant_levelValue : IsLevelInvariant b (levelValue hb v) := by
  refine ⟨fun r α β h => levelValue_eq_of_step hv.eq_of_step h, fun r r' α hr hr' => ?_⟩
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, levelValue hb v r α = levelValue hb v (s.piecewise r' r) α by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s hes ih =>
    have hA : ∀ s : Finset ι, IsAdmissible b (s.piecewise r' r) α.strands := fun s i => by
      by_cases hi : i ∈ s <;> simp [hi, hr i, hr' i]
    rw [ih, Finset.piecewise_insert]
    have he : s.piecewise r' r e = r e := Finset.piecewise_eq_of_notMem _ _ _ hes
    rcases lt_trichotomy (r e) (r' e) with hlt | heq | hgt
    · exact levelValue_update hv (he.trans_lt hlt) (hA s)
        (by rw [← Finset.piecewise_insert]; exact hA _)
    · rw [← heq, ← he, update_eq_self]
    · have hback : update (update (s.piecewise r' r) e (r' e)) e (r e) = s.piecewise r' r := by
        rw [update_idem, ← he, update_eq_self]
      have h₁ : IsAdmissible b (update (s.piecewise r' r) e (r' e)) α.strands := by
        rw [← Finset.piecewise_insert]; exact hA _
      have := levelValue_update hv (e := e) (c := r e) (by simpa using hgt) h₁
        (by rw [hback]; exact hA s)
      rw [hback] at this
      exact this.symm

/-- **Invariance from the zero levels**: the value is that of an invariant of isotopy. -/
theorem exists_invariant_of_isZeroLevelInvariant :
    ∃ g : TangleClass F → V, ∀ α : StatedTangle F, IsAdmissible b (fun _ => 0) α.strands →
      g (TangleClass.mk α) = v α :=
  let ⟨g, hg⟩ := exists_invariant_of_isLevelInvariant hb (isLevelInvariant_levelValue hv)
  ⟨g, fun α hα => (hg _ α hα).trans (levelValue_zero hv.eq_of_step hα)⟩

omit [DecidableEq ι] hv in
/-- Every stated tangle is isotopic to one admissible at the zero levels. -/
theorem exists_isIsotopic_isAdmissible_zero (hb : Pairwise (Disjoint on fun e => (b e).range))
    (α : StatedTangle F) :
    ∃ β : StatedTangle F, α.IsIsotopic β ∧ IsAdmissible b (fun _ => 0) β.strands := by
  obtain ⟨β, r, hαβ, -, hβ⟩ := exists_isIsotopic_isAdmissible hb (fun _ => 0) α
  choose σ hσ using fun e => LevelShift.exists_shift (r e) 0
  refine ⟨β.map (bandsDiffeomorph hb σ), .trans _ _ _ hαβ (isIsotopic_map hb σ β), ?_⟩
  simpa only [hσ] using isAdmissible_map hb σ hβ

end Canon.Skein
