import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Allowed
import Canon.TangleGeneral.Higher.Proofs.Meets.Local

/-!
# The classes of shifted tangles

Let the members of a marked tangle be those of another moved by a shift, each mark carried by the
differential at its point.  It lies in a meet of slope classes exactly when the differentials bring
every marked point of the first into these classes.  The zero function is allowed on tangles of
the step before.

## Main results

* `TangleGeneral.Higher.IsShift.mem_markedSub_slopeMeet_iff`: **meets of shifted tangles.**
* `TangleGeneral.Higher.isShearAllowed_zero`: no shift is needed on old tangles.
-/

open CategoryTheory Opposite Set Filter Canon.Bordism HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (σ τ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (K.unop i).len)
    L.unop.len)

/-- A tangle whose members are the images of those of another is in a class exactly when the class
holds at the images of all marked points. -/
theorem mem_markedSub_iff_of_changeTimes (G : MarkCondition k (n + 1) (Mark k n))
    {Θ : ExtSimplex L.unop.len → (Fin (k + (n + 1)) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {φ : ExtSimplex L.unop.len → Canon.Bordism.Ambient (k + (n + 1)) → Mark k n → Mark k n}
    (hU : ∀ s, (simplexMembers τ s).base.union =
      changeTimes (Θ s) '' (simplexMembers σ s).base.union)
    (hl : ∀ s e z, (simplexMembers σ s).label e = some z → ∃ z',
      (simplexMembers τ s).label (changeTimes (Θ s) e) = some z' ∧ z'.1.1.2 = φ s e z.1.1.2) :
    (markedSub G π).Mem (K := K) (l := L) τ ↔
      ∀ s e z, (simplexMembers σ s).label e = some z →
        G.Good (changeTimes (Θ s) '' (simplexMembers σ s).base.union) (changeTimes (Θ s) e)
          (φ s e z.1.1.2) := by
  refine ⟨fun h s e z hz ↦ ?_, fun h s e' z' hz' ↦ ?_⟩
  · obtain ⟨z', hz', hv⟩ := hl s e z hz
    rw [← hU, ← hv]
    exact h s _ _ hz'
  · have he' : e' ∈ (simplexMembers τ s).base.union :=
      (isTangFamily_simplexMembers τ).mem_union hz'
    rw [hU] at he'
    obtain ⟨e, he, rfl⟩ := he'
    have hz := label_simplexMembers_of_mem σ he
    obtain ⟨z'', hz'', hv⟩ := hl s e _ hz
    obtain rfl := Option.some_injective _ (hz'.symm.trans hz'')
    rw [hU, hv]
    exact h s e _ hz

variable {c : Fin (k + n)}
  {W : (Fin (k + (n + 1)) → ℝ) × ExtSimplex L.unop.len → ℝ} (hW : IsShift σ.I c.castSucc W)
  (hU : ∀ s, (simplexMembers τ s).base.union =
    changeTimes (shiftPoint c.castSucc W s) '' (simplexMembers σ s).base.union)
  (hl : ∀ s e z, (simplexMembers σ s).label e = some z → ∃ z',
    (simplexMembers τ s).label (changeTimes (shiftPoint c.castSucc W s) e) = some z' ∧
      z'.1.1.2 = z.1.1.2.pushMatrix (coordShearMatrix c (shiftCovector W s e.2)))
include hW hU hl

/-- **A shifted tangle is in a meet of slope classes** exactly when the differentials bring every
marked point into the classes. -/
theorem IsShift.mem_markedSub_slopeMeet_iff {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {v : Finset ℕ} :
    (markedSub (slopeMeet k n g j v) π).Mem (K := K) (l := L) τ ↔
      ∀ s e z, (simplexMembers σ s).label e = some z → ∀ i ∈ v,
        IsShearGood (g i) j c (shiftCovector W s e.2) (simplexMembers σ s).base.union e
          z.1.1.2 :=
  (mem_markedSub_iff_of_changeTimes σ τ _ hU hl).trans (forall_congr' fun s ↦ forall_congr'
    fun _ ↦ forall₂_congr fun _ _ ↦ hW.good_joinMeet_shiftPoint_iff s)

omit hW hU hl

variable {σ} {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {v : Finset ℕ}

/-- **The zero function is allowed on the tangles of the step before.** -/
theorem isShearAllowed_zero
    (h : (markedSub (filtrationCondition k n j) π).Mem (K := K) (l := L) σ)
    (s : ExtSimplex L.unop.len) :
    IsShearAllowed g j v c σ s
      (0 : (Fin (k + (n + 1)) → ℝ) × ExtSimplex L.unop.len → ℝ) :=
  ⟨fun _ ↦ by simp, fun _ _ _ _ _ ↦ EventuallyEq.rfl,
    ⟨0, Eventually.of_forall fun _ _ _ ↦ rfl⟩,
    fun e z hz _ _ ↦ isShearGood_of_filtrationCondition (h s e z hz)⟩

end TangleGeneral.Higher
