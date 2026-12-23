import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSideHomology
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SplitObstruction
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.WordSlide

/-!
# The word slide keeps no split

A map that acts on the based arcs between the marked points as a power of the word slide keeps no
side of a separating curve which holds the first marked point and whose classes are those of some,
but not all, handles.

## Main results

* `Canon.StandardSurface.not_shiftsArcs_split`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Path.Homotopic.Quotient (mk)

namespace Canon.StandardSurface

open HandlebodyProfile

variable {g : ℕ} {a : Surface g}

/-- A loop whose based loop has trivial class has trivial class. -/
theorem abelianizedClass_eq_zero_of_handleClass (ha : a ∈ quarter g (true, true))
    {q : FundamentalGroup (Surface g) a} (h : handleClass g (basedHom ha q) = 1) :
    abelianizedClass q = 0 := by
  let e := MulEquiv.ofBijective (basedHom ha) (basedHom_bijective ha)
  have h₁ : Abelianization.of (basedHom ha q) = 1 := by
    rw [← MonoidHom.mem_ker, Abelianization.ker_of, ← ker_handleClass, MonoidHom.mem_ker]
    exact h
  have h₂ := congrArg (Abelianization.map e.symm.toMonoidHom) h₁
  rw [Abelianization.map_of, map_one] at h₂
  rw [show e.symm.toMonoidHom (basedHom ha q) = q from e.symm_apply_apply q] at h₂
  exact congrArg Additive.ofMul h₂

/-- **The word slide keeps no split.** Let a map act on the based arcs between the marked points
as the `m`-th power of the word slide and keep a side of a separating curve which holds the first
marked point. The classes of the loops of that side are not those supported on some, but not all,
handles. -/
theorem not_shiftsArcs_split (hg : 2 ≤ g) {n : ℕ} (hn : 0 < n) (k : ℕ → ℤ)
    (hk : ∀ j < g, 1 < k j) {m : ℕ} (hm : 0 < m) {f : C(Surface g, Surface g)}
    (hf : ShiftsArcs f (slidePoints (g := g) (by omega) n : Set (Surface g))
      (⇑(loopAction (handleWord g k g) (handleWord_base k g)))^[m]
      (iterateShift (loopAction (handleWord g k g) (handleWord_base k g))
        (slideShift (by omega) n) m))
    {γ : SimpleClosedCurve (𝓡 2) (Surface g)} {e : ℝ × ℝ → Surface g} {U V : Set (Surface g)}
    (hs : γ.AreSides e U V) (hU : slidePoint (g := g) (by omega) n 0 ∈ U) (hfU : MapsTo f U U)
    {T : Set (Fin g)} (hT : T.Nonempty) (hT' : T ≠ univ)
    (hclass : ∀ w : Fin g → ℤ × ℤ,
      (∃ y : FundamentalGroup U ⟨_, hU⟩, handleClass g (basedHom (slidePoint_mem hg n 0).1
        (FundamentalGroup.map (subtypeInclusion U) ⟨_, hU⟩ y)) = .ofAdd w) ↔
        w ∈ HandleShear.supportedOn T) : False := by
  classical
  have ha := (slidePoint_mem (g := g) hg n 0).1
  set a := slidePoint (g := g) (by omega) n 0
  set ψ := loopAction (handleWord g k g) (handleWord_base k g)
  set H := (FundamentalGroup.map (subtypeInclusion U) ⟨a, hU⟩).range
  have haZ : a ∈ (slidePoints (g := g) (by omega) n : Set (Surface g)) :=
    Finset.mem_coe.2 (mem_slidePoints.2 ⟨0, hn, rfl⟩)
  obtain ⟨hfa, hshift⟩ := hf a haZ
  obtain ⟨j, hj⟩ := (ne_univ_iff_exists_notMem T).1 hT'
  refine not_invariant_split (T := T.toFinset) (j := j) (a := -1) k hm (by norm_num)
    (Set.toFinset_nonempty.2 hT) (by simpa using hj) (by simpa using hk j j.2)
    (c := iterateShift ψ (slideShift (by omega) n) m a) ?_ (G := H.map (basedHom ha)) ?_ ?_ ?_ ?_
  · rw [handleClass_iterateShift _ hn, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [HandleShear.iterate_handleShear_apply]
    simp
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩ i hi
    exact (hclass _).1 ⟨y, rfl⟩ i (by simpa using hi)
  · intro w hw
    obtain ⟨y, hy⟩ := (hclass w).2 fun i hi => hw i (by simpa using hi)
    exact ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, hy⟩
  · rintro _ ⟨y, hy, rfl⟩ h
    exact (Subgroup.map_commutator H H (basedHom ha)).le (Subgroup.mem_map_of_mem _
      (hs.mem_commutator_range (StandardCollar.orientation g) hy
      (abelianizedClass_eq_zero_of_handleClass ha h)))
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    let f' : C(U, U) := ⟨hfU.restrict, f.continuous.restrict hfU⟩
    have hp : f' ⟨a, hU⟩ = ⟨a, hU⟩ := Subtype.ext hfa
    refine ⟨FundamentalGroup.map (subtypeInclusion U) ⟨a, hU⟩
      (FundamentalGroup.mapOfEq f' hp y), ⟨_, rfl⟩, ?_⟩
    refine (congrArg (basedArc ha ha) ?_).trans (hshift a haZ ha ha hfa hfa _)
    induction y using Path.Homotopic.Quotient.ind with | mk p => ?_
    simp only [FundamentalGroup.map, FundamentalGroup.mapOfEq_apply, movedArc,
      FundamentalGroup.toPath, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg mk (Path.ext rfl)

end Canon.StandardSurface

end
