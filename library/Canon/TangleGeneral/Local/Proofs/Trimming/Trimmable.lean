import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.HornRetraction
import Canon.TangleGeneral.Local.Proofs.Trimming.Margin

/-!
# Trimmable simplices and motions into the robust ones

A simplex of parameter zero is trimmable for a subdiagram when some trimming of it lies in it.
With margins this is an open condition along each simplex, and robustness says that the simplex is
trimmable at each parameter.  So a motion of a simplex with robust boundary which is stationary
over the boundary and ends at trimmable members is a deformation to a robust simplex relative to
the boundary.

## Main definitions

* `TangleGeneral.Local.Trimming.IsTrimmable`: some trimming of a member lies in the subdiagram.

## Main results

* `TangleGeneral.Local.Trimming.isOpen_exists_trim_mem`, `isOpen_isTrimmable`.
* `TangleGeneral.Local.Trimming.deforms_robustUnion_of_motion`: motions give deformations.
-/

open CategoryTheory Simplicial Opposite Set Canon
open CobordismLow.Tower (Scale)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Local.Trimming

variable {N : ℕ} {F : Diagram N} (T : Trimming F) (Y : Sub F)
  {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ}

/-- Some trimming of the member lies in the subdiagram. -/
def IsTrimmable (y : (F.obj K) _⦋0⦌) : Prop :=
  ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1), Y.Mem (T.trim (Scale.const 0 c hc) y)

variable {T Y} (hloc : T.IsLocalInParameter Y) (hmargin : T.HasMargin Y)

include hmargin in
/-- With margins, some trimming above a number lying in the subdiagram is an open condition on
the parameter. -/
theorem isOpen_exists_trim_mem {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (x : (F.obj K) _⦋l⦌) :
    IsOpen (Set.ofPred fun s : TopologicalSimplex l ↦ ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1), c₀ < c ∧
      Y.Mem (T.trim (Scale.const 0 c hc)
        ((T.pullbacks K).pull (ContinuousMap.const (TopologicalSimplex 0) s) x))) := by
  refine isOpen_iff_forall_mem_open.2 fun s ⟨c, hc, hlt, h⟩ ↦ ?_
  have hc2 : (c₀ + c) / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  obtain ⟨O, hO, hs, hu⟩ :=
    hmargin x (Scale.const l ((c₀ + c) / 2) hc2) s c hc h (show (c₀ + c) / 2 < c by linarith)
  refine ⟨O, fun t ht ↦ ⟨(c₀ + c) / 2, hc2, by linarith, (congrArg Y.Mem ?_).mp
    (hu (ContinuousMap.const (TopologicalSimplex 0) t) ?_)⟩, hO, hs⟩
  · exact T.pull_trim _ _ x
  · rintro _ ⟨_, rfl⟩
    exact ht

include hmargin in
/-- With margins, being trimmable is an open condition on the parameter. -/
theorem isOpen_isTrimmable (x : (F.obj K) _⦋l⦌) :
    IsOpen (Set.ofPred fun s : TopologicalSimplex l ↦ T.IsTrimmable Y
      ((T.pullbacks K).pull (ContinuousMap.const (TopologicalSimplex 0) s) x)) := by
  convert isOpen_exists_trim_mem hmargin le_rfl x using 3 with s
  exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, hc.1, h⟩, fun ⟨c, hc, _, h⟩ ↦ ⟨c, hc, h⟩⟩

include hloc hmargin in
/-- A motion all whose members are trimmable passes through robust simplices. -/
theorem mem_robustUnion_of_motion {P : Type} [TopologicalSpace P]
    (Φ : ∀ {a : ℕ}, C(TopologicalSimplex a, P) → (F.obj K) _⦋a⦌)
    (hnat : ∀ {a b : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex b))
      (w : C(TopologicalSimplex b, P)), (T.pullbacks K).pull u (Φ w) = Φ (w.comp u))
    {a : ℕ} (w : C(TopologicalSimplex a, P))
    (h : ∀ s, T.IsTrimmable Y (Φ (ContinuousMap.const (TopologicalSimplex 0) (w s)))) :
    (T.robustUnion Y).Mem (Φ w) := by
  refine (mem_robustUnion_iff hloc hmargin).2 fun s ↦ ?_
  rw [hnat]
  exact h s

include hloc hmargin in
/-- Over the boundary of the parameters, a simplex with robust boundary is trimmable. -/
theorem isTrimmable_of_boundary (x : (F.obj K) _⦋l⦌)
    (hx : ∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
      (T.robustUnion Y).Mem ((F.obj K).map α.op x))
    {s : TopologicalSimplex l} (hs : ∃ i, s.1 i = 0) :
    T.IsTrimmable Y ((T.pullbacks K).pull (ContinuousMap.const (TopologicalSimplex 0) s) x) := by
  obtain ⟨i, hi⟩ := hs
  cases l with
  | zero =>
    have h := s.2.2
    rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 i] at h
    exact absurd (hi.symm.trans h) zero_ne_one
  | succ l =>
    obtain ⟨u, rfl⟩ := TopologicalSimplex.exists_map_δ_eq i s hi
    have h := hx (SimplexCategory.δ i) fun hs ↦ by
      obtain ⟨j, hj⟩ := hs i
      exact Fin.succAbove_ne i j hj
    rw [← (T.pullbacks K).pull_map (a := l) (b := l + 1) (SimplexCategory.δ i) x] at h
    have h' := (mem_robustUnion_iff hloc hmargin).1 h u
    rwa [(T.pullbacks K).pull_pull, ContinuousMap.comp_const] at h'

include hloc hmargin in
/-- **Motions give deformations.** A motion of a simplex with robust boundary, stationary over
the boundary of the parameters and trimmable at time one, deforms it to a robust simplex relative
to the boundary. -/
theorem deforms_robustUnion_of_motion (x : (F.obj K) _⦋l⦌)
    (hx : ∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
      (T.robustUnion Y).Mem ((F.obj K).map α.op x))
    (Φ : ∀ {a : ℕ}, C(TopologicalSimplex a, I × TopologicalSimplex l) → (F.obj K) _⦋a⦌)
    (hnat : ∀ {a b : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex b))
      (w : C(TopologicalSimplex b, I × TopologicalSimplex l)),
      (T.pullbacks K).pull u (Φ w) = Φ (w.comp u))
    (hzero : ∀ {a : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex l)),
      Φ ((ContinuousMap.const _ (0 : I)).prodMk u) = (T.pullbacks K).pull u x)
    (hend : ∀ s : TopologicalSimplex l,
      T.IsTrimmable Y (Φ (ContinuousMap.const (TopologicalSimplex 0) ((1 : I), s))))
    (hstationary : ∀ (t : I) (s : TopologicalSimplex l), (∃ i, s.1 i = 0) →
      Φ (ContinuousMap.const (TopologicalSimplex 0) (t, s)) =
        (T.pullbacks K).pull (ContinuousMap.const (TopologicalSimplex 0) s) x) :
    (T.pullbacks K).Deforms ((T.robustUnion Y).set K) x := by
  refine ⟨fun {a} ↦ Φ, fun α w ↦ ?_, hzero, fun {a} w hw ↦ ?_⟩
  · rw [← (T.pullbacks K).pull_map, hnat]
  · refine mem_robustUnion_of_motion hloc hmargin Φ hnat w fun s ↦ ?_
    rcases hw s with h | h
    · rw [show w s = ((1 : I), (w s).2) from Prod.ext h rfl]
      exact hend _
    · rw [show w s = ((w s).1, (w s).2) from rfl, hstationary _ _ h]
      exact isTrimmable_of_boundary hloc hmargin x hx h

end TangleGeneral.Local.Trimming
