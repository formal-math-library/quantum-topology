import Canon.TangleGeneral.Continuous.Proofs.Marked.CutModel
import Canon.TangleGeneral.Continuous.Proofs.Marked.Moved
import Canon.TangleGeneral.Labels.Proofs.Thinning
import Canon.TangleGeneral.Local.Proofs.Trimming.Trimmable

/-!
# Moving families of marked members to thin position

Small moves keep an open condition on marked points, so a family of marked members moves through
marked members, fixed over the boundary, to members with a property which is open in the
parameter, holds over the boundary and holds for thin members.  With margins this property may be
to be trimmable into a subdiagram.

## Main results

* `TangleGeneral.Continuous.exists_marked_thinning_motion`.
* `TangleGeneral.Continuous.exists_marked_trimming_motion`: motions to trimmable members.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherBord
open TangleGeneral.Excision TangleGeneral.Excision.CutModel
open TangleGeneral.Labels (labelModel exists_thinning_motion)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {G : MarkCondition k n V}
  {d : (Fin (k + n) → SimplexCategory)ᵒᵖ} {l : ℕ}

/-- **The thinning motion of marked members.** A family of marked members of an open condition
moves through such members, fixed over the boundary, to members with a property that is open in
the parameter, holds over the boundary and holds for thin members. -/
theorem exists_marked_thinning_motion (hG : G.IsOpenCondition)
    (x : ((markedCutModel G π).diagram.obj d) _⦋l⦌)
    (R : ((markedCutModel G π).diagram.obj d) _⦋0⦌ → Prop)
    (hopen : ∀ {a : ℕ} (y : ((markedCutModel G π).diagram.obj d) _⦋a⦌),
      IsOpen (Set.ofPred fun s : TopologicalSimplex a ↦
        R (((trimming (markedCutModel G π)).pullbacks d).pull
          (ContinuousMap.const (TopologicalSimplex 0) s) y)))
    (hthin : ∀ v : ((markedCutModel G π).diagram.obj d) _⦋0⦌,
      IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v) → R v)
    (hbd : ∀ s : TopologicalSimplex l, (∃ i, s.1 i = 0) →
      R (((trimming (markedCutModel G π)).pullbacks d).pull
        (ContinuousMap.const (TopologicalSimplex 0) s) x)) :
    ∃ Φ : ∀ {a : ℕ}, C(TopologicalSimplex a, I × TopologicalSimplex l) →
        ((markedCutModel G π).diagram.obj d) _⦋a⦌,
      (∀ {a b : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex b))
        (w : C(TopologicalSimplex b, I × TopologicalSimplex l)),
        ((trimming (markedCutModel G π)).pullbacks d).pull u (Φ w) = Φ (w.comp u)) ∧
      (∀ {a : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex l)),
        Φ ((ContinuousMap.const _ (0 : I)).prodMk u) =
          ((trimming (markedCutModel G π)).pullbacks d).pull u x) ∧
      (∀ s : TopologicalSimplex l,
        R (Φ (ContinuousMap.const (TopologicalSimplex 0) ((1 : I), s)))) ∧
      ∀ (t : I) (s : TopologicalSimplex l), (∃ i, s.1 i = 0) →
        Φ (ContinuousMap.const (TopologicalSimplex 0) (t, s)) =
          ((trimming (markedCutModel G π)).pullbacks d).pull
            (ContinuousMap.const (TopologicalSimplex 0) s) x := by
  let x' : ((labelModel (markProj π V)).diagram.obj d) _⦋l⦌ := ⟨x.1, x.2.1⟩
  let R' : ((labelModel (markProj π V)).diagram.obj d) _⦋0⦌ → Prop := fun v ↦
    ∃ h : ∀ s, IsMarkedAt G (v.1 s), R ⟨v.1, v.2, h⟩
  obtain ⟨Φ, hnat, hzero, hgood, hend, hfix⟩ := exists_thinning_motion x'
    (fun μ ↦ IsMarkedAt G μ)
    (fun F hF J hJ hfam _ hT hTJ hsupp ↦
      exists_isMarkedAt_movedMember hG (isMarkedFamily_iff.2 x.2) F hF J hJ hfam hT hTJ hsupp)
    R' (fun {a} y hy ↦ by
      convert hopen (a := a) ⟨y.1, y.2, hy⟩ using 1
      ext s
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun _ ↦ hy _, h⟩⟩)
    (fun v hv hw ↦ ⟨hv, hthin ⟨v.1, v.2, hv⟩ hw⟩)
    (fun s hs ↦ ⟨fun _ ↦ x.2.2 _, hbd s hs⟩)
  refine ⟨fun w ↦ ⟨(Φ w).1, (Φ w).2, hgood w⟩, fun u w ↦ ?_, fun u ↦ ?_, fun s ↦ ?_,
    fun t s hs ↦ ?_⟩
  · exact Subtype.ext (congrArg Subtype.val (hnat u w) :)
  · exact Subtype.ext (congrArg Subtype.val (hzero u) :)
  · obtain ⟨_, h⟩ := hend s
    exact h
  · exact Subtype.ext (congrArg Subtype.val (hfix t s hs) :)

/-- **Motions to trimmable members.** With margins a family of marked members with robust boundary
moves, fixed over the boundary, to members trimmable into a subdiagram, when thin members are. -/
theorem exists_marked_trimming_motion (hG : G.IsOpenCondition)
    {Y : Local.Sub (markedCutModel G π).diagram}
    (hloc : (trimming (markedCutModel G π)).IsLocalInParameter Y)
    (hmargin : (trimming (markedCutModel G π)).HasMargin Y)
    (hthin : ∀ v : ((markedCutModel G π).diagram.obj d) _⦋0⦌,
      IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v) →
        (trimming (markedCutModel G π)).IsTrimmable Y v)
    (x : ((markedCutModel G π).diagram.obj d) _⦋l⦌)
    (hx : ∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
      ((trimming (markedCutModel G π)).robustUnion Y).Mem
        (((markedCutModel G π).diagram.obj d).map α.op x)) :
    ∃ Φ : ∀ {a : ℕ}, C(TopologicalSimplex a, I × TopologicalSimplex l) →
        ((markedCutModel G π).diagram.obj d) _⦋a⦌,
      (∀ {a b : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex b))
        (w : C(TopologicalSimplex b, I × TopologicalSimplex l)),
        ((trimming (markedCutModel G π)).pullbacks d).pull u (Φ w) = Φ (w.comp u)) ∧
      (∀ {a : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex l)),
        Φ ((ContinuousMap.const _ (0 : I)).prodMk u) =
          ((trimming (markedCutModel G π)).pullbacks d).pull u x) ∧
      (∀ s : TopologicalSimplex l, (trimming (markedCutModel G π)).IsTrimmable Y
        (Φ (ContinuousMap.const (TopologicalSimplex 0) ((1 : I), s)))) ∧
      ∀ (t : I) (s : TopologicalSimplex l), (∃ i, s.1 i = 0) →
        Φ (ContinuousMap.const (TopologicalSimplex 0) (t, s)) =
          ((trimming (markedCutModel G π)).pullbacks d).pull
            (ContinuousMap.const (TopologicalSimplex 0) s) x :=
  exists_marked_thinning_motion hG x ((trimming (markedCutModel G π)).IsTrimmable Y)
    (fun y ↦ Local.Trimming.isOpen_isTrimmable hmargin y) hthin
    fun _ hs ↦ Local.Trimming.isTrimmable_of_boundary hloc hmargin x hx hs

end TangleGeneral.Continuous
