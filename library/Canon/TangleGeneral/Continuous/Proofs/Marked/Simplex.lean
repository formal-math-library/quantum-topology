import Canon.TangleGeneral.Continuous.Proofs.Marked.Member
import Canon.TangleGeneral.Continuous.Proofs.Simplex
import Canon.TangleGeneral.Smoothing.Proofs.FramedCondition
import Canon.TangleGeneral.Smoothing.Proofs.MarkLabel

/-!
# Marked simplices as smooth families of marked members

The family of a simplex labelled by values over planes is a family of marked members exactly when
the value meets the condition at every point. Marked curves are tangles labelled by covectors over
the base plane, and their horizontal points are framed exactly when their families meet the
condition of framed height.

## Main results

* `TangleGeneral.Continuous.isMarkedFamily_simplexMembers_iff`.
* `TangleGeneral.Continuous.isMarkedFamily_toLabelled_iff`: conditions on the fibres of curves.
* `TangleGeneral.Continuous.isMarkedFamily_framedCondition_iff`.
-/

open Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart points baseMap)
open TangleGeneral.Generation (MarkedSimplex framedPoint IsFramedAt hasPoints_framedPoint_iff)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n l : ℕ} {X V : Type} [TopologicalSpace X] [TopologicalSpace V] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ} {G : MarkCondition k n V}

/-- The family of a simplex is marked exactly when the value is good at every point. -/
theorem isMarkedFamily_simplexMembers_iff
    (σ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l) :
    IsMarkedFamily G (simplexMembers σ) ↔ ∀ q : points σ.M,
      G.Good (simplexMembers σ q.1.2).base.union (ofEuclid (k + n) q.1.1) (σ.label q).1.1.2 := by
  refine ⟨fun h q ↦ ?_, fun h ↦ ⟨isTangFamily_simplexMembers σ, fun s e z hz ↦ ?_⟩⟩
  · have hmem : ofEuclid (k + n) q.1.1 ∈ (simplexMembers σ q.1.2).base.union :=
      mem_union_stableTuple.2
        ⟨funext fun j ↦ by simp [ofEuclid, inclLinear], by rw [toEuclid_ofEuclid]; exact q.2⟩
    exact h.good _ _ (σ.label q) ((label_simplexMembers_of_mem σ hmem).trans
      (congrArg some (σ.label_congr (Prod.ext (toEuclid_ofEuclid q.1.1) rfl))))
  · have he := (isTangFamily_simplexMembers σ).mem_union hz
    obtain rfl : σ.label _ = z :=
      Option.some_injective _ ((label_simplexMembers_of_mem σ he).symm.trans hz)
    have h' := h ⟨(toEuclid (k + n) e, s), (mem_union_stableTuple.1 he).2⟩
    rwa [ofEuclid_toEuclid (mem_union_stableTuple.1 he).1] at h'

/-- For a condition which reads the member at constant position, the family of a marked curve
meets the condition exactly when the fibres of the curve do, for the marks. -/
theorem isMarkedFamily_toLabelled_iff {G : MarkCondition k 1 (Fin (k + 1) → ℝ)}
    (Φ : Set (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → Prop)
    (hΦ : ∀ U e w, G.Good U e w ↔ Φ {y | ((e.1, y) : Canon.Bordism.Ambient (k + 1)) ∈ U} e.2 w)
    {kk : Fin (k + 1) → ℕ} (σ : MarkedSimplex kk l) :
    IsMarkedFamily (π := baseMap 0 k 1) G (simplexMembers (n := 1) σ.toLabelled) ↔
      ∀ x, ∀ hx : x ∈ σ.M,
        Φ {y | ((x.1, y, x.2.2) : Total 0 (k + 1) l) ∈ σ.M} x.2.1 (σ.markAt hx) := by
  rw [isMarkedFamily_simplexMembers_iff]
  have hset : ∀ (x : Fin 0 → ℝ) (s : ExtSimplex l) (e : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))),
      {y | ((ofEuclid (k + 1) e).1, y) ∈ (simplexMembers (n := 1) σ.toLabelled s).base.union} =
        {y | ((x, y, s) : Total 0 (k + 1) l) ∈ σ.M} := fun x s e ↦ by
    ext y
    change _ ↔ (x, y, s) ∈ σ.M
    have h0 : (toEuclid (k + 1) ((ofEuclid (k + 1) e).1, y)) = euclid 0 (k + 1) (x, y) :=
      show euclid 0 (k + 1) (projLinear (k + 1) 0 ((ofEuclid (k + 1) e).1, y)) = _ from
        congrArg (euclid 0 (k + 1)) (Prod.ext (Subsingleton.elim _ _) rfl)
    refine mem_union_stableTuple.trans ⟨fun h ↦ ?_, fun h ↦
      ⟨funext fun j ↦ by simp [ofEuclid, inclLinear], ?_⟩⟩
    · have h' := h.2
      rw [h0] at h'
      exact h'
    · rw [h0]
      exact h
  have hsnd : ∀ a : (Fin 0 → ℝ) × (Fin (k + 1) → ℝ),
      (ofEuclid (k + 1) (euclid 0 (k + 1) a)).2 = a.2 := fun a ↦ by simp [ofEuclid, inclLinear]
  refine ⟨fun h x hx ↦ ?_, fun h q ↦ ?_⟩
  · have h' := (hΦ _ _ _).1 (h ⟨(euclid 0 (k + 1) (x.1, x.2.1), x.2.2), euclid_mem_fibre hx⟩)
    rw [hset x.1 x.2.2, hsnd] at h'
    exact h'
  · obtain ⟨⟨e, s⟩, hq⟩ := q
    obtain ⟨a, rfl⟩ := (euclid 0 (k + 1)).surjective e
    refine (hΦ _ _ _).2 ?_
    rw [hset a.1 s, hsnd]
    exact h (a.1, a.2, s) hq

/-- The heights of a marked curve are framed exactly when its family meets the condition of framed
height. -/
theorem isMarkedFamily_framedCondition_iff {kk : Fin (k + 1) → ℕ} (σ : MarkedSimplex kk l) :
    IsMarkedFamily (π := baseMap 0 k 1) (framedCondition k)
        (simplexMembers (n := 1) σ.toLabelled) ↔
      σ.HasPoints framedPoint :=
  (isMarkedFamily_toLabelled_iff IsFramedAt (fun _ _ _ ↦ Iff.rfl) σ).trans
    (hasPoints_framedPoint_iff σ).symm

end TangleGeneral.Continuous
