import Canon.TangleGeneral.Continuous.Proofs.Heights
import Canon.TangleGeneral.Continuous.Proofs.Marked.Model

/-!
# Openness and covers of conditions in families of marked members

A family of labelled members without heights is a fibrewise submanifold over its parameters with
continuous values, so the points with good values for an open condition form an open set.  A
condition is covered by others when one of them holds wherever it does on such submanifolds; then
one of them holds wherever it does in a family.

## Main definitions

* `TangleGeneral.Continuous.MarkCondition.IsCoveredBy G Gs`: covers of a condition.

## Main results

* `TangleGeneral.Continuous.exists_fibrewiseSubmanifold`: families as fibrewise submanifolds.
* `TangleGeneral.Continuous.MarkCondition.IsOpenCondition.isOpen_setOf_good`.
* `TangleGeneral.Continuous.MarkCondition.IsCoveredBy.exists_good`.
-/

open Set Canon.Bordism HigherBord
open CobordismLow (totalSet)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {K : Fin (k + n) → ℕ} {P : Type} [TopologicalSpace P]
  {G : MarkCondition k n V}

/-- One of several conditions holds at every point of a fibrewise submanifold where a condition
does. -/
def MarkCondition.IsCoveredBy {ι : Type*} (G : MarkCondition k n V)
    (Gs : ι → MarkCondition k n V) : Prop :=
  ∀ (P : Type) [TopologicalSpace P] (S : Set (((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P)),
    IsFibrewiseSubmanifold n S → ∀ (p : ↥S) (x : V),
      G.Good (inclLinear (k + n) 0 '' {e | (e, p.1.2) ∈ S}) (inclLinear (k + n) 0 p.1.1) x →
        ∃ a, (Gs a).Good (inclLinear (k + n) 0 '' {e | (e, p.1.2) ∈ S})
          (inclLinear (k + n) 0 p.1.1) x

/-- The members of a family of labelled members are the fibres of a fibrewise submanifold. -/
theorem exists_fibrewiseSubmanifold {v : P → TangMember π K} (hv : IsTangFamily v) :
    ∃ S : Set (((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P), IsFibrewiseSubmanifold n S ∧
      ∀ s, inclLinear (k + n) 0 '' {x | (x, s) ∈ S} = (v s).base.union := by
  obtain ⟨F, hF⟩ := hv.isMemberFamily
  have hu : ∀ s, (v s).base.union = {e | (e, s) ∈ F.part 0} := fun s ↦ by
    rw [← show F.member s = (v s).base from congrFun hF s]
    exact iUnion_eq_const fun β : Fin 1 ↦ by rw [Subsingleton.elim β 0]; rfl
  have h0 : ∀ p ∈ F.part 0, p.1.1 = 0 := fun p hp ↦
    hv.fst_eq_zero p.2 p.1 ((hu p.2).symm ▸ hp)
  obtain ⟨N, hN⟩ := F.isFamily 0
  refine ⟨_, (isParamFamilyIn_zero hN h0).isFibrewiseSubmanifold, fun s ↦ Set.ext fun e ↦
    ⟨?_, fun he ↦ ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [hu]
    change paramIncl (P := P) 0 (x, s) ∈ F.part 0 at hx
    rwa [paramIncl_eq] at hx
  · rw [hu] at he
    have he0 : e.1 = 0 := h0 (e, s) he
    have h : inclLinear (k + n) 0 (finZeroElim, e.2) = e :=
      Prod.ext (funext fun j ↦ by simp [inclLinear, he0]) rfl
    refine ⟨(finZeroElim, e.2), ?_, h⟩
    change paramIncl (P := P) 0 ((finZeroElim, e.2), s) ∈ F.part 0
    rw [paramIncl_eq]
    change (inclLinear (k + n) 0 (finZeroElim, e.2), s) ∈ F.part 0
    rw [h]
    exact he

/-- **An open condition is open in continuous families**: it holds on open sets of their
points. -/
theorem MarkCondition.IsOpenCondition.isOpen_setOf_good (hG : G.IsOpenCondition)
    {v : P → TangMember (markProj π V) K} (hv : IsTangFamily v) :
    IsOpen {p : totalSet (fun s ↦ (v s).base) | ∀ z, (v p.1.2).label p.1.1 = some z →
      G.Good (v p.1.2).base.union p.1.1 z.1.1.2} := by
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  obtain ⟨S, hS, hSv⟩ := exists_fibrewiseSubmanifold hv
  have hproj : ∀ p : totalSet (fun s ↦ (v s).base),
      (projLinear (k + n) 0 p.1.1, p.1.2) ∈ S ∧
        inclLinear (k + n) 0 (projLinear (k + n) 0 p.1.1) = p.1.1 := fun p ↦ by
    obtain ⟨x, hx, hxe⟩ := (hSv p.1.2).ge p.2
    rw [← hxe, projLinear_inclLinear]
    exact ⟨hx, rfl⟩
  let i : S → totalSet (fun s ↦ (v s).base) := fun q ↦
    ⟨(inclLinear (k + n) 0 q.1.1, q.1.2), (hSv q.1.2).le ⟨_, q.2, rfl⟩⟩
  have hi : Continuous i := (((inclLinear (k + n) 0).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  let g : totalSet (fun s ↦ (v s).base) → S := fun p ↦ ⟨_, (hproj p).1⟩
  have hg : Continuous g := (((projLinear (k + n) 0).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  convert (hG P S hS (fun q ↦ (w (i q)).1.1.2) (continuous_snd.comp (continuous_fst.comp
    (continuous_subtype_val.comp (hw.comp hi))))).preimage hg using 1
  ext p
  have hp : i (g p) = p := Subtype.ext (Prod.ext (hproj p).2 rfl)
  change _ ↔ G.Good _ _ (w (i (g p))).1.1.2
  rw [hp, show (g p).1.2 = p.1.2 from rfl, hSv,
    show (g p).1.1 = projLinear (k + n) 0 p.1.1 from rfl, (hproj p).2]
  exact ⟨fun h ↦ h _ (hwv p).1, fun h z hz ↦ Option.some_injective _ ((hwv p).1.symm.trans hz) ▸ h⟩

/-- In a family one of several conditions which cover a condition holds wherever it does. -/
theorem MarkCondition.IsCoveredBy.exists_good {ι : Type*} {Gs : ι → MarkCondition k n V}
    (h : G.IsCoveredBy Gs) {v : P → TangMember (markProj π V) K} (hv : IsTangFamily v) {s : P}
    {e : Canon.Bordism.Ambient (k + n)} {z : Labels.PathSpace (markProj π V)}
    (hz : (v s).label e = some z) (hgood : G.Good (v s).base.union e z.1.1.2) :
    ∃ a, (Gs a).Good (v s).base.union e z.1.1.2 := by
  obtain ⟨S, hS, hSv⟩ := exists_fibrewiseSubmanifold hv
  obtain ⟨x, hx, rfl⟩ := (hSv s).ge (hv.mem_union hz)
  rw [← hSv s] at hgood ⊢
  exact h P S hS ⟨(x, s), hx⟩ _ hgood

end TangleGeneral.Continuous
