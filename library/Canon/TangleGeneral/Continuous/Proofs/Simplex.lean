import Canon.TangleGeneral.Continuous.Proofs.Descent
import Canon.TangleGeneral.Continuous.Proofs.Member
import Canon.TangleGeneral.Labels.Proofs.Labelled

/-!
# Labelled simplices as smooth families of labelled members

A simplex of labelled tangles without further coordinates gives a family of labelled members over
the extended simplex, and the families obtained in this way are those whose members are smooth.
The simplicial structures correspond.

## Main definitions

* `TangleGeneral.Continuous.simplexMembers σ`: the family of a simplex.

## Main results

* `TangleGeneral.Continuous.exists_simplexMembers_eq`: smooth families come from simplices.
* `TangleGeneral.Continuous.simplexMembers_spatial`, `simplexMembers_reindex`.
-/

open Set Canon.Bordism HigherBord HigherTangle
open CobordismLow (totalSet)
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart points)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n l l' : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K' : Fin (k + n) → ℕ}

/-- The points of a member of the tuple of a simplex. -/
theorem mem_union_stableTuple {σ : PBordSimplex 0 n (k + n) K l}
    {e : Canon.Bordism.Ambient (k + n)} {s : ExtSimplex l} :
    e ∈ ((stableTuple σ).toFamily.member s).union ↔
      e.1 = 0 ∧ toEuclid (k + n) e ∈ fibre σ.M s :=
  ParamFamily.mem_union_member.trans mem_total_stableTuple

/-- The labels of a simplex on the total space of its family. -/
def totalLabel (σ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart π) K l) :
    C(totalSet (stableTuple σ.toPBordSimplex).toFamily.member, PathSpace π) :=
  σ.label.comp ⟨fun p ↦ ⟨(toEuclid (k + n) p.1.1, p.1.2), (mem_union_stableTuple.1 p.2).2⟩,
    (((toEuclid (k + n)).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

/-- The family of labelled members of a labelled simplex. -/
def simplexMembers (σ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart π) K l) :
    ExtSimplex l → TangMember π K :=
  withLabel (stableTuple σ.toPBordSimplex).toFamily.member (totalLabel σ)

/-- The label of a point of the family of a simplex. -/
theorem label_simplexMembers_of_mem (σ : LabelledSimplex (r := 0) (pathStart π) K l)
    {s : ExtSimplex l} {e : Canon.Bordism.Ambient (k + n)}
    (h : e ∈ (simplexMembers σ s).base.union) :
    (simplexMembers σ s).label e = some (σ.label ⟨(toEuclid (k + n) e, s),
      (mem_union_stableTuple.1 h).2⟩) :=
  dif_pos h

/-- Off the family of a simplex there are no labels. -/
theorem label_simplexMembers_of_notMem (σ : LabelledSimplex (r := 0) (pathStart π) K l)
    {s : ExtSimplex l} {e : Canon.Bordism.Ambient (k + n)}
    (h : e ∉ (simplexMembers σ s).base.union) : (simplexMembers σ s).label e = none :=
  dif_neg h

/-- The family of a simplex is a family of labelled members. -/
theorem isTangFamily_simplexMembers (σ : LabelledSimplex (r := 0) (pathStart π) K l) :
    IsTangFamily (simplexMembers σ) := by
  refine isTangFamily_withLabel ⟨_, rfl⟩ (fun s e he ↦ (mem_union_stableTuple.1 he).1)
    (totalLabel σ).continuous fun p ↦ ?_
  refine (σ.toSubmodule_label _).trans ?_
  rw [← ParamFamily.paramTangent_total_eq_span]
  exact gaussPlane_fibre_eq σ.toPBordSimplex (ParamFamily.mem_union_member.1 p.2)

/-- A simplex is determined by its family. -/
theorem simplexMembers_injective :
    Function.Injective (simplexMembers (π := π) (K := K) (l := l)) := fun σ σ' h ↦ by
  have hb : (stableTuple σ.toPBordSimplex).toFamily.member =
      (stableTuple σ'.toPBordSimplex).toFamily.member :=
    funext fun s ↦ congrArg TangMember.base (congrFun h s)
  have hσ := stableTuple_injective
    (StablePBordTuple.toFamily_injective (ParamFamily.member_injective hb))
  refine LabelledSimplex.ext_label hσ fun q hq hq' ↦ ?_
  have hmem : ∀ τ : LabelledSimplex (r := 0) (pathStart π) K l, q.1 ∈ fibre τ.M q.2 →
      ofEuclid (k + n) q.1 ∈ (simplexMembers τ q.2).base.union := fun τ hτ ↦
    mem_union_stableTuple.2 ⟨funext fun j ↦ by simp [ofEuclid, inclLinear],
      by rwa [toEuclid_ofEuclid]⟩
  have h' := congrArg (fun μ : TangMember π K ↦ μ.label (ofEuclid (k + n) q.1)) (congrFun h q.2)
  simp only [label_simplexMembers_of_mem σ (hmem σ hq),
    label_simplexMembers_of_mem σ' (hmem σ' hq'), Option.some.injEq] at h'
  have hpt : (toEuclid (k + n) (ofEuclid (k + n) q.1), q.2) = q :=
    Prod.ext (toEuclid_ofEuclid q.1) rfl
  exact (σ.label_congr (q := ⟨q, hq⟩) (q' := ⟨_, _⟩) hpt.symm).trans
    (h'.trans (σ'.label_congr (q := ⟨_, _⟩) (q' := ⟨q, hq'⟩) hpt))

/-- A family of labelled members with smooth members comes from a simplex. -/
theorem exists_simplexMembers_eq {v : ExtSimplex l → TangMember π K} (hv : IsTangFamily v)
    (hp : ∃ p : StablePBordTuple n (k + n) 1 K l, p.toFamily.member = fun s ↦ (v s).base) :
    ∃ σ : LabelledSimplex (r := 0) (pathStart π) K l, simplexMembers σ = v := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  obtain ⟨τ, hτ, -⟩ := existsUnique_stableTuple_eq p fun x hx ↦ by
    refine hv.fst_eq_zero x.2.2 (x.1, x.2.1) ?_
    rw [← congrFun hp x.2.2]
    exact mem_iUnion.2 ⟨0, hx⟩
  subst hτ
  have hmem : ∀ q : points τ.M, ofEuclid (k + n) q.1.1 ∈ (v q.1.2).base.union := fun q ↦ by
    rw [← congrFun hp q.1.2]
    exact mem_union_stableTuple.2
      ⟨funext fun j ↦ by simp [ofEuclid, inclLinear], by rw [toEuclid_ofEuclid]; exact q.2⟩
  let lab : C(points τ.M, PathSpace π) :=
    ⟨fun q ↦ w ⟨(ofEuclid (k + n) q.1.1, q.1.2), hmem q⟩,
      hw.comp ((((ofEuclid (k + n)).continuous.comp (continuous_fst.comp
        continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _)⟩
  have hlab : ∀ q, (pathStart π (lab q)).toSubmodule =
      (StableFraming.self _).gaussPlane (fibre τ.M q.1.2) q.1.1 := fun q ↦ by
    have hu : (v q.1.2).base.union = ((stableTuple τ).toFamily.member q.1.2).union :=
      congrArg FamilyMember.union (congrFun hp q.1.2).symm
    have hq : (ofEuclid (k + n) q.1.1, q.1.2) ∈ (stableTuple τ).toFamily.total :=
      ParamFamily.mem_union_member.1 (hu.subset (hmem q))
    have hG := gaussPlane_fibre_eq τ hq
    rw [toEuclid_ofEuclid, ParamFamily.paramTangent_total_eq_span, ← hu] at hG
    exact (hwv ⟨(ofEuclid (k + n) q.1.1, q.1.2), hmem q⟩).2.trans hG.symm
  let σ : LabelledSimplex (r := 0) (pathStart π) K l :=
    ⟨τ, fun s x hx ↦ exists_isLocalEquationAt_fibre τ hx, lab, hlab⟩
  refine ⟨σ, funext fun s ↦ ?_⟩
  refine TangMember.ext (congrFun hp s) (funext fun e ↦ ?_)
  by_cases he : e ∈ (simplexMembers σ s).base.union
  · have he' : e ∈ (v s).base.union := congrFun hp s ▸ he
    rw [label_simplexMembers_of_mem σ he, (hwv ⟨(e, s), he'⟩).1]
    have hpt : (ofEuclid (k + n) (toEuclid (k + n) e), s) = (e, s) :=
      Prod.ext (ofEuclid_toEuclid (mem_union_stableTuple.1 he).1) rfl
    change some (w ⟨(ofEuclid (k + n) (toEuclid (k + n) e), s), _⟩) = some (w ⟨(e, s), he'⟩)
    simp only [hpt]
  · rw [label_simplexMembers_of_notMem σ he,
      hv.label_eq_none s e fun h ↦ he ((congrArg FamilyMember.union (congrFun hp s)).symm ▸ h)]

/-- The family of a pulled back simplex is pulled back. -/
theorem simplexMembers_spatial (f : Fin (l' + 1) → Fin (l + 1))
    (σ : LabelledSimplex (r := 0) (pathStart π) K l) :
    simplexMembers (σ.spatial f) = simplexMembers σ ∘ ExtSimplex.map f := by
  funext s
  have hb : (simplexMembers (σ.spatial f) s).base = (simplexMembers σ (ExtSimplex.map f s)).base :=
    congrArg (fun p : StablePBordTuple n (k + n) 1 K l' ↦ p.toFamily.member s)
      (stableTuple_spatial f σ.toPBordSimplex)
  refine TangMember.ext hb (funext fun e ↦ ?_)
  change _ = (simplexMembers σ (ExtSimplex.map f s)).label e
  by_cases he : e ∈ (simplexMembers (σ.spatial f) s).base.union
  · rw [label_simplexMembers_of_mem _ he, label_simplexMembers_of_mem σ (hb ▸ he)]
    rfl
  · rw [label_simplexMembers_of_notMem _ he, label_simplexMembers_of_notMem σ (hb ▸ he)]

/-- The family of a selection of intervals is the selection. -/
theorem simplexMembers_reindex (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (σ : LabelledSimplex (r := 0) (pathStart π) K l) :
    simplexMembers (σ.reindex g) = fun s ↦ (simplexMembers σ s).restrict g := by
  funext s
  have hb : (simplexMembers (σ.reindex g) s).base = selectMember g (simplexMembers σ s).base := by
    refine (congrArg (fun p : StablePBordTuple n (k + n) 1 K' l ↦ p.toFamily.member s)
      (stableTuple_reindex g σ.toPBordSimplex)).trans ?_
    exact FamilyMember.ext rfl rfl rfl
  refine TangMember.ext hb (funext fun e ↦ ?_)
  by_cases he : e ∈ (simplexMembers (σ.reindex g) s).base.union
  · have he' := mem_union_selectMember.1 (hb ▸ he)
    rw [label_simplexMembers_of_mem _ he, TangMember.label_restrict_of_mem g _ he'.2,
      label_simplexMembers_of_mem σ he'.1]
    rfl
  · rw [label_simplexMembers_of_notMem _ he]
    by_cases ht : e ∈ selectedTimes g (simplexMembers σ s).base
    · rw [TangMember.label_restrict_of_mem g _ ht,
        label_simplexMembers_of_notMem σ fun h ↦ he (hb.symm ▸ mem_union_selectMember.2 ⟨h, ht⟩)]
    · rw [TangMember.label_restrict_of_notMem g _ ht]

end TangleGeneral.Continuous
