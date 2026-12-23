import Canon.TangleGeneral.Higher.Proofs.Classes.AttachedPoint
import Canon.TangleGeneral.Higher.Proofs.Members.Basis

/-!
# Marks of members in another basis

A condition on marks reads the points of a family and their marks, not the turns.  So the tangle
of a member with a constant mark meets one as soon as at every parameter it has, in some basis,
the points of a member which does.

## Main results

* `TangleGeneral.Higher.Member.mem_carrier_iff_basis`: the points in another basis.
* `TangleGeneral.Higher.Member.tangle_constMark_mem_of_bases`: conditions from one parameter at a
  time.
-/

open CategoryTheory Opposite HigherBord HigherTangle Function
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex baseMap pathStart)

noncomputable section

namespace TangleGeneral.Higher.Member

variable {k n l : ℕ}

/-- The points of a member over a parameter at which it is another one in another basis. -/
theorem mem_carrier_iff_basis {M M' : Member k n l}
    {A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {s : ExtSimplex l} (hA : Surjective A)
    (h : ∀ τ, M.sheet.path (A τ, s.1) = M'.sheet.path (τ, s.1))
    {kk : Fin (k + (n + 1)) → ℕ} {I : ∀ i, IntSimplex (kk i) l}
    {x : Total 0 (k + (n + 1)) l} (hx : x.2.2 = s) :
    x ∈ M.sheet.carrier I ↔ x ∈ M'.sheet.carrier I := by
  subst hx
  rw [Sheet.mem_carrier_iff, Sheet.mem_carrier_iff]
  refine and_congr_right fun _ ↦ hA.exists.trans (exists_congr fun τ ↦ ?_)
  rw [h]

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {M : Member k n L.unop.len} {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}
  {V : Type} [TopologicalSpace V]

/-- **A condition on a tangle with a constant mark, from one parameter at a time.** -/
theorem tangle_constMark_mem_of_bases (hI : M.sheet.IsPlaced I) (v : V)
    {G : MarkCondition k (n + 1) V}
    (hM : ∀ s : ExtSimplex L.unop.len, ∃ (M' : Member k n L.unop.len)
      (A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (hI' : M'.sheet.IsPlaced I), Surjective A ∧
        (∀ τ, M.sheet.path (A τ, s.1) = M'.sheet.path (τ, s.1)) ∧
        (markedSub G (baseMap 0 k (n + 1))).Mem
          (((constMark k (n + 1) v).app d).app L (M'.sheet.tangle hI'))) :
    (markedSub G (baseMap 0 k (n + 1))).Mem
      (((constMark k (n + 1) v).app d).app L (M.sheet.tangle hI)) := by
  intro s e z hz
  obtain ⟨M', A, hI', hA, h, hM'⟩ := hM s
  let σ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
    ((constMark k (n + 1) v).app d).app L (M.sheet.tangle hI)
  let σ' : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
    ((constMark k (n + 1) v).app d).app L (M'.sheet.tangle hI')
  have hu : (simplexMembers σ s).base.union = (simplexMembers σ' s).base.union := by
    ext q
    refine mem_union_stableTuple.trans (Iff.trans ?_ mem_union_stableTuple.symm)
    exact and_congr_right fun _ ↦ mem_carrier_iff_basis (s := s) hA h rfl
  have he := (isTangFamily_simplexMembers σ).mem_union hz
  have he' : e ∈ (simplexMembers σ' s).base.union := hu ▸ he
  have hz' := label_simplexMembers_of_mem σ' he'
  have hv : z.1.1.2 = v := by
    rw [label_simplexMembers_of_mem σ he] at hz
    rw [← Option.some_injective _ hz]
    rfl
  have hgood := hM' s e _ hz'
  rw [hv]
  show G.Good (simplexMembers σ s).base.union e v
  rw [hu]
  exact hgood

end TangleGeneral.Higher.Member
