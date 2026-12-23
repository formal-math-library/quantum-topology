import Canon.TangleGeneral.Excision.Proofs.CutExhaustion
import Canon.TangleGeneral.Labels.Proofs.LabelModel

/-!
# Exhaustion of the labels by open sets

A family of labelled tangles over a simplex, trimmed by half, has compact closure inside the
family, so its labels lie in one member of a directed open cover of the label space.  Since
trimming keeps the labels, the families with labels in one member include into all by a weak
equivalence in each space.

## Main results

* `TangleGeneral.Labels.exists_mem_memberLabelSub_halve`: the labels of halved families.
* `TangleGeneral.Labels.isWeakEquivalence_iUnion_memberLabelSub`: exhaustion in each space.
-/

open CategoryTheory Simplicial Opposite Set Canon HigherBord
open TangleGeneral.Continuous TangleGeneral.Excision
open CobordismLow.Tower (halfScale)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {k n : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Plane k n))

/-- Trimming keeps the families with labels over a set. -/
theorem isTrimClosed_memberLabelSub (S : Set X) :
    (labelModel π).trimming.IsTrimClosed (memberLabelSub π S) := fun {K _} r {x} h s e z hz ↦ by
  refine h s e z ?_
  let lo := trimLo (r.1 s) (x.1 s).base.lo (x.1 s).base.hi
  let hi := trimHi (r.1 s) (x.1 s).base.lo (x.1 s).base.hi
  have hz' : (regridLabels lo hi (x.1 s)).label e = some z := hz
  by_cases hin : e ∈ timesInside lo hi
  · exact (label_regridLabels_of_mem _ hin).symm.trans hz'
  · exact absurd (hz'.symm.trans (label_regridLabels_of_notMem _ hin)) (Option.some_ne_none z)

variable {ι : Type*} [Nonempty ι] {U : ι → Set X}

/-- **Compactness of halved labels.** The labels of a halved family lie in one member of a
directed open cover. -/
theorem exists_mem_memberLabelSub_halve (hU : ∀ j, IsOpen (U j)) (hdir : Directed (· ⊆ ·) U)
    (hcov : ⋃ j, U j = univ) {K : (Fin (k + n) → SimplexCategory)ᵒᵖ} {l : ℕ}
    (x : ((labelModel π).diagram.obj K) _⦋l⦌) :
    ∃ j, (memberLabelSub π (U j)).Mem ((labelModel π).trimming.trim (halfScale l) x) := by
  obtain ⟨w, hw, hwv⟩ := x.2.exists_label
  obtain ⟨j, hj⟩ := CutModel.exists_forall_halved_mem (l := l) x
    (O := fun j ↦ (fun p ↦ (w p).1.1) ⁻¹' U j)
    (fun j ↦ (hU j).preimage (continuous_fst.comp (continuous_subtype_val.comp hw)))
    (fun i j ↦ (hdir i j).imp fun _ h ↦ ⟨preimage_mono h.1, preimage_mono h.2⟩)
    fun _ ↦ iUnion_eq_univ_iff.1 hcov _
  refine ⟨j, fun s e z hz ↦ ?_⟩
  have he : e ∈ (((labelModel π).trimming.trim (halfScale l) x).1 s).base.union := by
    by_contra h
    exact Option.some_ne_none z (hz.symm.trans
      (((labelModel π).trimming.trim (halfScale l) x).2.label_eq_none s e h))
  have he' := he
  change e ∈ (regridMember _ _ (x.1 s).base).union at he'
  rw [union_regridMember] at he'
  have hz' : (x.1 s).label e = some z := (label_regridLabels_of_mem _ he'.2).symm.trans hz
  obtain rfl := Option.some_injective _ ((hwv ⟨(e, s), he'.1⟩).1.symm.trans hz')
  exact hj _ he

/-- Over each multi-index the families with labels over one member of a directed open cover
include into all families by a weak equivalence. -/
theorem isWeakEquivalence_iUnion_memberLabelSub (hU : ∀ j, IsOpen (U j))
    (hdir : Directed (· ⊆ ·) U) (hcov : ⋃ j, U j = univ)
    (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence
      ((Local.Sub.iUnion fun j ↦ memberLabelSub π (U j)).ι.app K) :=
  Local.Trimming.isWeakEquivalence_iUnion_ι_of_halve (T := (labelModel π).trimming) _
    (fun j ↦ isTrimClosed_memberLabelSub π (U j))
    (fun x ↦ exists_mem_memberLabelSub_halve π hU hdir hcov x) K

end TangleGeneral.Labels
