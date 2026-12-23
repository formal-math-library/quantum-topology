import Canon.TangleGeneral.Continuous.Proofs.Simplex
import Canon.TangleGeneral.Labels.Proofs.Exhaustion.CoverModel
import Canon.TangleGeneral.Labels.Proofs.PathLabelSub

/-!
# Exhaustion of the labels of tangles

The simplices of tangles labelled by paths over a space are its smooth families of labelled
members, and their labels lie over a set exactly when those of the members do.  So for a directed
open cover of the space the tangles with labels over one of its members include into all by a weak
equivalence in each space, and locally.

## Main results

* `TangleGeneral.Labels.forall_label_simplexMembers_iff`: where the labels of a simplex lie.
* `TangleGeneral.Labels.isWeakEquivalence_iUnion_labelSub`: exhaustion in each space.
* `TangleGeneral.Labels.isLocal_iUnion_labelSub`: exhaustion.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Local (Sub)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {k n : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Plane k n))

/-- The labels of the family of a simplex lie over a set exactly when those of the simplex do. -/
theorem forall_label_simplexMembers_iff {K : Fin (k + n) → ℕ} {l : ℕ}
    (σ : LabelledSimplex (r := 0) (pathStart π) K l) (S : Set X) :
    (∀ s e z, (simplexMembers σ s).label e = some z → z.1.1 ∈ S) ↔
      ∀ q, (σ.label q).1.1 ∈ S := by
  refine ⟨fun h q ↦ ?_, fun h s e z hz ↦ ?_⟩
  · have hq : ofEuclid (k + n) q.1.1 ∈ (simplexMembers σ q.1.2).base.union :=
      mem_union_stableTuple.2 ⟨funext fun j ↦ by simp [ofEuclid, inclLinear],
        by rw [toEuclid_ofEuclid]; exact q.2⟩
    have h' := h _ _ _ (label_simplexMembers_of_mem σ hq)
    rwa [σ.label_congr (q := ⟨(toEuclid (k + n) (ofEuclid (k + n) q.1.1), q.1.2),
      (mem_union_stableTuple.1 hq).2⟩) (q' := q) (Prod.ext (toEuclid_ofEuclid q.1.1) rfl)] at h'
  · by_cases he : e ∈ (simplexMembers σ s).base.union
    · obtain rfl := Option.some_injective _ ((label_simplexMembers_of_mem σ he).symm.trans hz)
      exact h _
    · exact absurd (hz.symm.trans (label_simplexMembers_of_notMem σ he)) (Option.some_ne_none z)

variable {ι : Type*} [Nonempty ι] {U : ι → Set X} (hU : ∀ j, IsOpen (U j))
  (hdir : Directed (· ⊆ ·) U) (hcov : ⋃ j, U j = univ)

include hU hdir hcov in
/-- **Exhaustion in each space.** For a directed open cover of the space under the labels the
tangles with labels over one of its members include into all by a weak equivalence. -/
theorem isWeakEquivalence_iUnion_labelSub (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence
      ((Sub.iUnion fun j ↦ labelSub (pathStart π) (pathLabels π (U j))).ι.app d) := by
  let K := fun i ↦ (d.unop i).len
  let V := Sub.iUnion fun j ↦ labelSub (pathStart π) (pathLabels π (U j))
  let a : (Labelled (r := 0) (e := k) (n := n) (pathStart π)).obj d ⟶ (tangModel π K).smooth :=
    { app := fun L ↦ ↾fun σ ↦ ⟨simplexMembers σ, isTangFamily_simplexMembers σ,
        stableTuple σ.toPBordSimplex, rfl⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        Subtype.ext (simplexMembers_spatial f.unop.toOrderHom σ) }
  have : IsIso a := by
    have : ∀ L, IsIso (a.app L) := fun L ↦ (isIso_iff_bijective _).2
      ⟨fun σ τ h ↦ simplexMembers_injective (congrArg Subtype.val h), fun v ↦
        (exists_simplexMembers_eq v.2.1 v.2.2).imp fun σ hσ ↦ Subtype.ext hσ⟩
    exact NatIso.isIso_of_isIso_app a
  let a' : V.toDiagram.obj d ⟶ (coverSmooth π U K : SSet.{0}) :=
    SSet.Subcomplex.lift (V.ι.app d ≫ a) (by
      rintro L _ ⟨σ, rfl⟩
      exact σ.2.imp fun j hj ↦ (forall_label_simplexMembers_iff π σ.1 (U j)).2 hj)
  have : IsIso a' := by
    have : ∀ L, IsIso (a'.app L) := fun L ↦ (isIso_iff_bijective _).2
      ⟨fun σ τ h ↦ Subtype.ext (simplexMembers_injective
        (congrArg Subtype.val (congrArg Subtype.val h :))), fun v ↦ by
        obtain ⟨σ, hσ⟩ := exists_simplexMembers_eq v.1.2.1 v.1.2.2
        refine ⟨⟨σ, v.2.imp fun j hj ↦
          (forall_label_simplexMembers_iff π σ (U j)).1 fun s ↦ ?_⟩,
            Subtype.ext (Subtype.ext hσ)⟩
        rw [hσ]
        exact hj s⟩
    exact NatIso.isIso_of_isIso_app a'
  have h : Canon.IsWeakEquivalence (V.ι.app d ≫ a) :=
    show Canon.IsWeakEquivalence (a' ≫ (coverSmooth π U K).ι) from
      (Canon.IsWeakEquivalence.of_isIso a').comp
        (isWeakEquivalence_coverSmooth π U hdir hU hcov d)
  exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso a)).1 h

include hU hdir hcov in
/-- **Exhaustion.** For a directed open cover of the space under the labels the tangles with
labels over one of its members include locally in all. -/
theorem isLocal_iUnion_labelSub :
    Local.IsLocal (Sub.iUnion fun j ↦ labelSub (pathStart π) (pathLabels π (U j))).ι :=
  Local.isLocal_of_levelwise (isWeakEquivalence_iUnion_labelSub π hU hdir hcov)

end TangleGeneral.Labels
