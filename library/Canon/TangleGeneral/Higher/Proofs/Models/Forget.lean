import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.TangleGeneral.Labels.Proofs.Framed
import Canon.TangleGeneral.Higher.Proofs.Models
import Canon.TangleGeneral.Local.Proofs.Closure
import Mathlib.Topology.Homotopy.Contractible

/-!
# Forgetting the values of marked tangles

When the values of marks form a contractible space, forgetting them is a weak equivalence at
every level, over every subdiagram of the tangles without values.

## Main definitions

* `TangleGeneral.Continuous.forgetValue π V`: forgetting the values.
* `TangleGeneral.Continuous.forgetMarks k n V`: forgetting the values over the base plane, to the
  framed tangles.

## Main results

* `TangleGeneral.Continuous.isWeakEquivalence_fromPreimage_forgetValue`: over every subcomplex.
* `TangleGeneral.Continuous.isWeakEquivalence_forgetValueOn`: over every subdiagram.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex Labelled pathStart pathMap baseMap pathHomotopy)
open TangleGeneral.Local (Sub IsLocal)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {V : Type} [TopologicalSpace V]

variable (π V) in
/-- Forgetting the values. -/
abbrev forgetValue : markedTangles π V ⟶ Labelled (r := 0) (pathStart π) :=
  Labelled.map (pathMap (π := markProj π V) (π' := π) ContinuousMap.fst fun _ ↦ rfl) fun _ ↦ rfl

variable (π) in
/-- Giving every point one value. -/
abbrev insertValue (v₀ : V) : Labelled (r := 0) (pathStart π) ⟶ markedTangles π V :=
  Labelled.map (pathMap (π' := markProj π V)
    ((ContinuousMap.id X).prodMk (ContinuousMap.const X v₀)) fun _ ↦ rfl) fun _ ↦ rfl

/-- Forgetting undoes giving a value. -/
theorem insertValue_forgetValue (v₀ : V) : insertValue π v₀ ≫ forgetValue π V = 𝟙 _ := by
  ext K L a
  exact LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl

/-- Forgetting the values over a subdiagram. -/
def forgetValueOn (S : Sub (Labelled (r := 0) (pathStart π))) :
    (Sub.preimage (forgetValue π V) S).toDiagram ⟶ S.toDiagram :=
  Sub.lift ((Sub.preimage (forgetValue π V) S).ι ≫ forgetValue π V) S fun z ↦ z.2

/-- **Forgetting values in a contractible space** is a weak equivalence over every subcomplex
of a level of the tangles without values. -/
theorem isWeakEquivalence_fromPreimage_forgetValue [ContractibleSpace V]
    {K : (Fin (k + n) → SimplexCategory)ᵒᵖ}
    (T : SSet.Subcomplex ((Labelled (r := 0) (pathStart π)).obj K)) :
    HigherCat.IsWeakEquivalence (T.fromPreimage ((forgetValue π V).app K)) := by
  obtain ⟨v₀, ⟨c⟩⟩ := id_nullhomotopic V
  let H : C(I × Labels.PathSpace (markProj π V), Labels.PathSpace (markProj π V)) :=
    pathHomotopy (π := markProj π V) (π' := markProj π V)
      ((ContinuousMap.fst.comp ContinuousMap.snd).prodMk (c.symm.toContinuousMap.comp
        (ContinuousMap.fst.prodMk (ContinuousMap.snd.comp ContinuousMap.snd) :
          C(I × X × V, I × V))))
      fun _ _ ↦ rfl
  have hH : ∀ u z, pathStart (markProj π V) (H (u, z)) = pathStart (markProj π V) z :=
    fun _ _ ↦ rfl
  let P := T.preimage ((forgetValue π V).app K)
  let g : (T : SSet.{0}) ⟶ P := SSet.Subcomplex.lift (T.ι ≫ (insertValue π v₀).app K) (by
    rintro L _ ⟨x, rfl⟩
    show ((forgetValue π V).app K).app L (((insertValue π v₀).app K).app L x.1) ∈ T.obj L
    have e := congrArg (fun F ↦ (F.app K).app L x.1) (insertValue_forgetValue (π := π) v₀)
    exact Eq.mpr (congrArg (· ∈ T.obj L) e) x.2)
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ g ?_
    (congrArg HigherCat.HomotopyClass.mk (?_ :
      g ≫ T.fromPreimage ((forgetValue π V).app K) = 𝟙 _))
  swap
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    exact congrArg (fun F ↦ (F.app K).app L x.1) (insertValue_forgetValue (π := π) v₀)
  let h : (P : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ P :=
    { app := fun L ↦ TypeCat.ofHom fun p ↦
        ⟨LabelledSimplex.move H hH (Labelled.param p.2) p.1.1, by
          show ((forgetValue π V).app K).app L
            (LabelledSimplex.move H hH (Labelled.param p.2) p.1.1) ∈ T.obj L
          have e : ((forgetValue π V).app K).app L
              (LabelledSimplex.move H hH (Labelled.param p.2) p.1.1) =
              ((forgetValue π V).app K).app L p.1.1 :=
            LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl
          rw [e]
          exact p.1.2⟩
      naturality := fun L L' f ↦ by
        ext p : 3
        refine Subtype.ext (LabelledSimplex.ext_label rfl fun q _ _ ↦ congrArg H (Prod.ext ?_ rfl))
        exact congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one)
          (ExtSimplex.affine_map f.unop.toOrderHom
            (fun j ↦ (((SSet.stdSimplex.objEquiv p.2).toOrderHom j : ℕ) : ℝ)) q.2).symm }
  refine HigherCat.HomotopyClass.mk_eq_of_homotopy
    (⟨{ h := h
        h₀ := ?_
        h₁ := ?_
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }⟩ : Nonempty (SSet.Homotopy _ _)).some
  · ext L z
    refine Subtype.ext (LabelledSimplex.ext_label rfl fun q hq _ ↦ ?_)
    refine (congrArg (fun u ↦ H (u, z.1.label ⟨q, hq⟩))
      (?_ : Labelled.param ((SSet.ι₀.app L z).2 : (Δ[1] : SSet.{0}).obj L) q.2 = 0)).trans ?_
    · change Set.projIcc (0 : ℝ) 1 zero_le_one
        (ExtSimplex.affine (fun _ ↦ ((0 : ℕ) : ℝ)) q.2) = 0
      simp only [Nat.cast_zero, ExtSimplex.affine_zero, Set.projIcc_left]
      rfl
    · exact Subtype.ext (Prod.ext (Prod.ext rfl (c.symm.apply_zero _)) rfl)
  · ext L z
    refine Subtype.ext (LabelledSimplex.ext_label rfl fun q hq _ ↦ ?_)
    refine (congrArg (fun u ↦ H (u, z.1.label ⟨q, hq⟩))
      (?_ : Labelled.param ((SSet.ι₁.app L z).2 : (Δ[1] : SSet.{0}).obj L) q.2 = 1)).trans ?_
    · change Set.projIcc (0 : ℝ) 1 zero_le_one
        (ExtSimplex.affine (fun _ ↦ ((1 : ℕ) : ℝ)) q.2) = 1
      simp only [Nat.cast_one, ExtSimplex.affine_one, Set.projIcc_right]
      rfl
    · exact Subtype.ext (Prod.ext (Prod.ext rfl (c.symm.apply_one _)) rfl)

/-- Forgetting values in a contractible space is a weak equivalence on each level over every
subdiagram. -/
theorem isWeakEquivalence_forgetValueOn [ContractibleSpace V]
    (S : Sub (Labelled (r := 0) (pathStart π)))
    (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((forgetValueOn (V := V) S).app K) :=
  isWeakEquivalence_fromPreimage_forgetValue (S.set K)

variable (k n V) in
/-- **Forgetting the values over the base plane**, to the framed tangles. -/
def forgetMarks : markedTangles (baseMap 0 k n) V ⟶ Tang 0 k n :=
  forgetValue (baseMap 0 k n) V ≫ Labels.toTang 0 k n

end TangleGeneral.Continuous
