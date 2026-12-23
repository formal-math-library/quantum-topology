import Canon.Bordism.Higher.Framed
import Canon.Lemmas.HigherCat.UnderlyingEmLevel
import Canon.Lemmas.Tangle.Higher.BordStabilisation
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The direct limit of the framed tangle categories

The `(∞, k)`-categories of framed `k`-dimensional tangles in `ℝ^m × ℝ^k`, the levels
`(1, …, 1, •)` of their deloopings, form a sequence under stabilisation, and forgetting the
embedding maps its colimit to the framed bordisms.  The colimit of a sequence of simplicial sets
is a homotopy colimit, as weak equivalences are stable under filtered colimits.

## Main definitions

* `HigherTangle.Tang.stabilisationSequence k`: the sequence.
* `HigherTangle.Tang.colimitToBord k`: the map from its colimit to the framed bordisms.
-/

open CategoryTheory Simplicial Opposite Limits

namespace HigherTangle

open HigherBord HigherCat

variable (m k : ℕ)

/-- The levels `(1, …, 1, •)` of the delooped tangles in `ℝ^m × ℝ^k`: their `(∞, k)`-category. -/
noncomputable abbrev underlyingTang : NUpleSimplicialSpace.{0} k :=
  (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).op ⋙ Tang 0 m k

/-- Stabilisation on the underlying `(∞, k)`-categories. -/
noncomputable def underlyingStabilisation : underlyingTang m k ⟶ underlyingTang (m + 1) k :=
  Functor.whiskerLeft _ (Tang.stabilisationDelooped m k) ≫
    eqToHom (congrArg (fun P => Functor.op P ⋙ Tang 0 (m + 1) k)
      (prependIndexFunctor_one_succ m k).symm)

/-- The map to the framed bordisms on the underlying `(∞, k)`-categories. -/
noncomputable def underlyingToBord : underlyingTang m k ⟶ (PBordFrGamma k k).obj (1 : ℕ) :=
  Functor.whiskerLeft _ (Tang.toBord m k) ≫
    eqToHom (prependIndex_comp_underlyingEm (PBordFrGamma k k) m)

/-- The maps to the framed bordisms commute with stabilisation. -/
theorem underlyingStabilisation_comp_underlyingToBord :
    underlyingStabilisation m k ≫ underlyingToBord (m + 1) k = underlyingToBord m k := by
  have key : ∀ (P' : (Fin k → SimplexCategory) ⥤ (Fin (m + 1 + k) → SimplexCategory))
      (e : P' = prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k ⋙ insertIndex m k)
      (h : P'.op ⋙ underlyingEm (m + 1) (PBordFrGamma k k) = (PBordFrGamma k k).obj (1 : ℕ)),
      (Functor.whiskerLeft _ (Tang.stabilisationDelooped m k) ≫
          eqToHom (congrArg (fun P => Functor.op P ⋙ Tang 0 (m + 1) k) e.symm)) ≫
        Functor.whiskerLeft P'.op (Tang.toBord (m + 1) k) ≫ eqToHom h =
      underlyingToBord m k := by
    rintro _ rfl h
    rw [eqToHom_refl, Category.comp_id]
    have h2 := congrArg (Functor.whiskerLeft (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).op)
      (Tang.stabilisation_comp_toBord m k)
    rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp] at h2
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom h) h2).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    ext K : 2
    simp [eqToHom_app]
  exact key _ (prependIndexFunctor_one_succ m k) _

/-- The sequence of the `(∞, k)`-categories of framed `k`-dimensional tangles in `ℝ^m × ℝ^k`,
`m = 0, 1, 2, …`, under stabilisation.

See more: lurie-classification-tft-cobordism-hypothesis p.105
Convention: Tang_{k,k+m} is the levels (1,…,1,•) of its delooping Tang 0 m k, not completed; the disk is the gap between the two intervals of each of those m directions, which by the cut condition no tangle meets, so its tangles are compact there; the maps come from linear inclusions of the first coordinates. -/
noncomputable def Tang.stabilisationSequence : ℕ ⥤ NUpleSimplicialSpace.{0} k :=
  Functor.ofSequence (X := fun m => underlyingTang m k) fun m => underlyingStabilisation m k

/-- The canonical equivalence from the colimit of the sequence of framed tangle categories to the
`(∞, k)`-category of framed bordisms: it forgets the embeddings.

See more: lurie-classification-tft-cobordism-hypothesis p.105
Convention: the map of the source's equivalence, a weak homotopy equivalence at every level; as in the stages, the target is not completed; the colimit is taken level by level in simplicial sets, where for a sequence it is a homotopy colimit. -/
noncomputable def Tang.colimitToBord :
    colimit (Tang.stabilisationSequence k) ⟶ (PBordFrGamma k k).obj (1 : ℕ) :=
  colimit.desc _
    { pt := (PBordFrGamma k k).obj (1 : ℕ)
      ι := NatTrans.ofSequence (F := Tang.stabilisationSequence k)
        (G := (Functor.const ℕ).obj ((PBordFrGamma k k).obj (1 : ℕ)))
        (fun m => underlyingToBord m k) fun m => by
          simp only [Tang.stabilisationSequence, Functor.ofSequence_map_homOfLE_succ,
            Functor.const_obj_map]
          exact (underlyingStabilisation_comp_underlyingToBord m k).trans
            (Category.comp_id _).symm }

end HigherTangle
