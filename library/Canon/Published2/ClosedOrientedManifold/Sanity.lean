/-
Tests for the empty manifold and the disjoint union of closed oriented manifolds.
-/
import Canon.Bordism.Witnesses.SignedCount
import Canon.Bordism.Witnesses.SignedCountInvariant
import Canon.Geometry.Manifold.SmoothDisjointUnion
import Canon.Lemmas.Bordism.BordismGroup
import Canon.Lemmas.Bordism.Category
import Canon.Published2.ClosedOrientedManifold

/-!
# Tests for the empty manifold and the disjoint union

The empty manifold has no point, every closed oriented manifold without a point is diffeomorphic
to it, and its class is the zero of the oriented bordism group.  The disjoint union is
characterised as an oriented manifold by the inclusions of its two parts, and its class is the sum
of the classes.  In dimension zero both are computed on points with signs.
-/

namespace Published2.ClosedOrientedManifold.Sanity

open BordismB

open scoped Manifold ContDiff

variable {d : ℕ}

/-! ### The empty manifold -/

/-- Value. The empty manifold has no point. -/
theorem isEmpty_empty (d : ℕ) : IsEmpty (empty d).carrier :=
  inferInstanceAs (IsEmpty Empty)

/-- Property. A closed oriented manifold is diffeomorphic to the empty one, by a diffeomorphism
that preserves orientation, exactly when it has no point. -/
theorem exists_diffeomorph_empty_iff (M : BordismB.ClosedOrientedManifold d) :
    (∃ f : M.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ (empty d).carrier,
      M.orientation.Preserves (empty d).orientation f) ↔ IsEmpty M.carrier := by
  have := isEmpty_empty d
  refine ⟨fun ⟨f, _⟩ => f.toEquiv.isEmpty, fun h => ?_⟩
  exact ⟨⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
    fun x => isEmptyElim x⟩

/-- Property. The class of the empty manifold is the zero of the oriented bordism group. -/
theorem mk_empty (d : ℕ) : BordismGroup.mk (empty d) = 0 :=
  BordismGroup.mk_empty d

/-- Link. The empty manifold is the unit object of the oriented bordism category. -/
theorem empty_eq_tensorUnit (d : ℕ) :
    empty d = CategoryTheory.MonoidalCategoryStruct.tensorUnit (BordismB.ClosedOrientedManifold d) :=
  rfl

/-! ### The disjoint union -/

/-- Link. With its two inclusions it is the disjoint union of the two smooth manifolds. -/
theorem isDisjointUnion (M N : BordismB.ClosedOrientedManifold d) :
    Manifold.IsDisjointUnion (I := 𝓡 d) (Sum.inl : M.carrier → (disjointUnion M N).carrier)
      (Sum.inr : N.carrier → (disjointUnion M N).carrier) :=
  ⟨Diffeomorph.refl _ _ _, Sum.elim_inl_inr.symm⟩

/-- Property. The two inclusions are open embeddings whose images are complementary: each part is
open and closed, and together they are everything. -/
theorem isOpenEmbedding_inl_inr (M N : BordismB.ClosedOrientedManifold d) :
    Topology.IsOpenEmbedding (Sum.inl : M.carrier → (disjointUnion M N).carrier) ∧
      Topology.IsOpenEmbedding (Sum.inr : N.carrier → (disjointUnion M N).carrier) ∧
        IsCompl (Set.range (Sum.inl : M.carrier → (disjointUnion M N).carrier))
          (Set.range (Sum.inr : N.carrier → (disjointUnion M N).carrier)) :=
  ⟨Topology.IsOpenEmbedding.inl, Topology.IsOpenEmbedding.inr, Set.isCompl_range_inl_range_inr⟩

/-- Property. The universal property of the disjoint union: a map out of it is smooth exactly when
its restrictions to the two parts are, and preserves orientation exactly when they do. -/
theorem smooth_and_preserves_iff {M N P : BordismB.ClosedOrientedManifold d}
    (f : (disjointUnion M N).carrier → P.carrier) :
    (ContMDiff (𝓡 d) (𝓡 d) ∞ f ↔
      ContMDiff (𝓡 d) (𝓡 d) ∞ (fun x : M.carrier => f (Sum.inl x)) ∧
        ContMDiff (𝓡 d) (𝓡 d) ∞ (fun y : N.carrier => f (Sum.inr y))) ∧
      ((disjointUnion M N).orientation.Preserves P.orientation f ↔
        M.orientation.Preserves P.orientation (fun x : M.carrier => f (Sum.inl x)) ∧
          N.orientation.Preserves P.orientation (fun y : N.carrier => f (Sum.inr y))) := by
  refine ⟨⟨fun h => ⟨h.comp ContMDiff.inl, h.comp ContMDiff.inr⟩, fun h => ?_⟩,
    Manifold.Orientation.preserves_sum_iff _ _ _ _⟩
  have h' := ContMDiff.sumElim h.1 h.2
  have e : Sum.elim (fun x : M.carrier => f (Sum.inl x)) (fun y : N.carrier => f (Sum.inr y)) =
      f := by
    funext p
    cases p <;> rfl
  rwa [e] at h'

/-- Property. The orientation of the disjoint union is the only one for which the inclusions of
both parts preserve orientation. -/
theorem eq_orientation_iff (M N : BordismB.ClosedOrientedManifold d)
    (o : Manifold.Orientation (𝓡 d) (disjointUnion M N).carrier) :
    o = (disjointUnion M N).orientation ↔
      M.orientation.Preserves o Sum.inl ∧ N.orientation.Preserves o Sum.inr := by
  constructor
  · rintro rfl
    exact ⟨Manifold.Orientation.preserves_inl _ _, Manifold.Orientation.preserves_inr _ _⟩
  · rintro ⟨hl, hr⟩
    have key : ∀ {Q : BordismB.ClosedOrientedManifold d}
        {f : Q.carrier → (disjointUnion M N).carrier} {x : Q.carrier},
        Q.orientation.PreservesAt o f x →
          Q.orientation.PreservesAt (disjointUnion M N).orientation f x →
            o.toFun (f x) = (disjointUnion M N).orientation.toFun (f x) := by
      rintro Q f x ⟨A, hA, hAo⟩ ⟨B, hB, hBo⟩
      have hAB : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
      subst hAB
      exact hAo.symm.trans hBo
    refine Manifold.Orientation.ext ?_
    rintro (x | y)
    · exact key (hl x) (Manifold.Orientation.preserves_inl _ _ x)
    · exact key (hr y) (Manifold.Orientation.preserves_inr _ _ y)

/-- Non-example. The disjoint union of `M` with `N` reversed is another oriented manifold: the
inclusion of a non-empty `N` into it does not preserve orientation. -/
theorem not_preserves_inr_reverse (M N : BordismB.ClosedOrientedManifold d) [Nonempty N.carrier] :
    ¬ N.orientation.Preserves (disjointUnion M N.reverse).orientation Sum.inr :=
  fun h => (h (Classical.arbitrary N.carrier)).not_neg
    (Manifold.Orientation.neg_preserves_iff.1
      (Manifold.Orientation.preserves_inr M.orientation N.reverse.orientation)
      (Classical.arbitrary N.carrier))

/-- Property. The class of the disjoint union is the sum of the classes in the oriented bordism
group. -/
theorem mk_disjointUnion (M N : BordismB.ClosedOrientedManifold d) :
    BordismGroup.mk (disjointUnion M N) = BordismGroup.mk M + BordismGroup.mk N :=
  BordismGroup.mk_sum M N

/-- Value. Reversing the disjoint union reverses both parts. -/
theorem reverse_disjointUnion (M N : BordismB.ClosedOrientedManifold d) :
    (disjointUnion M N).reverse = disjointUnion M.reverse N.reverse :=
  congrArg (fun o => (⟨M.carrier ⊕ N.carrier, o⟩ : BordismB.ClosedOrientedManifold d))
    (Manifold.Orientation.neg_sum M.orientation N.orientation)

/-- Link. The disjoint union is the tensor product of the oriented bordism category. -/
theorem disjointUnion_eq_tensorObj (M N : BordismB.ClosedOrientedManifold d) :
    disjointUnion M N = CategoryTheory.MonoidalCategoryStruct.tensorObj M N :=
  rfl

/-! ### Points with signs -/

/-- Value. In dimension zero the disjoint union has as many points as its two parts together. -/
theorem natCard_disjointUnion (M N : BordismB.ClosedOrientedManifold 0) :
    Nat.card (disjointUnion M N).carrier = Nat.card M.carrier + Nat.card N.carrier := by
  have : Finite M.carrier := Manifold.finite_of_chartedSpace_euclidean_zero _
  have : Finite N.carrier := Manifold.finite_of_chartedSpace_euclidean_zero _
  exact Nat.card_sum

/-- Example. Two positive points together do not bound, while a positive and a negative point
together do. -/
theorem mk_disjointUnion_point :
    BordismGroup.mk (disjointUnion point point) ≠ 0 ∧
      BordismGroup.mk (disjointUnion point point.reverse) = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h0 : BordismGroup.mk (disjointUnion point point) =
        BordismGroup.mk (BordismB.ClosedOrientedManifold.empty 0) :=
      h.trans (BordismGroup.mk_empty 0).symm
    obtain ⟨W⟩ := BordismGroup.mk_eq_mk_iff.1 h0
    have h1 := signedCount_eq_of_bordism W
    have h2 : signedCount (BordismB.ClosedOrientedManifold.empty 0) = 0 := finsum_of_isEmpty _
    rw [show signedCount (disjointUnion point point) = _ from signedCount_sum point point,
      signedCount_point, h2] at h1
    exact absurd h1 (by decide)
  · rw [mk_disjointUnion, BordismGroup.mk_reverse, add_neg_cancel]

end Published2.ClosedOrientedManifold.Sanity
