/-
Tests for the bent bordisms and for manifolds with boundary with the opposite orientation.
-/
import Canon.Bordism.TimeReversal
import Canon.Lemmas.Bordism.BentCylinderSwap
import Canon.Lemmas.Bordism.ReverseCylinder
import Canon.Lemmas.Bordism.StableInvariance.BendIn
import Canon.Published2.Bordism.Bent

/-!
# Tests for the bent bordisms

Bending keeps the oriented manifold and its collars, and loses nothing: equivalent bordisms are
those with equivalent bent bordisms, and every bordism out of the empty manifold to `N ⊔ M̄` is one.
In the bordism category it is the composition with the bent cylinder, which is the coevaluation of
a duality.

The opposite of a manifold with boundary has the other orientation at every point.
-/

namespace Published2.Bordism.BentTests

open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold
open scoped Manifold ContDiff

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-! ### Bending -/

/-- Bending keeps the orientation. -/
theorem bend_orientation (W : BordismB M N) : (bend W).orientation = W.orientation :=
  rfl

/-- A connected bordism stays connected when it is bent. -/
theorem connectedSpace_bend (W : BordismB M N) [h : ConnectedSpace W.carrier] :
    ConnectedSpace (bend W).carrier :=
  h

/-- The outgoing end of the bordism is the first part of the boundary of the bent bordism, with
the same collar. -/
theorem bend_outCollar_inl (W : BordismB M N) (t : EuclideanHalfSpace 1) (y : N.carrier) :
    (bend W).outCollar (t, Sum.inl y) = W.outCollar (t, y) :=
  rfl

/-- The incoming end of the bordism is the second part of the boundary of the bent bordism, with
the same collar. -/
theorem bend_outCollar_inr (W : BordismB M N) (t : EuclideanHalfSpace 1) (x : M.carrier) :
    (bend W).outCollar (t, Sum.inr x) = W.inCollar (t, x) :=
  rfl

/-- The whole boundary of the bordism is the outgoing end of the bent bordism. -/
theorem boundary_eq_image_bend_outCollar (W : BordismB M N) :
    (𝓡∂ (m + 1)).boundary W.carrier = (bend W).outCollar '' {p | p.1.1 0 = 0} := by
  refine (bend W).boundary_eq.trans ?_
  rw [Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun p _ => isEmptyElim p.2),
    Set.empty_union]

/-- Two bordisms are equivalent exactly when the bent bordisms are. -/
theorem bend_equiv_iff (W W' : BordismB M N) : (bend W).Equiv (bend W') ↔ W.Equiv W' := by
  constructor
  · rintro ⟨ψ, hψ, -, ε, hε, h⟩
    exact ⟨ψ, hψ, ⟨ε, hε, fun p hp => h (p.1, Sum.inr p.2) hp⟩,
      ⟨ε, hε, fun p hp => h (p.1, Sum.inl p.2) hp⟩⟩
  · rintro ⟨ψ, hψ, ⟨ε, hε, h⟩, ε', hε', h'⟩
    refine ⟨ψ, hψ, ⟨1, one_pos, fun p => isEmptyElim p.2⟩, min ε ε', lt_min hε hε', ?_⟩
    rintro ⟨t, y | x⟩ hp
    · exact h' (t, y) (hp.trans_le (min_le_right _ _))
    · exact h (t, x) (hp.trans_le (min_le_left _ _))

/-! ### The bent cylinder -/

/-- The class of the bent cylinder is the coevaluation of a duality between `M` and `M` with the
opposite orientation. -/
theorem exists_exactPairing (M : ClosedOrientedManifold m) :
    ∃ e : ExactPairing M M.reverse, e.coevaluation' = Hom.mk (bentCylinder M) :=
  ⟨exactPairing M, rfl⟩

/-- In the bordism category, bending is the composition with the bent cylinder. -/
theorem mk_bend (W : BordismB M N) :
    (Hom.mk (bend W) : 𝟙_ (ClosedOrientedManifold m) ⟶ N ⊗ M.reverse) =
      (Hom.mk (bentCylinder M) : 𝟙_ (ClosedOrientedManifold m) ⟶ M ⊗ M.reverse) ≫
        (Hom.mk W : M ⟶ N) ▷ M.reverse := by
  have h1 : (tensorRightHomEquiv (𝟙_ (ClosedOrientedManifold m)) M M.reverse N).symm
      (Hom.mk (bend W)) = (λ_ M).hom ≫ (Hom.mk W : M ⟶ N) := by
    refine Eq.trans ?_ (congrArg (fun f => f ≫ (ρ_ N).hom) (mk_bendIn_whiskerRight_comp W) |>.trans
      ?_)
    · simp [tensorRightHomEquiv]
      rfl
    · simp
  rw [Equiv.symm_apply_eq] at h1
  rw [h1]
  simp [tensorRightHomEquiv, unitors_equal]
  rfl

/-- Every bordism from the empty manifold to `N ⊔ M̄` is equivalent to a bent bordism. -/
theorem exists_bend_equiv (X : BordismB (empty m) (N.sum M.reverse)) :
    ∃ W : BordismB M N, (bend W).Equiv X := by
  let f : 𝟙_ (ClosedOrientedManifold m) ⟶ N ⊗ M.reverse := Hom.mk X
  obtain ⟨W, hW⟩ := Hom.exists_rep ((λ_ M).inv ≫
    (tensorRightHomEquiv (𝟙_ (ClosedOrientedManifold m)) M M.reverse N).symm f)
  refine ⟨W, Hom.mk_eq_mk_iff.1 ?_⟩
  refine (mk_bend W).trans ?_
  change η_ M M.reverse ≫ (Hom.mk W : M ⟶ N) ▷ M.reverse = f
  rw [hW, ← (tensorRightHomEquiv (𝟙_ (ClosedOrientedManifold m)) M M.reverse N).apply_symm_apply f,
    Equiv.symm_apply_apply]
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  monoidal

/-- The bent cylinder over a connected manifold is connected, so it is no disjoint union of a
manifold with boundary `M` and a manifold with boundary `M̄`. -/
theorem connectedSpace_bentCylinder [ConnectedSpace M.carrier] :
    ConnectedSpace (bentCylinder M).carrier :=
  connectedSpace_cylinder M

/-! ### The opposite orientation -/

/-- The opposite has the other orientation at every point. -/
theorem oppositeFilling_orientation (S : BordismB (empty m) N) (x : S.carrier) :
    (oppositeFilling S).orientation.toFun x = -S.orientation.toFun x :=
  rfl

/-- The opposite of a connected manifold with boundary is connected. -/
theorem connectedSpace_oppositeFilling (S : BordismB (empty m) N) [h : ConnectedSpace S.carrier] :
    ConnectedSpace (oppositeFilling S).carrier :=
  h

/-- At no point do the two orientations agree. -/
theorem oppositeFilling_orientation_ne (S : BordismB (empty m) N) (x : S.carrier) :
    (oppositeFilling S).orientation.toFun x ≠ S.orientation.toFun x :=
  fun h => Module.Ray.ne_neg_self (S.orientation.toFun x) h.symm

/-- The opposite of the opposite is the same oriented manifold with the same collar. -/
theorem oppositeFilling_oppositeFilling (S : BordismB (empty m) N) :
    (oppositeFilling (oppositeFilling S)).orientation = S.orientation ∧
      (oppositeFilling (oppositeFilling S)).outCollar = S.outCollar :=
  ⟨Manifold.Orientation.neg_neg _, rfl⟩

/-- Read backwards, the opposite is the bordism from `N` to the empty manifold with the opposite
orientation. -/
theorem oppositeFilling_timeReversal (S : BordismB (empty m) N) :
    (oppositeFilling S).timeReversal.orientation = S.reverse.orientation ∧
      (oppositeFilling S).timeReversal.inCollar = S.reverse.inCollar :=
  ⟨rfl, rfl⟩

/-- Manifolds with boundary `N` are equivalent exactly when their opposites are. -/
theorem oppositeFilling_equiv_iff (S S' : BordismB (empty m) N) :
    (oppositeFilling S).Equiv (oppositeFilling S') ↔ S.Equiv S' := by
  refine ⟨fun ⟨ψ, hψ, h⟩ => ⟨ψ, ?_, h⟩, Equiv.opposite⟩
  exact Manifold.Orientation.preserves_neg_neg_iff.1 hψ

/-- The bent cylinder over `M` with the opposite orientation is the bent cylinder over `M` with the
opposite orientation. -/
theorem oppositeFilling_bentCylinder_equiv (M : ClosedOrientedManifold m) :
    (oppositeFilling (bentCylinder M)).Equiv ((bentCylinder M.reverse).relabelOut
      (Diffeomorph.refl (𝓡 m) (M.carrier ⊕ M.carrier) ∞)
      (preserves_refl_reverse_sum M M.reverse)) := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := cylinder_reverse_equiv M
  have hc : (cylinder M).reverse.mate.Equiv (cylinder M).mate := ⟨φ, hφ, h₂, h₁⟩
  obtain ⟨ψ, hψ, ⟨ε, hε, h⟩, ε', hε', h'⟩ := hc.trans (mate_cylinder_equiv M)
  refine ⟨ψ, hψ, ⟨1, one_pos, fun p => isEmptyElim p.2⟩, min ε ε', lt_min hε hε', ?_⟩
  rintro ⟨t, y | x⟩ hp
  · exact h' (t, y) (hp.trans_le (min_le_right _ _))
  · exact h (t, x) (hp.trans_le (min_le_left _ _))

end Published2.Bordism.BentTests
