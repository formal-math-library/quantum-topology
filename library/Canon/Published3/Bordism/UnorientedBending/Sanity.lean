/-
Tests for the reverse of an unoriented bordism and for bordisms with both ends on one side.
-/
import Canon.Published3.Bordism.UnorientedBending
import Canon.Bordism.Reverse
import Canon.Bordism.Unoriented.Ends
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Bordism.Unoriented.GluingSwap

namespace Published3

namespace UnorientedBendingSanity

open UnorientedBordism Unoriented Unoriented.BordismB
open scoped Manifold ContDiff

variable {m : ℕ} {M N P : ClosedManifold m}

/-! ### The reverse -/

/-- The incoming end of the reverse is the outgoing end of the bordism. -/
theorem inEnd_reverse (W : BordismB M N) : (reverse W).inEnd = W.outEnd := rfl

/-- The outgoing end of the reverse is the incoming end of the bordism. -/
theorem outEnd_reverse (W : BordismB M N) : (reverse W).outEnd = W.inEnd := rfl

/-- A bordism reversed twice is the bordism. -/
theorem reverse_reverse (W : BordismB M N) : reverse (reverse W) = W := rfl

/-- For an oriented bordism, this is the reversed oriented bordism without its orientation. -/
theorem forget_reverse {M N : _root_.BordismB.ClosedOrientedManifold m} (W : _root_.BordismB M N) :
    W.reverse.forget = reverse W.forget := rfl

/-- Reversed bordisms are equivalent exactly if the bordisms are. -/
theorem reverse_equiv_reverse_iff (W W' : BordismB M N) :
    (reverse W).Equiv (reverse W') ↔ W.Equiv W' :=
  exists_congr fun _ => and_comm

/-- The reverse of two bordisms glued along `N` is glued of their reverses, in the other order. -/
theorem isGluing_reverse {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    IsGluing (reverse W₂) (reverse W₁) (reverse X) j₂ j₁ :=
  IsGluing.mk (W₁ := reverse W₂) (W₂ := reverse W₁) (X := reverse X)
    h.continuous_right h.continuous_left h.injective_right h.injective_left
    ((Set.union_comm _ _).trans h.range_union) h.eq_iff_swap h.isLocalDiffeomorphAt_right
    h.isLocalDiffeomorphAt_left h.isLocalDiffeomorphAt_bicollar_swap h.exists_outCollar
    h.exists_inCollar

/-- A cylinder read backwards is a cylinder. -/
theorem reverse_cylinder_equiv (M : ClosedManifold m) :
    (reverse (cylinder M)).Equiv (cylinder M) := by
  refine ⟨(cylinderDiffeomorph M).trans ((_root_.BordismB.intervalFlip.prodCongr
    (Diffeomorph.refl _ _ _)).trans (cylinderDiffeomorph M).symm), ⟨1, one_pos, fun p _ => ?_⟩,
    1, one_pos, fun p _ => ?_⟩
  · refine Prod.ext ((unitInterval.symm_projIcc _).trans ?_) rfl
    rw [sub_sub_cancel]
    rfl
  · exact Prod.ext (unitInterval.symm_projIcc _) rfl

/-! ### Both ends on one side -/

/-- The outgoing end of `W` is the first part of the outgoing end. -/
theorem outEnd_allOutgoing_inl (W : BordismB M N) (y : N.carrier) :
    (allOutgoing W).outEnd (Sum.inl y) = W.outEnd y := rfl

/-- The incoming end of `W` is the second part of the outgoing end. -/
theorem outEnd_allOutgoing_inr (W : BordismB M N) (x : M.carrier) :
    (allOutgoing W).outEnd (Sum.inr x) = W.inEnd x := rfl

/-- Every bordism from the empty manifold to `N ⊔ M` comes from exactly one bordism from `M` to
`N`. -/
theorem bijective_allOutgoing :
    Function.Bijective (allOutgoing : BordismB M N → BordismB _ (N.sum M)) := by
  constructor
  · rintro ⟨c, i, o, _, _, _⟩ ⟨c', i', o', _, _, _⟩ h
    injection h with h1 h2 h3 h4 h5
    subst h1
    cases h2
    cases h3
    have hi : i = i' := funext fun p => congrFun (eq_of_heq h5) (p.1, Sum.inr p.2)
    have ho : o = o' := funext fun p => congrFun (eq_of_heq h5) (p.1, Sum.inl p.2)
    subst hi ho
    rfl
  · intro X
    have h : Manifold.elimCollar (fun p : EuclideanHalfSpace 1 × M.carrier =>
        X.outCollar (p.1, Sum.inr p.2)) (fun p : EuclideanHalfSpace 1 × N.carrier =>
          X.outCollar (p.1, Sum.inl p.2)) =
        X.outCollar ∘ Prod.map id (ClosedManifold.sumComm M N) := by
      funext p
      rcases p with ⟨t, x | y⟩ <;> rfl
    refine ⟨{ carrier := X.carrier
              inCollar := fun p => X.outCollar (p.1, Sum.inr p.2)
              outCollar := fun p => X.outCollar (p.1, Sum.inl p.2)
              isLocalDiffeomorph_collar := ?_
              injective_collar := ?_
              boundary_eq_image_collar := ?_ }, ?_⟩
    · rw [h]
      exact isLocalDiffeomorph_comp_prodMap_id _ X.isLocalDiffeomorph_outCollar
    · rw [h]
      exact injective_comp_prodMap_id _ X.injective_outCollar
    · rw [h, X.boundary_eq, Set.eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 ×
        (ClosedManifold.empty m).carrier | p.1.1 0 = 0}, Set.image_empty, Set.empty_union]
      exact (image_comp_prodMap_id _).symm
    · rcases X with ⟨c, i, o, _, _, _⟩
      have hi : i = fun p => isEmptyElim p.2 := funext fun p => isEmptyElim p.2
      have ho : Manifold.elimCollar (fun p : EuclideanHalfSpace 1 × N.carrier =>
          o (p.1, Sum.inl p.2)) (fun p : EuclideanHalfSpace 1 × M.carrier =>
            o (p.1, Sum.inr p.2)) = o := by
        funext p
        rcases p with ⟨t, x | y⟩ <;> rfl
      unfold allOutgoing
      congr
      exact hi.symm

/-- With both ends outgoing, bordisms are equivalent exactly if they were before. -/
theorem allOutgoing_equiv_allOutgoing_iff (W W' : BordismB M N) :
    (allOutgoing W).Equiv (allOutgoing W') ↔ W.Equiv W' := by
  refine exists_congr fun ψ => ⟨fun ⟨_, ε, hε, h⟩ =>
    ⟨⟨ε, hε, fun p hp => h (p.1, Sum.inr p.2) hp⟩, ε, hε, fun p hp => h (p.1, Sum.inl p.2) hp⟩,
    fun ⟨⟨ε, hε, h⟩, δ, hδ, h'⟩ => ⟨⟨1, one_pos, fun p => isEmptyElim p.2⟩, min ε δ, lt_min hε hδ,
      ?_⟩⟩
  rintro ⟨t, y | x⟩ ht
  · exact h' (t, y) (ht.trans_le (min_le_right _ _))
  · exact h (t, x) (ht.trans_le (min_le_left _ _))

/-- The outgoing end of `W` is the first part of the incoming end. -/
theorem inEnd_allIncoming_inl (W : BordismB M N) (y : N.carrier) :
    (allIncoming W).inEnd (Sum.inl y) = W.outEnd y := rfl

/-- The incoming end of `W` is the second part of the incoming end. -/
theorem inEnd_allIncoming_inr (W : BordismB M N) (x : M.carrier) :
    (allIncoming W).inEnd (Sum.inr x) = W.inEnd x := rfl

/-- Every bordism from `N ⊔ M` to the empty manifold comes from exactly one bordism from `M` to
`N`. -/
theorem bijective_allIncoming :
    Function.Bijective (allIncoming : BordismB M N → BordismB (N.sum M) _) :=
  Function.Bijective.comp (g := reverse)
    ⟨fun _ _ h => congrArg reverse h, fun X => ⟨reverse X, rfl⟩⟩ bijective_allOutgoing

end UnorientedBendingSanity

end Published3
