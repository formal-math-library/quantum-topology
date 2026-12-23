import Canon.CobordismLurie.DualizablePart.Proofs.AnyUniverse
import Canon.StandardForms.AnySize.DualizablePart.Statements

/-!
# The universal part with duals, for targets of any size: proof

The universal part with duals of a target in any universe, deduced from the one of small targets,
consists of the fully dualizable objects.

## Main results

* `StandardForms.AnySize.exists_isEquivalentObj_iff_isFullyDualizable`: the objects of a universal
  part with duals.
* `StandardForms.AnySize.universal_part_with_duals_proved`: the theorem.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- The objects of a universal part with duals which is a union of path components at every level
are, up to equivalence, the fully dualizable ones: a functor from a symmetric monoidal n-fold Segal
space with duals extends to its completion, and so takes its values in the part. -/
theorem exists_isEquivalentObj_iff_isFullyDualizable {n : ℕ}
    {C Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} {i : Cfd ⟶ C}
    (hC : IsSymmetricMonoidalComplete C) (hfd : IsSymmetricMonoidalComplete Cfd)
    (hd : HasDuals Cfd)
    (huniv : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1), IsSymmetricMonoidalComplete D →
      HasDuals D → IsWeakEquivalence ((funPostcomp D i).app (op fun _ => ⦋0⦌)))
    (hi : ∀ m K, IsPathComponentInclusion ((i.app m).app K)) (x : (C.obj (1 : ℕ)).Obj) :
    (∃ d : (Cfd.obj (1 : ℕ)).Obj,
        IsEquivalentObj (C.obj (1 : ℕ))
          (((i.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) d) x) ↔
      IsFullyDualizable C x := by
  refine ⟨fun ⟨d, e⟩ => ⟨Cfd, i, d, hfd.1, hd, e⟩, fun ⟨B₀, F₀, b₀, hB₀, hd₀, e₀⟩ => ?_⟩
  obtain ⟨B, F, hB, -, hBd, hb⟩ :=
    CobordismGeneral.DualPart.exists_complete_hasDualCells_over hC hB₀ hd₀ F₀
  obtain ⟨b, hb⟩ := hb (1 : ℕ) (op (zeroIndex (n + 1))) b₀
  obtain ⟨d, hd⟩ := DualizablePart.mem_range_part_of_map hi (huniv B hB hBd) F
    ((1 : ℕ), op (zeroIndex (n + 1))) b
  refine ⟨d, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2 ?_⟩
  exact (congrArg SSet.π₀.mk hd).trans
    (hb.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).1 e₀))

/-- **The universal part with duals, for targets of any size.**

Route: the source only sketches the argument. The part, its duals and its universal property are
`CobordismLurie.DualizablePart.exists_universalPart_any_universe`, deduced from the small theorem
`CobordismLurie.exists_universal_part_with_duals_proved`. That its objects are the fully dualizable
ones is `exists_isEquivalentObj_iff_isFullyDualizable`, where a source that is not complete is
completed first (`CobordismGeneral.DualPart.exists_complete_hasDualCells_over`). -/
theorem universal_part_with_duals_proved (n : ℕ) (hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C) :
    ∃ (Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (i : Cfd ⟶ C),
      IsSymmetricMonoidalComplete Cfd ∧ HasDuals Cfd ∧
      (∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{w} n, IsSymmetricMonoidalComplete D → HasDuals D →
        IsWeakEquivalence ((funPostcomp D i).app (op fun _ => ⦋0⦌))) ∧
      (∀ m K, IsPathComponentInclusion ((i.app m).app K)) ∧
      ∀ x : (C.obj (1 : ℕ)).Obj,
        (∃ d : (Cfd.obj (1 : ℕ)).Obj,
            IsEquivalentObj (C.obj (1 : ℕ))
              (((i.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) d) x) ↔
          IsFullyDualizable C x := by
  obtain ⟨Cfd, i, hfd, hd, huniv, hi⟩ :=
    DualizablePart.exists_universalPart_any_universe n hn C hC
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨Cfd, i, hfd, hd, huniv, hi,
    exists_isEquivalentObj_iff_isFullyDualizable hC hfd hd huniv hi⟩

end StandardForms.AnySize
