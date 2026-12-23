import Canon.InfinityCat.LeftTensored
import Canon.InfinityCat.ReversedMonoidal

/-!
# Actions on a relative tensor product

Let a monoidal infinity-category `A` act on `M` from the right and on `N` from the left.  An action
of a further monoidal infinity-category `B` on `M` from the left that commutes with that of `A`
induces an action of `B` on the relative tensor product of `M` and `N` over `A`, for which
`b ⊗ (m ⊠ n)` is `(b ⊗ m) ⊠ n`, with all coherences.

## Main definitions

* `ComplementaryLemmas.ActionOnModule q p r`: an action of `B` on `M` that commutes with that of `A`.
* `ComplementaryLemmas.IsInducedModuleAction c P t`: the action `t` of `B` on the target of the functor
  `P : (m, n) ↦ m ⊠ n` is induced by the action `c` on `M`.
-/

universe u

open CategoryTheory SSet Simplicial Limits InfinityCat

namespace ComplementaryLemmas

variable {A B M N S T : SSet.{u}}

/-- An action of `B` from the left on `M`, on which `A` acts from the right by `r : M ⟶ A`, that
commutes with the action of `A`.  It is given by the infinity-category `total` of the families
`(b₁, …, bᵢ, m, a₁, …, aⱼ)`.  This is left tensored over `B` and right tensored over `A`; when `bᵢ`
acts on `m` the `aⱼ` stay as they are, and when `a₁` acts on `m` the `bᵢ` do; and the families
without `bᵢ` are `M`. -/
structure ActionOnModule (q : B ⟶ NDelta.{u} 1) (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) where
  /-- The infinity-category of the families `(b₁, …, bᵢ, m, a₁, …, aⱼ)`. -/
  total : SSet.{u}
  /-- The family `(b₁, …, bᵢ)`. -/
  toLeft : total ⟶ B
  /-- The family `(a₁, …, aⱼ)`. -/
  toRight : total ⟶ A
  /-- `B` acts from the left. -/
  isLeftTensored : IsLeftTensored q toLeft
  /-- `A` acts from the right. -/
  isRightTensored : IsLeftTensored (reversedMonoidal p) toRight
  /-- The action of `B` leaves the family in `A` as it is. -/
  isInvertibleEdge_toRight (e : total _⦋1⦌) (he : IsCoCartesianEdge (toLeft ≫ q) e) :
    IsInvertibleEdge (Edge.mk' (toRight.app _ e))
  /-- The action of `A` leaves the family in `B` as it is. -/
  isInvertibleEdge_toLeft (e : total _⦋1⦌) (he : IsCoCartesianEdge (toRight ≫ p) e) :
    IsInvertibleEdge (Edge.mk' (toLeft.app _ e))
  /-- An object of `M` with its family in `A`, as a family whose part in `B` is empty. -/
  underlying : M ⟶ (tensoredUnderlying q toLeft : SSet.{u})
  underlying_toRight : underlying ≫ (tensoredUnderlying q toLeft).ι ≫ toRight = r
  isEquivalence_underlying : IsEquivalence underlying

variable {q : B ⟶ NDelta.{u} 1} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The map of the bar construction `M ×_A N` to the families `(b₁, …, bᵢ, m, a₁, …, aⱼ, n)`, with
values those whose part in `B` is empty. -/
noncomputable def ActionOnModule.barUnderlying (c : ActionOnModule q p r) (l : N ⟶ A) :
    pullback r l ⟶ (tensoredUnderlying q (pullback.fst c.toRight l ≫ c.toLeft) : SSet.{u}) :=
  Subcomplex.lift (pullback.map r l c.toRight l (c.underlying ≫ (tensoredUnderlying q c.toLeft).ι)
      (𝟙 N) (𝟙 A) (by rw [Category.comp_id, Category.assoc, c.underlying_toRight])
      (by rw [Category.comp_id, Category.id_comp]))
    (range_le_fibre _ _ _ (by simp only [Category.assoc, pullback.lift_fst_assoc, fibre_ι_comp,
      comp_const]))

variable {l : N ⟶ A}

/-- Let `B` act on `M` by `c`, commuting with `A`, and let `P` be a functor `(m, n) ↦ m ⊠ n` on the
bar construction `M ×_A N` with values in `T`.  A left action `t` of `B` *is induced by `c` along
`P`* if it is an action on `T` for which `P` is linear: there is a functor, linear over `B`, from
the families `(b₁, …, bᵢ, m, a₁, …, aⱼ, n)` to the families `(b₁, …, bᵢ, x)` that is `P` where there
are no `bᵢ`.  So `b ⊗ (m ⊠ n)` is `(b ⊗ m) ⊠ n`, compatibly with composition and units. -/
def IsInducedModuleAction (c : ActionOnModule q p r) (P : pullback r l ⟶ T) (t : S ⟶ B) : Prop :=
  IsLeftTensored q t ∧
    ∃ (Q : pullback c.toRight l ⟶ S)
      (hQ : IsLinearFunctor q (pullback.fst c.toRight l ≫ c.toLeft) t Q)
      (e : T ⟶ (tensoredUnderlying q t : SSet.{u})),
      IsEquivalence e ∧ AreNaturallyEquivalent (c.barUnderlying l ≫ hQ.underlying) (P ≫ e)

end ComplementaryLemmas
