import Canon.InfinityCat.StableRelativeTensor.Sanity
import Canon.Lemmas.ComplementaryLemmas.InducedAction.UnitLaw
import Canon.Lemmas.ComplementaryLemmas.InducedActionUnique.Unique
import Canon.Lemmas.FurtherTheory.ProductTensor.Product
import Canon.Lemmas.FurtherTheory.RelativeTensor.Exchange
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.Coinvariants

/-!
# Tests of coinvariants and of the recovery of a category from its invariants

Tensor products over a monoidal infinity-category are unique, and a functor out of one that
preserves colimits is determined by its values on the pairs.  The coinvariants of the regular
module are `Vect`, and over the trivial group nothing changes.  Sheaves on affine stacks give
examples that are not zero.
-/

namespace ComplementaryLemmas.CoinvariantsSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory Limits InfinityCat FurtherTheory

section General

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- Two tensor products are equivalent, compatibly with the functors `(m, n) ↦ m ⊠ n`. -/
theorem exists_isEquivalence (T T' : RelativeTensor.{w} p r l) :
    ∃ φ : T.carrier ⟶ T'.carrier, IsEquivalence φ ∧ AreNaturallyEquivalent (T.pair ≫ φ) T'.pair :=
  StableRelativeTensorSanity.unique T.isStableRelativeTensor T'.isStableRelativeTensor

/-- The objects `m ⊠ n` generate: two functors to a presentable stable infinity-category that
preserve colimits are equivalent if they are on the `m ⊠ n`. -/
theorem areNaturallyEquivalent (T : RelativeTensor.{w} p r l) {E : SSet.{u}} [Quasicategory E]
    (hE : InfinityCat.IsPresentable.{w} E) (hEs : SSet.IsStableCategory E) {F G : T.carrier ⟶ E}
    (hF : SSet.PreservesSmallColimits.{w} F) (hG : SSet.PreservesSmallColimits.{w} G)
    (h : AreNaturallyEquivalent (T.pair ≫ F) (T.pair ≫ G)) : AreNaturallyEquivalent F G :=
  T.isStableRelativeTensor.areNaturallyEquivalent hE hEs hF hG h

/-- `m ⊠ n` is a zero object if `n` is one: the tensor product is one of infinity-categories with
colimits. -/
theorem isHomInitial_pair (T : RelativeTensor.{w} p r l)
    (y : (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌)
    (hy : IsHomInitial (tensoredUnderlying p l : SSet.{u}) ((barEnds p r l).app _ y).2) :
    IsHomInitial T.carrier (T.pair.app _ y.1) := by
  obtain ⟨⟨_, -⟩, -, ⟨-, H, hH, hGH⟩, -⟩ := T.isStableRelativeTensor
  obtain ⟨d, hd⟩ := hGH.exists_edge y
  refine isHomInitial_of_isInvertibleEdge hd ?_
  have := isHomInitial_app_of_preservesSmallColimits (hH.2 ((barEnds p r l).app _ y).1) hy
  convert this using 1
  exact congrArg (H.app _) (Prod.ext (SSet.const_app_vertex
    (Z := (tensoredUnderlying p l : SSet.{u})) ((barEnds p r l).app _ y).1 _).symm rfl)

/-- The action of `B` on the tensor product is determined by its action on `M`. -/
theorem exists_isEquivalence_action {B : SSet.{u}} {q : B ⟶ NDelta.{u} 1} (hl : IsLeftTensored p l)
    {T : RelativeTensor.{w} p r l} {c : ActionOnModule q p r} (E E' : T.Enhancement c) :
    ∃ ψ : (tensoredUnderlying q E.toLeft : SSet.{u}) ⟶ tensoredUnderlying q E'.toLeft,
      IsEquivalence ψ ∧ ∀ a a', IsActionFunctor q E.toLeft a → IsActionFunctor q E'.toLeft a' →
        AreNaturallyEquivalent (a ≫ ψ) ((𝟙 _ ⊗ₘ ψ) ≫ a') :=
  InducedActionUnique.exists_isEquivalence_comp_action hl.isIsofibration T.isStableRelativeTensor
    E.isPresentablyLeftTensored E'.isPresentablyLeftTensored E.isInducedModuleAction
    E'.isInducedModuleAction

/-- The tensor product of a sum of two modules `M₀` and `M₁` with `N` is the sum of the two tensor
products, of which the pairs `(m₀, m₁) ⊠ n = (m₀ ⊠ n, m₁ ⊠ n)` are only a part. -/
theorem exists_relativeTensor_sum {M₀ M₁ : SSet.{u}} {r₀ : M₀ ⟶ A} {r₁ : M₁ ⟶ A}
    (h₀ : IsPresentablyLeftTensored.{w} (reversedMonoidal p) r₀)
    (h₁ : IsPresentablyLeftTensored.{w} (reversedMonoidal p) r₁) (hl : IsLeftTensored p l)
    (T₀ : RelativeTensor.{w} p r₀ l) (T₁ : RelativeTensor.{w} p r₁ l)
    (hT : ∃ _ : (T₀.carrier ⊗ T₁.carrier).Quasicategory,
      InfinityCat.IsPresentable.{w} (T₀.carrier ⊗ T₁.carrier))
    (hTs : SSet.IsStableCategory (T₀.carrier ⊗ T₁.carrier)) :
    ∃ T : RelativeTensor.{w} p (pullback.fst r₀ r₁ ≫ r₀) l,
      T.carrier = T₀.carrier ⊗ T₁.carrier :=
  ⟨⟨_, _, isStableRelativeTensor_product h₀ h₁ hl T₀.isStableRelativeTensor
    T₁.isStableRelativeTensor hT hTs⟩, rfl⟩

end General

section Unit

variable {A N V : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {v : V ⟶ NDelta.{w + 1} 1}

/-- The coinvariants of the regular module `QCoh(G)^∨` are `Vect`, and the category recovered from
the regular module `Rep(G)` is `Vect`. -/
theorem exists_coinvariants_regular {f : A ⟶ V} (hp : IsDeltaMonoidal 1 p)
    (hv : IsDeltaMonoidal 1 v) (hf : IsMonoidalFunctor p v f)
    (hA : HasSmallColimits.{w} (deltaUnderlying 1 p : SSet.{w + 1}))
    (hpc : ∀ T, IsMonoidalProduct p T → PreservesColimitsInEachVariable.{w} T)
    (hV : ∃ _ : Quasicategory (deltaUnderlying 1 v : SSet.{w + 1}),
      InfinityCat.IsPresentable.{w} (deltaUnderlying 1 v : SSet.{w + 1}))
    (hVs : SSet.IsStableCategory (deltaUnderlying 1 v : SSet.{w + 1}))
    (hvc : ∀ T, IsMonoidalProduct v T → PreservesColimitsInEachVariable.{w} T)
    (hfc : SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NDelta.corolla 1))) :
    (∃ T : Coinvariants.{w} p v f (leftModuleOfFunctor.toAlgebra p (𝟙 A)),
      T.carrier = deltaUnderlying 1 v) ∧
    ∃ T : Recovery.{w} p v f (leftModuleOfFunctor.toAlgebra p (𝟙 A)),
      T.carrier = deltaUnderlying 1 v := by
  obtain ⟨_, hVp⟩ := id hV
  obtain ⟨P, hP⟩ := exists_isRelativeTensor_rightModuleOfFunctor hp hv hf hA hpc hVp.1 hvc hfc
  exact ⟨⟨⟨⟨_, P, hP.isStableRelativeTensor hV hVs⟩, hf⟩, rfl⟩,
    ⟨⟨_, P, hP.isStableRelativeTensor hV hVs⟩, hf⟩, rfl⟩

/-- The category recovered from the regular module `Rep(G)` is `Vect` with its action of `G`, and
the coinvariants of the regular module `QCoh(G)^∨` are `Vect` with its action of `Rep(G)`. -/
theorem exists_recoveryEnh_regular {B : SSet.{w + 1}} {q : B ⟶ NDelta.{w + 1} 1} {f : A ⟶ V}
    (hf : IsMonoidalFunctor p v f)
    (hr : IsCocontinuouslyTensored.{w} (reversedMonoidal p) (rightModuleOfFunctor.toAlgebra v f))
    (hV : ∃ _ : Quasicategory
      (tensoredUnderlying p (rightModuleOfFunctor.toAlgebra v f) : SSet.{w + 1}),
      InfinityCat.IsPresentable.{w}
        (tensoredUnderlying p (rightModuleOfFunctor.toAlgebra v f) : SSet.{w + 1}))
    (hVs : SSet.IsStableCategory
      (tensoredUnderlying p (rightModuleOfFunctor.toAlgebra v f) : SSet.{w + 1}))
    (c : ActionOnModule q p (rightModuleOfFunctor.toAlgebra v f))
    (hc : IsPresentablyLeftTensored.{w} q ((tensoredUnderlying p c.toRight).ι ≫ c.toLeft)) :
    ∃ (T : Recovery.{w} p v f (leftModuleOfFunctor.toAlgebra p (𝟙 A))) (E : RecoveryEnh T c),
      T.carrier = tensoredUnderlying p (rightModuleOfFunctor.toAlgebra v f) ∧
        E.total = tensoredUnderlying p c.toRight := by
  obtain ⟨P, hP, h⟩ := InducedAction.exists_isInducedModuleAction hr c
  exact ⟨⟨⟨_, P, hP.isStableRelativeTensor hV hVs⟩, hf⟩, ⟨_, _, hc, h⟩, rfl, rfl⟩

/-- For the trivial group, whose sheaves and representations are `Vect`, the coinvariants of `D` are
`D`. -/
theorem exists_coinvariants_trivialGroup {d : N ⟶ A} (hd : IsCocontinuouslyTensored.{w} p d)
    (hN : ∃ _ : Quasicategory (tensoredUnderlying p d : SSet.{w + 1}),
      InfinityCat.IsPresentable.{w} (tensoredUnderlying p d : SSet.{w + 1}))
    (hNs : SSet.IsStableCategory (tensoredUnderlying p d : SSet.{w + 1})) :
    ∃ T : Coinvariants.{w} p p (𝟙 A) d, T.carrier = tensoredUnderlying p d := by
  have key : ∀ S : ((ihom (Δ[1] : SSet.{w + 1})).obj A).Subcomplex,
      S = selfTensored (reversedMonoidal p) → ∃ P, IsRelativeTensor.{w} p
        (pullback.fst (𝟙 A) (S.ι ≫ arrowEnd A 1)) d (T := tensoredUnderlying p d) P := by
    rintro _ rfl
    exact exists_isRelativeTensor_unit_left hd
  obtain ⟨P, hP⟩ := key _ (ModuleReversal.rightSelfTensored_eq_selfTensored p)
  exact ⟨⟨⟨_, P, hP.isStableRelativeTensor hN hNs⟩, Category.id_comp p, fun _ he => he⟩, rfl⟩

end Unit

section Sheaves

open DerivedGeometry DerivedGeometry.Prestack

/-- Let `Y` be an affine stack with a point.  Restriction to the point lets sheaves on `Y` act on
`Vect`, and over them `Vect` is recovered from sheaves on `Y`; it is not zero. -/
theorem exists_recovery_sheaves {k : Type w} [CommRing k] [Nontrivial k] {Y : Prestack k}
    {y : (simplicialPointsOf Y : SSet.{w + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (f : Prestack.point k ⟶ Y) :
    ∃ T : Recovery.{w} (associativeMonoidal (qcProj Y))
        (associativeMonoidal (qcProj (Prestack.point k))) (qcMonoidalPullback f)
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj Y)) (𝟙 _)),
      T.carrier = deltaUnderlying 1 (associativeMonoidal (qcProj (Prestack.point k))) ∧
        ∃ t : T.carrier _⦋0⦌, ¬ IsHomInitial T.carrier t := by
  obtain ⟨x, hx, -⟩ := DerivedGeometry.FurtherTheory.exists_isStronglyInitial_point k
  obtain ⟨P, hP⟩ := exists_isStableRelativeTensor_qc hx hy f
  exact ⟨⟨⟨_, P, hP⟩, isMonoidalFunctor_qcMonoidalPullback
    (isCoCartesianFamily_simplicialModuleFamilyProj k) f⟩, rfl, exists_not_isHomInitial_qc_point k⟩

/-- A functor all of whose values are zero is no tensor product if some object of its target is not
zero. -/
theorem not_pair_eq_const {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
    (T : RelativeTensor.{w} p r l) {t z : T.carrier _⦋0⦌} (ht : ¬ IsHomInitial T.carrier t)
    (hz : IsZeroVertex T.carrier z) : T.pair ≠ SSet.const z := fun h =>
  ht (StableRelativeTensorSanity.isHomInitial_of_isStableRelativeTensor_const hz
    (h ▸ T.isStableRelativeTensor) t)

end Sheaves

end ComplementaryLemmas.CoinvariantsSanity
