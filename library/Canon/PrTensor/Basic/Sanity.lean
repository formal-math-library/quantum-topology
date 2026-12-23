/-
Tests for tensor categories in the presentable setting and cp-rigidity.
-/
import Canon.PrTensor.Basic
import Canon.PrTensor.DeligneKelly
import Canon.Lemmas.PrTensor.Basic
import Canon.Lemmas.PrTensor.CommAlgebra
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.PrTensor.GeneratorDuals
import Canon.Lemmas.PrTensor.IdempotentRep
import Canon.Lemmas.PrTensor.LargeMonoidRep
import Canon.Lemmas.PrTensor.MonotoneDay

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

section Vect

variable (k : Type u) [Field k]

/-- Vector spaces with the usual tensor product form a tensor category in the presentable
setting. -/
theorem moduleCat_isPrTensor : IsPrTensor k (ModuleCat.{u} k) where
  locallyPresentable := PrTensorLemmas.isLocallyPresentable_moduleCat k
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  preservesColimits_tensorLeft := PrTensorLemmas.preservesColimits_tensorLeft_moduleCat k
  preservesColimits_tensorRight := PrTensorLemmas.preservesColimits_tensorRight_moduleCat k

/-- Vector spaces form a cp-rigid tensor category: the compact projective objects are the
finite-dimensional spaces, and these have duals. -/
theorem moduleCat_isCpRigid : IsCpRigid k (ModuleCat.{u} k) where
  toIsPrTensor := moduleCat_isPrTensor k
  hasEnoughCompactProjectives :=
    ⟨inferInstance, PUnit.{u + 1}, fun _ => ModuleCat.of k k,
      fun _ => PrTensorLemmas.preservesColimits_linearCoyoneda_of_finite k (ModuleCat.of k k),
      PrTensorLemmas.colimitsClosure_ofObj_unit_eq_top k⟩
  hasRightDual_of_isCompactProjective V hV := by
    have := PrTensorLemmas.finite_of_preservesColimits_linearCoyoneda k V hV
    exact PrTensorLemmas.nonempty_hasRightDual_of_finite k V
  hasLeftDual_of_isCompactProjective V hV := by
    have := PrTensorLemmas.finite_of_preservesColimits_linearCoyoneda k V hV
    exact PrTensorLemmas.nonempty_hasLeftDual_of_finite k V

/-- In vector spaces the objects with a right dual are exactly the compact projective ones. -/
theorem nonempty_hasRightDual_moduleCat_iff (V : ModuleCat.{u} k) :
    Nonempty (HasRightDual V) ↔ IsCompactProjective k V :=
  ⟨fun ⟨_⟩ =>
    have := PrTensorLemmas.finite_of_hasRightDual k V
    PrTensorLemmas.preservesColimits_linearCoyoneda_of_finite k V,
  fun hV =>
    have := PrTensorLemmas.finite_of_preservesColimits_linearCoyoneda k V hV
    PrTensorLemmas.nonempty_hasRightDual_of_finite k V⟩

/-- In vector spaces the objects with a left dual are exactly the compact projective ones. -/
theorem nonempty_hasLeftDual_moduleCat_iff (V : ModuleCat.{u} k) :
    Nonempty (HasLeftDual V) ↔ IsCompactProjective k V :=
  ⟨fun ⟨_⟩ =>
    have := PrTensorLemmas.finite_of_hasLeftDual k V
    PrTensorLemmas.preservesColimits_linearCoyoneda_of_finite k V,
  fun hV =>
    have := PrTensorLemmas.finite_of_preservesColimits_linearCoyoneda k V hV
    PrTensorLemmas.nonempty_hasLeftDual_of_finite k V⟩

/-- The cp-rigid category of vector spaces is not rigid: the space of finitely supported
sequences has no right dual. -/
theorem isEmpty_hasRightDual_moduleCat_finsupp :
    IsEmpty (HasRightDual (ModuleCat.of k (ℕ →₀ k))) :=
  ⟨fun _ => PrTensorLemmas.not_finite_finsupp_nat k
    (PrTensorLemmas.finite_of_hasRightDual k (ModuleCat.of k (ℕ →₀ k)))⟩

/-- The space of finitely supported sequences has no left dual either. -/
theorem isEmpty_hasLeftDual_moduleCat_finsupp :
    IsEmpty (HasLeftDual (ModuleCat.of k (ℕ →₀ k))) :=
  ⟨fun _ => PrTensorLemmas.not_finite_finsupp_nat k
    (PrTensorLemmas.finite_of_hasLeftDual k (ModuleCat.of k (ℕ →₀ k)))⟩

/-- Finite-dimensional vector spaces do not form a tensor category in the presentable
setting: the category is not locally presentable, having no infinite coproducts. -/
theorem not_isPrTensor_fgModuleCat : ¬ IsPrTensor k (FGModuleCat.{u} k) := fun h =>
  PrTensorLemmas.not_isLocallyPresentable_fgModuleCat k h.locallyPresentable

/-- Finite-dimensional vector spaces, although rigid, do not form a cp-rigid tensor category
in the presentable setting. -/
theorem not_isCpRigid_fgModuleCat : ¬ IsCpRigid k (FGModuleCat.{u} k) := fun h =>
  not_isPrTensor_fgModuleCat k h.toIsPrTensor

end Vect

section CommAlgebra

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

/-- Modules over a commutative `k`-algebra `R`, with the tensor product over `R`, form a
tensor category in the presentable setting over `k`. -/
theorem moduleCat_isPrTensor_of_algebra : IsPrTensor k (ModuleCat.{u} R) where
  locallyPresentable := PrTensorLemmas.isLocallyPresentable_moduleCat_algebra k R
  monoidalPreadditiveB := inferInstance
  monoidalLinear := PrTensorLemmas.monoidalLinear_moduleCat_algebra k R
  preservesColimits_tensorLeft := PrTensorLemmas.preservesColimits_tensorLeft_moduleCat_commRing
  preservesColimits_tensorRight :=
    PrTensorLemmas.preservesColimits_tensorRight_moduleCat_commRing

/-- Modules over a commutative `k`-algebra `R`, with the tensor product over `R`, form a
cp-rigid tensor category over `k`, whatever the algebra: the algebra generates, and the
compact projective objects are finitely generated projective modules, which have duals. -/
theorem moduleCat_isCpRigid_of_algebra : IsCpRigid k (ModuleCat.{u} R) where
  toIsPrTensor := moduleCat_isPrTensor_of_algebra k R
  hasEnoughCompactProjectives :=
    ⟨inferInstance, PUnit.{u + 1}, fun _ => ModuleCat.of R R,
      fun _ => PrTensorLemmas.preservesColimits_linearCoyoneda_regular k R,
      PrTensorLemmas.colimitsClosure_ofObj_regular_eq_top R⟩
  hasRightDual_of_isCompactProjective :=
    PrTensorLemmas.nonempty_hasRightDual_of_preservesColimits_linearCoyoneda_algebra k
  hasLeftDual_of_isCompactProjective :=
    PrTensorLemmas.nonempty_hasLeftDual_of_preservesColimits_linearCoyoneda_algebra k

/-- A compact projective object of the category of modules over a commutative `k`-algebra
is a finitely generated projective module. -/
theorem finite_and_projective_of_isCompactProjective (V : ModuleCat.{u} R)
    (h : IsCompactProjective k V) : Module.Finite R V ∧ Module.Projective R V :=
  ⟨PrTensorLemmas.finite_of_preservesColimits_linearCoyoneda_algebra k V h,
    PrTensorLemmas.projective_of_preservesColimits_linearCoyoneda_algebra k V h⟩

/-- A finitely generated projective module over a commutative ring has a right dual and a
left dual for the tensor product over the ring. -/
theorem nonempty_hasRightDual_and_hasLeftDual_of_finite_projective (V : ModuleCat.{u} R)
    [Module.Finite R V] [Module.Projective R V] :
    Nonempty (HasRightDual V) ∧ Nonempty (HasLeftDual V) :=
  ⟨PrTensorLemmas.nonempty_hasRightDual_of_finite_projective V,
    PrTensorLemmas.nonempty_hasLeftDual_of_finite_projective V⟩

/-- A cp-rigid tensor category need not have duals for all its compact objects: modules
over the polynomial ring `k[X]` are cp-rigid, and the module `k[X] ⧸ (X)` is a compact
object with neither a right dual nor a left dual. -/
theorem isFinitelyPresentable_and_isEmpty_hasDual_polynomial_quotient :
    IsFinitelyPresentable.{u} (ModuleCat.of (Polynomial k)
        (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)})) ∧
      IsEmpty (HasRightDual (ModuleCat.of (Polynomial k)
        (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)}))) ∧
      IsEmpty (HasLeftDual (ModuleCat.of (Polynomial k)
        (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k)}))) :=
  ⟨PrTensorLemmas.isFinitelyPresentable_quotient_span_singleton _,
    PrTensorLemmas.isEmpty_hasRightDual_quotient_span_singleton _
      (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero) Polynomial.not_isUnit_X,
    PrTensorLemmas.isEmpty_hasLeftDual_quotient_span_singleton _
      (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero) Polynomial.not_isUnit_X⟩

end CommAlgebra

section Action

variable (k : Type u) [Field k]

/-- Vector spaces with an idempotent endomorphism, that is representations on vector spaces
of the two-element monoid `WithZero Unit`, whose elements are `1` and the idempotent `0`,
form a tensor category in the presentable setting for the tensor product of representations. -/
theorem action_withZero_unit_isPrTensor :
    IsPrTensor k (Action (ModuleCat.{u} k) (WithZero Unit)) where
  locallyPresentable := PrTensorLemmas.isLocallyPresentable_action_withZero_unit k
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  preservesColimits_tensorLeft := PrTensorLemmas.preservesColimits_tensorLeft_action_withZero_unit k
  preservesColimits_tensorRight :=
    PrTensorLemmas.preservesColimits_tensorRight_action_withZero_unit k

/-- The representations of the monoid `WithZero Unit` on vector spaces have enough compact
projectives. -/
theorem action_withZero_unit_hasEnoughCompactProjectives :
    HasEnoughCompactProjectives k (Action (ModuleCat.{u} k) (WithZero Unit)) :=
  PrTensorLemmas.hasEnoughCompactProjectives_action_withZero_unit k

/-- A finite-dimensional representation of the monoid `WithZero Unit` on which the idempotent `0`
acts by zero is a compact projective object. -/
theorem isCompactProjective_action_withZero_unit (X : Action (ModuleCat.{u} k) (WithZero Unit))
    [Module.Finite k X.V] (h : X.ρ 0 = 0) : IsCompactProjective k X :=
  PrTensorLemmas.isCompactProjective_of_ρ_zero_eq_zero k X h

/-- A representation of the monoid `WithZero Unit` on which the idempotent `0` acts by zero and
which has a right dual is zero. -/
theorem isZero_of_hasRightDual_action_withZero_unit (X : Action (ModuleCat.{u} k) (WithZero Unit))
    [HasRightDual X] (h : X.ρ 0 = 0) : IsZero X :=
  PrTensorLemmas.isZero_of_hasRightDual_of_ρ_zero_eq_zero k X h

/-- A representation of the monoid `WithZero Unit` on which the idempotent `0` acts by zero and
which has a left dual is zero. -/
theorem isZero_of_hasLeftDual_action_withZero_unit (X : Action (ModuleCat.{u} k) (WithZero Unit))
    [HasLeftDual X] (h : X.ρ 0 = 0) : IsZero X :=
  PrTensorLemmas.isZero_of_hasLeftDual_of_ρ_zero_eq_zero k X h

/-- The representations of the monoid `WithZero Unit` on vector spaces, a tensor category in the
presentable setting with enough compact projectives, are not cp-rigid: the line on which
the idempotent acts by zero is a compact projective object without dual. -/
theorem not_isCpRigid_action_withZero_unit :
    ¬ IsCpRigid k (Action (ModuleCat.{u} k) (WithZero Unit)) := by
  intro h
  obtain ⟨X, hX, hR, -⟩ :=
    PrTensorLemmas.exists_isCompactProjective_isEmpty_hasDual_action_withZero_unit k
  obtain ⟨d⟩ := h.hasRightDual_of_isCompactProjective X hX
  exact hR.false d

/-- Small colimits do not replace local presentability: the representations on vector spaces of
the free monoid on the type of all small types have small colimits and a bilinear tensor product
that preserves them in each variable, but no small family of them generates. They do not form a
tensor category in the presentable setting. -/
theorem not_isPrTensor_action_freeMonoid :
    ¬ IsPrTensor k (Action (ModuleCat.{u} k) (FreeMonoid (Type u))) := fun h =>
  PrTensorLemmas.not_isLocallyPresentable_action_freeMonoid k h.locallyPresentable

end Action

section OneSidedDuals

variable (k : Type u) [Field k]

/-- Functors from the unbounded monotone maps `ℕ → ℕ` to vector spaces form, with Day
convolution, a tensor category in the presentable setting with enough compact projectives
in which every compact projective object has a right dual. Here the monotone maps are a
monoidal preorder: the tensor product is composition, and there is a map `f ⟶ g` when
`g n ≤ f n` for every `n`. -/
theorem monotoneDay_isPrTensor_and_hasRightDual :
    IsPrTensor k (PrTensorLemmas.MonotoneDay k) ∧
      HasEnoughCompactProjectives k (PrTensorLemmas.MonotoneDay k) ∧
      ∀ x : PrTensorLemmas.MonotoneDay k, IsCompactProjective k x → Nonempty (HasRightDual x) :=
  ⟨{  locallyPresentable := PrTensorLemmas.isLocallyPresentable_monotoneDay k
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance
      preservesColimits_tensorLeft := PrTensorLemmas.preservesColimits_tensorLeft_monotoneDay k
      preservesColimits_tensorRight :=
        PrTensorLemmas.preservesColimits_tensorRight_monotoneDay k },
    PrTensorLemmas.hasEnoughCompactProjectives_monotoneDay k,
    PrTensorLemmas.nonempty_hasRightDual_of_isCompactProjective_monotoneDay k⟩

/-- Right duals of the compact projective objects do not suffice for cp-rigidity: the
functors from the unbounded monotone maps `ℕ → ℕ` to vector spaces, with Day convolution,
are not cp-rigid. The functor corepresented by the successor map is compact projective and
has no left dual, since the successor map has no upper adjoint. -/
theorem not_isCpRigid_monotoneDay : ¬ IsCpRigid k (PrTensorLemmas.MonotoneDay k) := by
  intro h
  obtain ⟨x, hx, hl⟩ :=
    PrTensorLemmas.exists_isCompactProjective_isEmpty_hasLeftDual_monotoneDay k
  obtain ⟨d⟩ := h.hasLeftDual_of_isCompactProjective x hx
  exact hl.false d

/-- With the tensor product of the unbounded monotone maps reversed, the functors to vector
spaces form, with Day convolution, a tensor category in the presentable setting with enough
compact projectives in which every compact projective object has a left dual. -/
theorem monotoneDayMop_isPrTensor_and_hasLeftDual :
    IsPrTensor k (PrTensorLemmas.MonotoneDayMop k) ∧
      HasEnoughCompactProjectives k (PrTensorLemmas.MonotoneDayMop k) ∧
      ∀ x : PrTensorLemmas.MonotoneDayMop k, IsCompactProjective k x →
        Nonempty (HasLeftDual x) :=
  ⟨{  locallyPresentable := PrTensorLemmas.isLocallyPresentable_monotoneDayMop k
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance
      preservesColimits_tensorLeft :=
        PrTensorLemmas.preservesColimits_tensorLeft_monotoneDayMop k
      preservesColimits_tensorRight :=
        PrTensorLemmas.preservesColimits_tensorRight_monotoneDayMop k },
    PrTensorLemmas.hasEnoughCompactProjectives_monotoneDayMop k,
    PrTensorLemmas.nonempty_hasLeftDual_of_isCompactProjective_monotoneDayMop k⟩

/-- Left duals of the compact projective objects do not suffice for cp-rigidity either: with
the tensor product of the unbounded monotone maps reversed, the functors to vector spaces
are not cp-rigid. The functor corepresented by the successor map is compact projective and
has no right dual. -/
theorem not_isCpRigid_monotoneDayMop : ¬ IsCpRigid k (PrTensorLemmas.MonotoneDayMop k) := by
  intro h
  obtain ⟨x, hx, hr⟩ :=
    PrTensorLemmas.exists_isCompactProjective_isEmpty_hasRightDual_monotoneDayMop k
  obtain ⟨d⟩ := h.hasRightDual_of_isCompactProjective x hx
  exact hr.false d

end OneSidedDuals

section General

variable (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A]

/-- In a tensor category in the presentable setting the tensor product is additive and
`k`-linear in the second variable. -/
theorem whiskerLeft_smul_add [IsPrTensor k A] (x : A) {y z : A} (a : k) (f g : y ⟶ z) :
    x ◁ (a • f + g) = a • x ◁ f + x ◁ g := by
  have h1 : MonoidalPreadditive A := IsPrTensor.monoidalPreadditiveB k
  have h2 : MonoidalLinear k A := IsPrTensor.monoidalLinear
  rw [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul]

/-- In a tensor category in the presentable setting the tensor product is additive and
`k`-linear in the first variable. -/
theorem smul_add_whiskerRight [IsPrTensor k A] (x : A) {y z : A} (a : k) (f g : y ⟶ z) :
    (a • f + g) ▷ x = a • f ▷ x + g ▷ x := by
  have h1 : MonoidalPreadditive A := IsPrTensor.monoidalPreadditiveB k
  have h2 : MonoidalLinear k A := IsPrTensor.monoidalLinear
  rw [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight]

/-- In a tensor category in the presentable setting the tensor product with a fixed object
sends a coproduct to a coproduct. -/
theorem nonempty_isColimit_tensorLeft_mapCocone [IsPrTensor k A] (x : A) {ι : Type u}
    {S : ι → A} (c : Cofan S) (hc : IsColimit c) :
    Nonempty (IsColimit ((tensorLeft x).mapCocone c)) := by
  have := IsPrTensor.preservesColimits_tensorLeft (k := k) x
  exact ⟨isColimitOfPreserves (tensorLeft x) hc⟩

/-- In a tensor category in the presentable setting the tensor product with a fixed object
on the right sends a coproduct to a coproduct. -/
theorem nonempty_isColimit_tensorRight_mapCocone [IsPrTensor k A] (x : A) {ι : Type u}
    {S : ι → A} (c : Cofan S) (hc : IsColimit c) :
    Nonempty (IsColimit ((tensorRight x).mapCocone c)) := by
  have := IsPrTensor.preservesColimits_tensorRight (k := k) x
  exact ⟨isColimitOfPreserves (tensorRight x) hc⟩

/-- Given a Deligne–Kelly product `T : A × A → P` of a locally presentable linear monoidal
category `A` with itself, `A` is a tensor category in the presentable setting exactly when its
tensor product is, up to isomorphism, the composite of `T` with a cocontinuous linear functor
`P ⥤ A`: the definition by a cocontinuous functor out of the Deligne–Kelly product. -/
theorem isPrTensor_iff_of_isDeligneKellyProduct [IsLocallyPresentable.{u} A] {P : Type (u + 1)}
    [Category.{u} P] [Preadditive P] [Linear k P] (T : A ⥤ A ⥤ P)
    (hT : IsDeligneKellyProduct k T) :
    IsPrTensor k A ↔ ∃ G : P ⥤ A, IsCocontinuousLinear k G ∧
      Nonempty (T ⋙ (Functor.whiskeringRight A P A).obj G ≅ curriedTensor A) := by
  constructor
  · intro h
    have h1 : MonoidalPreadditive A := IsPrTensor.monoidalPreadditiveB k
    have h2 : MonoidalLinear k A := IsPrTensor.monoidalLinear
    have hbil : IsCocontinuousBilinear k (curriedTensor A) :=
      ⟨fun x => ⟨inferInstanceAs (tensorLeft x).Additive,
          inferInstanceAs ((tensorLeft x).Linear k),
          IsPrTensor.preservesColimits_tensorLeft (k := k) x⟩,
        fun y => ⟨inferInstanceAs (tensorRight y).Additive,
          inferInstanceAs ((tensorRight y).Linear k),
          IsPrTensor.preservesColimits_tensorRight (k := k) y⟩⟩
    have := hT.isEquivalence A
    let F := postcompBilinear k A T hT.isCocontinuousBilinear
    let X : (cocontinuousBilinear k A A A).FullSubcategory := ⟨curriedTensor A, hbil⟩
    exact ⟨(F.objPreimage X).obj, (F.objPreimage X).property,
      ⟨(cocontinuousBilinear k A A A).ι.mapIso (F.objObjPreimageIso X)⟩⟩
  · rintro ⟨G, ⟨hG1, hG2, hG3⟩, ⟨e⟩⟩
    have hiso : ∀ {F F' : A ⥤ A} (_ : F ≅ F'), IsCocontinuousLinear k F →
        IsCocontinuousLinear k F' := fun e ⟨h1, h2, h3⟩ =>
      ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩
    have hl : ∀ x : A, IsCocontinuousLinear k (tensorLeft x) := fun x => by
      obtain ⟨h1, h2, h3⟩ := hT.isCocontinuousBilinear.1 x
      exact hiso (e.app x)
        (⟨inferInstance, inferInstance, inferInstance⟩ : IsCocontinuousLinear k (T.obj x ⋙ G))
    have hr : ∀ y : A, IsCocontinuousLinear k (tensorRight y) := fun y => by
      obtain ⟨h1, h2, h3⟩ := hT.isCocontinuousBilinear.2 y
      exact hiso (((flipFunctor A A A).mapIso e).app y)
        (⟨inferInstance, inferInstance, inferInstance⟩ :
          IsCocontinuousLinear k (T.flip.obj y ⋙ G))
    have hmp : MonoidalPreadditive A :=
      { whiskerLeft_zero := fun {x y z} => have := (hl x).1; (tensorLeft x).map_zero y z
        zero_whiskerRight := fun {x y z} => have := (hr x).1; (tensorRight x).map_zero y z
        whiskerLeft_add := fun {x y z} f g => have := (hl x).1; (tensorLeft x).map_add
        add_whiskerRight := fun {x y z} f g => have := (hr x).1; (tensorRight x).map_add }
    exact
      { locallyPresentable := inferInstance
        monoidalPreadditiveB := hmp
        monoidalLinear :=
          { whiskerLeft_smul := fun x {y z} a f =>
              have := (hl x).1
              have := (hl x).2.1
              (tensorLeft x).map_smul a f
            smul_whiskerRight := fun a {x y} f z =>
              have := (hr z).1
              have := (hr z).2.1
              (tensorRight z).map_smul a f }
        preservesColimits_tensorLeft := fun x => (hl x).2.2
        preservesColimits_tensorRight := fun y => (hr y).2.2 }

/-- A cp-rigid tensor category is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_of_isCpRigid [IsCpRigid k A] :
    IsLocallyFinitelyPresentable.{u} A := by
  obtain ⟨hcolim, ι, G, hG, hclosure⟩ :=
    IsCpRigid.hasEnoughCompactProjectives (k := k) (A := A)
  exact PrTensorLemmas.isLocallyFinitelyPresentable_of_colimitsClosure_eq_top k G hG hclosure

/-- Definition-Proposition 1.3 of the source, conditions (1) and (2): a tensor category in
the presentable setting is cp-rigid exactly when it is cocomplete and generated under small
colimits by a small family of compact projective objects each of which has a right dual and
a left dual. -/
theorem isCpRigid_iff_exists_generators [IsPrTensor k A] :
    IsCpRigid k A ↔ HasColimitsOfSize.{u, u} A ∧ ∃ (ι : Type u) (G : ι → A),
      (∀ i, IsCompactProjective k (G i)) ∧
        (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤ ∧
        ∀ i, Nonempty (HasRightDual (G i)) ∧ Nonempty (HasLeftDual (G i)) := by
  constructor
  · intro h
    obtain ⟨hcolim, ι, G, hG, hclosure⟩ := h.hasEnoughCompactProjectives
    exact ⟨hcolim, ι, G, hG, hclosure, fun i =>
      ⟨h.hasRightDual_of_isCompactProjective _ (hG i),
        h.hasLeftDual_of_isCompactProjective _ (hG i)⟩⟩
  · rintro ⟨hcolim, ι, G, hG, hclosure, hdual⟩
    have : MonoidalPreadditive A := IsPrTensor.monoidalPreadditiveB k
    exact
      { hasEnoughCompactProjectives := ⟨hcolim, ι, G, hG, hclosure⟩
        hasRightDual_of_isCompactProjective :=
          PrTensorLemmas.nonempty_hasRightDual_of_colimitsClosure_eq_top k G hclosure
            (fun i => (hdual i).1)
        hasLeftDual_of_isCompactProjective :=
          PrTensorLemmas.nonempty_hasLeftDual_of_colimitsClosure_eq_top k G hclosure
            (fun i => (hdual i).2) }

/-- A tensor category in the presentable setting with enough compact projectives in which
all compact objects have duals is cp-rigid: compact projective objects are compact. -/
theorem isCpRigid_of_forall_isFinitelyPresentable [IsPrTensor k A]
    (h1 : HasEnoughCompactProjectives k A)
    (h2 : ∀ x : A, IsFinitelyPresentable.{u} x →
      Nonempty (HasRightDual x) ∧ Nonempty (HasLeftDual x)) : IsCpRigid k A where
  hasEnoughCompactProjectives := h1
  hasRightDual_of_isCompactProjective x hx :=
    (h2 x (PrTensorLemmas.isFinitelyPresentable_of_preservesColimits_linearCoyoneda k x hx)).1
  hasLeftDual_of_isCompactProjective x hx :=
    (h2 x (PrTensorLemmas.isFinitelyPresentable_of_preservesColimits_linearCoyoneda k x hx)).2

/-- In a cp-rigid tensor category the tensor product of two compact projective objects has a
right dual and a left dual. -/
theorem nonempty_hasDual_tensor_of_isCpRigid [IsCpRigid k A] {x y : A}
    (hx : IsCompactProjective k x) (hy : IsCompactProjective k y) :
    Nonempty (HasRightDual (x ⊗ y)) ∧ Nonempty (HasLeftDual (x ⊗ y)) := by
  obtain ⟨_⟩ := IsCpRigid.hasRightDual_of_isCompactProjective (k := k) x hx
  obtain ⟨_⟩ := IsCpRigid.hasRightDual_of_isCompactProjective (k := k) y hy
  obtain ⟨_⟩ := IsCpRigid.hasLeftDual_of_isCompactProjective (k := k) x hx
  obtain ⟨_⟩ := IsCpRigid.hasLeftDual_of_isCompactProjective (k := k) y hy
  exact ⟨⟨hasRightDualTensor⟩, ⟨hasLeftDualTensor⟩⟩

/-- In a cp-rigid tensor category the tensor product with a compact projective object is both a
left adjoint and a right adjoint: its adjoints are the tensor products with the two duals. -/
theorem isLeftAdjoint_and_isRightAdjoint_tensorLeft_of_isCpRigid [IsCpRigid k A] (x : A)
    (hx : IsCompactProjective k x) :
    (tensorLeft x).IsLeftAdjoint ∧ (tensorLeft x).IsRightAdjoint := by
  obtain ⟨hr⟩ := IsCpRigid.hasRightDual_of_isCompactProjective (k := k) x hx
  obtain ⟨hl⟩ := IsCpRigid.hasLeftDual_of_isCompactProjective (k := k) x hx
  exact ⟨(tensorLeftAdjunction (ᘁx) x).isLeftAdjoint, (tensorLeftAdjunction x xᘁ).isRightAdjoint⟩

/-- A cartesian monoidal structure, with the categorical product as tensor product, on a
linear category with a nonzero object never gives a tensor category in the presentable
setting: the product with a nonzero object does not send zero maps to zero maps. So vector
spaces with the direct sum as monoidal product do not form one. -/
theorem not_isPrTensor_of_cartesianMonoidalCategory (B : Type (u + 1)) [Category.{u} B]
    [Preadditive B] [Linear k B] [CartesianMonoidalCategory B] (x : B) (hx : ¬ IsZero x) :
    ¬ IsPrTensor k B := fun h =>
  hx ((IsZero.iff_id_eq_zero x).2 (PrTensorLemmas.id_eq_zero_of_cartesian_whiskerLeft_zero x x
    (@MonoidalPreadditive.whiskerLeft_zero _ _ _ _ h.monoidalPreadditiveB _ _ _)))

end General

end PrTensor
