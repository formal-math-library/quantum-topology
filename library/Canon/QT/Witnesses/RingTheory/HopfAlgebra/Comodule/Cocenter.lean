import Canon.RingTheory.HopfAlgebra.Comodule.Cocenter
import Canon.RingTheory.HopfAlgebra.Comodule.Cocenter.Sanity
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Presentable.StrongGenerator

noncomputable section

namespace QT.Witnesses.RingTheory.HopfAlgebra.Comodule.Cocenter

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite

universe u

section ModuleCat

variable (k : Type u) [CommRing k]

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- `Hom(k, -) ≅ forget` on `ModuleCat k`, as `Type`-valued functors. -/
def coyonedaUnitIso :
    coyoneda.obj (op (ModuleCat.of k k)) ≅ forget (ModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun M => (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k M)).toEquiv.toIso)
    (by intros; rfl)

/-- `k` is finitely presentable (compact) in `ModuleCat k`: `Hom(k, -) ≅ forget` preserves
filtered colimits. -/
theorem isFinitelyPresentable_self : IsFinitelyPresentable.{u} (ModuleCat.of k k) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (coyonedaUnitIso k).symm⟩

/-- `{k}` is separating in `ModuleCat k` (a map is determined by its values). -/
theorem isSeparating_singleton_self :
    (ObjectProperty.singleton (ModuleCat.of k k)).IsSeparating := by
  intro X Y f g hfg
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have h1 : f.hom (LinearMap.toSpanSingleton k X x 1) =
      g.hom (LinearMap.toSpanSingleton k X x 1) :=
    congrArg (fun h : ModuleCat.of k k ⟶ Y => h.hom 1)
      (hfg _ ((ObjectProperty.singleton_iff _ _).2 rfl)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k X x)))
  rwa [LinearMap.toSpanSingleton_apply_one] at h1

/-- `k` is a strong generator of `ModuleCat k`: a monomorphism through which every map out of
`k` factors is surjective, hence an isomorphism. -/
theorem isStrongGenerator_singleton_self :
    (ObjectProperty.singleton (ModuleCat.of k k)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨isSeparating_singleton_self k, fun X Y i _ hi => ?_⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(ModuleCat.mono_iff_injective i).1 inferInstance, fun y => ?_⟩
  obtain ⟨f, hf⟩ := hi _ ((ObjectProperty.singleton_iff _ _).2 rfl)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k Y y))
  refine ⟨f.hom 1, ?_⟩
  show i.hom (f.hom 1) = y
  exact (congrArg (fun g : ModuleCat.of k k ⟶ Y => g.hom 1) hf).trans
    (LinearMap.toSpanSingleton_apply_one k Y y)

/-- `ModuleCat k` is locally finitely presentable: it is cocomplete and `k` is a strong generator
consisting of finitely presentable objects (Adámek–Rosický, Theorem 1.20). -/
theorem moduleCat_isLocallyFinitelyPresentable :
    IsCardinalLocallyPresentable (ModuleCat.{u} k) Cardinal.aleph0.{u} :=
  (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (ModuleCat.{u} k)
    Cardinal.aleph0.{u}).2
    ⟨ObjectProperty.singleton (ModuleCat.of k k), inferInstance,
      isStrongGenerator_singleton_self k,
      ObjectProperty.singleton_le_iff.2 (isFinitelyPresentable_self k)⟩

/-- `ModuleCat k` is locally presentable (the hypothesis the Sanity file's `Pr.moduleCat`
carries). -/
instance moduleCat_isLocallyPresentable : IsLocallyPresentable.{u} (ModuleCat.{u} k) where
  exists_cardinal :=
    ⟨_, Cardinal.fact_isRegular_aleph0, moduleCat_isLocallyFinitelyPresentable k⟩

end ModuleCat

section Trace

open _root_.CategoryTheory.MonoidalCategory

/-- Model: `Tr(Vect_ℚ) = Vect_ℚ`. The identity 1-morphism of `Vect_ℚ = ModuleCat ℚ` in `Pr ℚ`,
with the symmetry `β` as cyclicity isomorphism, is a categorical trace: the Sanity file's
`Pr.CategoricalTrace.moduleCat ℚ`, closed by the instance `moduleCat_isLocallyPresentable ℚ`. -/
def vectRatTrace : Pr.CategoricalTrace (Pr.moduleCat ℚ) :=
  Pr.CategoricalTrace.moduleCat ℚ

/-- The trace category of `Vect_ℚ` is `Vect_ℚ` itself. -/
theorem vectRatTrace_pt : vectRatTrace.pt = Pr.moduleCat ℚ :=
  rfl

/-- The universal trace functor `Vect_ℚ → Tr(Vect_ℚ)` is the identity 1-morphism. -/
theorem vectRatTrace_tr : vectRatTrace.tr = 𝟙 (Pr.moduleCat ℚ) :=
  rfl

/-- Its cyclicity isomorphism at `(X, Y)` is the symmetry `β_{X,Y}` (on pure tensors
`x ⊗ y ↦ y ⊗ x`, the flip; on `X = Y = ℚ²` not the identity). -/
theorem vectRatTrace_cyc_hom (X Y : Pr.moduleCat ℚ) :
    (vectRatTrace.trace.cyc X Y).hom = (β_ X Y).hom :=
  rfl

end Trace

end QT.Witnesses.RingTheory.HopfAlgebra.Comodule.Cocenter
