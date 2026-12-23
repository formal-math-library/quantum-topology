import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.TangleGeneral.Local.Proofs.Basic
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Closure properties of local maps of multi-simplicial spaces

A monomorphism is local exactly when it lifts against the restrictions of cotensors of targets
along monomorphisms.  This gives closure under cobase change, retracts and composites.

The file adapts `CobordismLow.Structured.Proofs.Local.Basic` from diagrams with a monoidal direction
to diagrams in `N` directions alone, with injectively fibrant targets.

## Main results

* `TangleGeneral.Local.IsLocal.llp`, `isLocal_of_llp`: locality as a lifting property.
* `TangleGeneral.Local.IsLocal.of_isPushout`: cobase change of local monomorphisms.
* `TangleGeneral.Local.IsLocal.pushout_map`: local maps of spans induce a local map.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace TangleGeneral.Local

variable {k : ℕ} {Z X Y W X' Y' : Diagram k}

/-- Mapping spaces into a target are Kan complexes. -/
theorem IsTarget.kanComplex_mapSpace (hZ : IsTarget Z) (X : Diagram k) :
    SSet.KanComplex (Canon.mapSpace X Z) :=
  Canon.mapSpace.kanComplex hZ.fibrant

/-- Restriction along a monomorphism into a target is a fibration. -/
theorem IsTarget.fibration_precomp (hZ : IsTarget Z) (α : X ⟶ Y) [Mono α] :
    Fibration (Canon.mapSpace.precomp α Z) :=
  Canon.mapSpace.fibration_precomp α hZ.fibrant

/-- Levelwise weak equivalences are local. -/
theorem isLocal_of_levelwise {α : X ⟶ Y} (h : ∀ K, Canon.IsWeakEquivalence (α.app K)) :
    IsLocal α :=
  fun _ hZ ↦ Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise h hZ.fibrant

/-- Isomorphisms are local. -/
theorem isLocal_of_isIso (α : X ⟶ Y) [IsIso α] : IsLocal α :=
  isLocal_of_levelwise fun _ ↦ Canon.IsWeakEquivalence.of_isIso _

/-- Composites of local maps are local. -/
theorem IsLocal.comp {α : X ⟶ Y} {β : Y ⟶ W} (hα : IsLocal α) (hβ : IsLocal β) :
    IsLocal (α ≫ β) := fun C hC ↦ by
  rw [Canon.mapSpace.precomp_comp]
  exact (hβ C hC).comp (hα C hC)

/-- The second factor of a local composite is local when the first is. -/
theorem IsLocal.of_comp_left {α : X ⟶ Y} {β : Y ⟶ W} (hα : IsLocal α)
    (h : IsLocal (α ≫ β)) : IsLocal β := fun C hC ↦ by
  have := h C hC
  rwa [Canon.mapSpace.precomp_comp,
    Canon.IsWeakEquivalence.comp_iff_left (hα C hC)] at this

/-- The first factor of a local composite is local when the second is. -/
theorem IsLocal.of_comp_right {α : X ⟶ Y} {β : Y ⟶ W} (hβ : IsLocal β)
    (h : IsLocal (α ≫ β)) : IsLocal α := fun C hC ↦ by
  have := h C hC
  rwa [Canon.mapSpace.precomp_comp,
    Canon.IsWeakEquivalence.comp_iff_right (hβ C hC)] at this

/-- In a commutative square with local sides, the fourth map is local when the opposite one is. -/
theorem IsLocal.of_square {a : X ⟶ Y} {b : X' ⟶ Y'} {u : X ⟶ X'} {v : Y ⟶ Y'}
    (w : a ≫ v = u ≫ b) (hu : IsLocal u) (hv : IsLocal v) (ha : IsLocal a) : IsLocal b :=
  hu.of_comp_left (w ▸ ha.comp hv)

/-- Maps isomorphic as arrows to local maps are local. -/
theorem IsLocal.of_arrowIso {a : X ⟶ Y} {b : X' ⟶ Y'} (h : IsLocal a)
    (e : Arrow.mk a ≅ Arrow.mk b) : IsLocal b :=
  IsLocal.of_square (e.hom.w.symm : a ≫ e.hom.right = e.hom.left ≫ b)
    (have : IsIso e.hom.left := inferInstanceAs (IsIso (Arrow.leftFunc.map e.hom));
      isLocal_of_isIso _)
    (have : IsIso e.hom.right := inferInstanceAs (IsIso (Arrow.rightFunc.map e.hom));
      isLocal_of_isIso _) h

/-- The restrictions along monomorphisms of cotensors of targets, against which local
monomorphisms lift. -/
inductive IsLocalityTest : ∀ ⦃U V : Diagram k⦄, (U ⟶ V) → Prop where
  | intro (C : Diagram k) (hC : IsTarget C)
      (B L : SSet.{0}) (i : B ⟶ L) [Mono i] :
      IsLocalityTest (Functor.whiskerLeft C (MonoidalClosed.pre i))

/-- The tests as a property of maps. -/
def localityTests : MorphismProperty (Diagram k) := IsLocalityTest

/-- A map with the lifting property against the tests is local. -/
theorem isLocal_of_llp {α : X ⟶ Y} (h : localityTests.llp α) : IsLocal α :=
  fun C hC ↦ .of_rlp fun _ _ i hi ↦
    (Canon.mapSpace.hasLiftingProperty_precomp_iff i α).2
      (h _ (have : Mono i := hi; .intro C hC _ _ i))

/-- Restriction along a local monomorphism is a trivial fibration. -/
theorem IsLocal.rlp_precomp {α : X ⟶ Y} [Mono α] (h : IsLocal α) {C : Diagram k} (hC : IsTarget C) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (Canon.mapSpace.precomp α C) :=
  have := hC.fibration_precomp α
  have := hC.kanComplex_mapSpace X
  (h C hC).rlp_of_fibration

/-- A local monomorphism has the lifting property against the tests. -/
theorem IsLocal.llp {α : X ⟶ Y} [Mono α] (h : IsLocal α) : localityTests.llp α := by
  rintro _ _ _ ⟨C, hC, _, _, i⟩
  exact (Canon.mapSpace.hasLiftingProperty_precomp_iff i α).1 (h.rlp_precomp hC i ‹_›)

/-- The cobase change of a local monomorphism is local. -/
theorem IsLocal.of_isPushout {P Q R S : Diagram k} {a : P ⟶ Q} {b : P ⟶ R}
    {c : Q ⟶ S} {d : R ⟶ S} (sq : IsPushout a b c d) [Mono b] (hb : IsLocal b) : IsLocal c :=
  isLocal_of_llp (MorphismProperty.of_isPushout sq hb.llp)

/-- A map of pushout squares along monomorphisms which is local at three corners is local at the
fourth. -/
theorem IsLocal.pushout_map {P Q R S P' Q' R' S' : Diagram k} {a : P ⟶ Q}
    {b : P ⟶ R} {c : Q ⟶ S} {d : R ⟶ S} {a' : P' ⟶ Q'} {b' : P' ⟶ R'} {c' : Q' ⟶ S'}
    {d' : R' ⟶ S'} (sq : IsPushout a b c d) (sq' : IsPushout a' b' c' d') [Mono b] [Mono b']
    {p : P ⟶ P'} {q : Q ⟶ Q'} {r : R ⟶ R'} {s : S ⟶ S'} (wa : a ≫ q = p ≫ a')
    (wb : b ≫ r = p ≫ b') (wc : c ≫ s = q ≫ c') (wd : d ≫ s = r ≫ d') (hp : IsLocal p)
    (hq : IsLocal q) (hr : IsLocal r) : IsLocal s := fun C hC ↦ by
  let pre {U V : Diagram k} (f : U ⟶ V) := Canon.mapSpace.precomp f C
  have := hC.fibration_precomp b
  have := hC.fibration_precomp b'
  have := hC.kanComplex_mapSpace P
  have := hC.kanComplex_mapSpace P'
  have := hC.kanComplex_mapSpace Q
  have := hC.kanComplex_mapSpace Q'
  have h₁ := (Canon.mapSpace.isPullback_precomp sq C).flip
  have h₂ := (Canon.mapSpace.isPullback_precomp sq' C).flip
  have w₁ : pre b' ≫ pre p = pre r ≫ pre b := by
    simp only [pre, ← Canon.mapSpace.precomp_comp, wb]
  have w₂ : pre a' ≫ pre p = pre q ≫ pre a := by
    simp only [pre, ← Canon.mapSpace.precomp_comp, wa]
  have hm := Canon.IsWeakEquivalence.pullback_map w₁ w₂ (hr C hC)
    (hq C hC) (hp C hC)
  have e : pre s ≫ h₁.isoPullback.hom = h₂.isoPullback.hom ≫
      pullback.map _ _ _ _ (pre r) (pre q) (pre p) w₁ w₂ := by
    apply pullback.hom_ext <;>
      simp only [pre, pullback.map, Category.assoc, IsPullback.isoPullback_hom_fst,
        IsPullback.isoPullback_hom_snd, pullback.lift_fst, pullback.lift_snd,
        IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
        ← Canon.mapSpace.precomp_comp, wc, wd]
  have h := (Canon.IsWeakEquivalence.of_isIso h₂.isoPullback.hom).comp hm
  rw [← e] at h
  exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)).1 h

end TangleGeneral.Local
