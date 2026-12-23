import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.LoopingCell
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Mathlib.CategoryTheory.Limits.Types.Multicoequalizer

/-!
# Coherent transformations out of unions of subfunctors

Homotopy coherent transformations out of a union of two subfunctors of a diagram of sets are the
pairs of those out of the two parts which agree on the intersection, and restriction to a smaller
part is a fibration when the target has Kan levels. So weak contractibility for the parts and
their intersection gives it for the union.

## Main results

* `TangleGeneral.Coherent.isPullback_precomp_sup`
* `TangleGeneral.Coherent.isWeakEquivalence_toUnit_sup`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open CartesianMonoidalCategory (toUnit toUnit_unique)
open SSet.modelCategoryQuillen

universe u

noncomputable section

namespace TangleGeneral.Coherent

variable {D : Type} [SmallCategory D] {P : D ⥤ Type u} {G : D ⥤ SSet.{u}}

/-- The diagram of discrete simplicial sets on a subfunctor. -/
abbrev part (A : Subfunctor P) : D ⥤ SSet.{u} :=
  A.toFunctor ⋙ discrete

/-- The inclusion of a smaller part in a larger one. -/
abbrev incl {A B : Subfunctor P} (h : A ≤ B) : part A ⟶ part B :=
  Functor.whiskerRight (Subfunctor.homOfLe h) discrete

/-- The inclusions of the parts are monomorphisms. -/
theorem mono_incl {A B : Subfunctor P} (h : A ≤ B) : Mono (incl h) := by
  have (d : D) : Mono ((incl h).app d) := by
    have (l : SimplexCategoryᵒᵖ) : Mono (((incl h).app d).app l) :=
      (mono_iff_injective _).2 fun _ _ e ↦ Subtype.ext (congrArg (fun y ↦ y.1) e :)
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- A union is the pushout of its parts along their intersection. -/
theorem isPushout_sup (A B : Subfunctor P) :
    IsPushout (incl (inf_le_left : A ⊓ B ≤ A)) (incl (inf_le_right : A ⊓ B ≤ B))
      (incl (le_sup_left : A ≤ A ⊔ B)) (incl (le_sup_right : B ≤ A ⊔ B)) := by
  have := (constLimAdj (C := Type u) (J := SimplexCategoryᵒᵖ)).leftAdjoint_preservesColimits.{0, 0}
  refine IsPushout.of_forall_isPushout_app fun d ↦ ?_
  exact (Types.isPushout_of_bicartSq (⟨rfl, rfl⟩ :
    Lattice.BicartSq ((A ⊓ B).obj d) (A.obj d) (B.obj d) ((A ⊔ B).obj d))).map discrete

/-- Transformations out of a union are pairs agreeing on the intersection. -/
theorem isPullback_precomp_sup (A B : Subfunctor P) :
    IsPullback (coherentNat.precomp (incl (le_sup_left : A ≤ A ⊔ B)) G)
      (coherentNat.precomp (incl (le_sup_right : B ≤ A ⊔ B)) G)
      (coherentNat.precomp (incl (inf_le_left : A ⊓ B ≤ A)) G)
      (coherentNat.precomp (incl (inf_le_right : A ⊓ B ≤ B)) G) :=
  (Canon.mapSpace.isPullback_precomp (isPushout_sup A B)
    (Canon.InjectiveReplacement.obj G)).of_iso
    (Bridge.coherentNatIso _ G).symm (Bridge.coherentNatIso _ G).symm
    (Bridge.coherentNatIso _ G).symm (Bridge.coherentNatIso _ G).symm
    (by simp [Bridge.precomp_eq]) (by simp [Bridge.precomp_eq])
    (by simp [Bridge.precomp_eq]) (by simp [Bridge.precomp_eq])

/-- **Contractibility for a union.** If the transformations out of two parts and out of their
intersection are weakly contractible, so are those out of the union. -/
theorem isWeakEquivalence_toUnit_sup (hG : ∀ d, SSet.KanComplex (G.obj d)) {A B : Subfunctor P}
    (hA : HigherCat.IsWeakEquivalence (toUnit (coherentNat (part A) G)))
    (hB : HigherCat.IsWeakEquivalence (toUnit (coherentNat (part B) G)))
    (hAB : HigherCat.IsWeakEquivalence (toUnit (coherentNat (part (A ⊓ B)) G))) :
    HigherCat.IsWeakEquivalence (toUnit (coherentNat (part (A ⊔ B)) G)) := by
  have := Bridge.kanComplex_coherentNat (part B) hG
  have := Bridge.kanComplex_coherentNat (part (A ⊓ B)) hG
  have := mono_incl (inf_le_left : A ⊓ B ≤ A)
  have := Bridge.fibration_precomp (incl (inf_le_left : A ⊓ B ≤ A)) hG
  have hg : HigherCat.IsWeakEquivalence
      (coherentNat.precomp (incl (inf_le_right : A ⊓ B ≤ B)) G) :=
    hAB.of_comp_right (by rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]; exact hB)
  have h := (Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isPullback
    ((Bridge.isWeakEquivalence_iff _).2 hg) (isPullback_precomp_sup (G := G) A B))
  rw [← toUnit_unique (coherentNat.precomp (incl (le_sup_left : A ≤ A ⊔ B)) G ≫ toUnit _)
    (toUnit _)]
  exact h.comp hA

/-- The transformations out of an empty part are weakly contractible. -/
theorem isWeakEquivalence_toUnit_of_forall_notMem {A : Subfunctor P}
    (hA : ∀ d x, x ∉ A.obj d) :
    HigherCat.IsWeakEquivalence (toUnit (coherentNat (part A) G)) := by
  have hext {K : SSet.{u}} (φ ψ : K ⟶ coherentNat (part A) G) : φ = ψ := by
    ext Δ y
    refine Subtype.ext ?_
    funext n σ
    ext m ⟨p, _⟩
    exact (hA _ _ p.2).elim
  let e : part A ⟶ G :=
    { app := fun d ↦
        { app := fun l ↦ ↾fun x : A.obj d ↦ (hA _ _ x.2).elim
          naturality := fun _ _ _ ↦ by ext x; exact (hA _ _ x.2).elim }
      naturality := fun _ _ _ ↦ by ext l x; exact (hA _ _ x.2).elim }
  have : IsIso (toUnit (coherentNat (part A) G)) :=
    ⟨SSet.const (coherentNat.ofNatTrans e), hext _ _, toUnit_unique _ _⟩
  exact isWeakEquivalence_of_isIso _

/-- A part with a universal element over a weakly contractible level has weakly contractible
transformations. -/
theorem isWeakEquivalence_toUnit_of_universalElement {A : Subfunctor P} {c : D}
    (w : UniversalElement A.toFunctor c) (hc : HigherCat.IsWeakEquivalence (toUnit (G.obj c))) :
    HigherCat.IsWeakEquivalence (toUnit (coherentNat (part A) G)) := by
  rw [← toUnit_unique (coherentNat.evalAt (F := part A) (G := G) c w.elt ≫ toUnit _) (toUnit _)]
  exact (w.isWeakEquivalence_evalAt G).comp hc

end TangleGeneral.Coherent
