/-
The developments agree across the moves recognised from them.
-/
import Canon.ThreeDIndex.Invariance.Proofs.MoveCriteria
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.TwoThree
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.ZeroTwo

/-!
# Agreement across recognised moves

A move recognised from the lifted vertices and deck transformations of two developments is one
across which the developments agree.

## Main results

* `SpineCalculus.MoveTransport.agreesTwoThree_twoThreeMove`
* `SpineCalculus.MoveTransport.agreesZeroTwo_zeroTwoMove`
-/

noncomputable section

open Equiv Function TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveTransport

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} {G P : Type*} [Group G] [MulAction G P] (D : Development T G P)
  (D' : Development T' G P)

/-- The developments agree across a recognised 2–3 move. -/
theorem agreesTwoThree_twoThreeMove (hT : ∀ t a, T.ideal t a) (hT' : ∀ t a, T'.ideal t a)
    (oldTet : Fin 2 → T.Tet) (oldTet_injective : Injective oldTet)
    (newTet : Fin 3 → T'.Tet) (newTet_injective : Injective newTet)
    (keep : {t : T.Tet // t ∉ Set.range oldTet} ≃ {t : T'.Tet // t ∉ Set.range newTet})
    (oldOrder : Fin 2 → Perm (Fin 4)) (sign_oldOrder : ∀ j, Perm.sign (oldOrder j) = 1)
    (newOrder : Fin 3 → Perm (Fin 4))
    (sign_newOrder : ∀ k, Perm.sign (newOrder k) = if k = 1 then -1 else 1)
    (p : Fin 5 → P) (hp : Injective p) (hinj : ∀ t, Injective (D'.vertex t))
    (hold : ∀ j a, D.vertex (oldTet j) a = p ((missedOld j).succAbove (oldOrder j a)))
    (hnew : ∀ k a, D'.vertex (newTet k) a = p ((missedNew k).succAbove (newOrder k a)))
    (hkeep : ∀ t, D'.vertex (keep t).1 = D.vertex t.1)
    (inner_old : ∀ a, (missedOld 0).succAbove (oldOrder 0 a) = 0 →
      (T.neighbourSide (oldTet 0) a).1 = oldTet 1 ∧ D.deck (oldTet 0) a = 1)
    (inner_new : ∀ k l, k ≠ l → ∀ a, (missedNew k).succAbove (newOrder k a) = missedNew l →
      (T'.neighbourSide (newTet k) a).1 = newTet l ∧ D'.deck (newTet k) a = 1)
    (outer : ∀ x x' φ, SidesCorrespond oldTet newTet keep oldOrder newOrder x x' φ → ∀ y' ψ,
      SidesCorrespond oldTet newTet keep oldOrder newOrder (T.neighbourSide x.1 x.2) y' ψ →
        T'.neighbourSide x'.1 x'.2 = y' ∧ D'.deck x'.1 x'.2 = D.deck x.1 x.2) :
    AgreesTwoThree (D.twoThreeMove D' hT hT' oldTet oldTet_injective newTet newTet_injective keep
      oldOrder sign_oldOrder newOrder sign_newOrder p hp hinj hold hnew hkeep inner_old inner_new
      outer) D D' := by
  set m := D.twoThreeMove D' hT hT' oldTet oldTet_injective newTet newTet_injective keep
    oldOrder sign_oldOrder newOrder sign_newOrder p hp hinj hold hnew hkeep inner_old inner_new
    outer
  exact ⟨fun x x' σ h a ha => (Development.vertex_sidesCorrespond D D' hold hnew hkeep h ha).2,
    fun x x' σ h =>
      let ⟨y', ψ, hy⟩ := m.exists_sideCorr_neighbourSide h
      (outer x x' σ h y' ψ hy).2,
    fun a ha => (inner_old a ha).2, fun k l hkl a ha => (inner_new k l hkl a ha).2⟩

/-- The developments agree across a recognised 0–2 move. -/
theorem agreesZeroTwo_zeroTwoMove (hT : ∀ t a, T.ideal t a) (hT' : ∀ t a, T'.ideal t a)
    (pillow : Fin 2 → T'.Tet) (pillow_injective : Injective pillow)
    (keep : T.Tet ≃ {t : T'.Tet // t ∉ Set.range pillow}) (label : Fin 2 → Perm (Fin 4))
    (outerSide : Fin 2 → T.Tet × Fin 4) (outerMap : Fin 2 → Perm (Fin 4))
    (outerMap_apex : ∀ i, outerMap i (cavityApex i) = (outerSide i).2)
    (faces_ne : outerSide 1 ≠ outerSide 0 ∧
      outerSide 1 ≠ T.neighbourSide (outerSide 0).1 (outerSide 0).2)
    (common_ends : T.vertexAt ⟨((outerSide 0).1, outerMap 0 0, outerMap 0 1),
        (outerMap 0).injective.ne (by decide)⟩ =
      T.vertexAt ⟨((outerSide 1).1, outerMap 1 0, outerMap 1 1),
        (outerMap 1).injective.ne (by decide)⟩)
    (split : T'.edge (pillow 0) (leadingEdge (label 0)) ≠
      T'.edge (pillow 1) (leadingEdge (label 1)))
    (p : Fin 4 → P) (g : Fin 2 → G) (hinj : ∀ t, Injective (D'.vertex t))
    (hkeep : ∀ t, D'.vertex (keep t).1 = D.vertex t)
    (hpillow : ∀ i o, D'.vertex (pillow i) (label i o) = p o)
    (hface : ∀ i o, o ≠ cavityApex i → D.vertex (outerSide i).1 (outerMap i o) = g i • p o)
    (inner : ∀ o : Fin 4, o = 0 ∨ o = 1 →
      T'.neighbourSide (pillow 0) (label 0 o) = (pillow 1, label 1 o) ∧
        D'.deck (pillow 0) (label 0 o) = 1)
    (first : ∀ i, T'.neighbourSide (keep (outerSide i).1).1 (outerSide i).2 =
        (pillow 0, label 0 (cavityApex i)) ∧
      D'.deck (keep (outerSide i).1).1 (outerSide i).2 = g i)
    (second : ∀ i, T'.neighbourSide (keep (T.neighbourSide (outerSide i).1 (outerSide i).2).1).1
          (T.neighbourSide (outerSide i).1 (outerSide i).2).2 =
        (pillow 1, label 1 (cavityApex i)) ∧
      D'.deck (keep (T.neighbourSide (outerSide i).1 (outerSide i).2).1).1
          (T.neighbourSide (outerSide i).1 (outerSide i).2).2 =
        (D.deck (outerSide i).1 (outerSide i).2)⁻¹ * g i)
    (others : ∀ t a, (∀ i, (t, a) ≠ outerSide i ∧
        (t, a) ≠ T.neighbourSide (outerSide i).1 (outerSide i).2) →
      T'.neighbourSide (keep t).1 a =
          ((keep (T.neighbourSide t a).1).1, (T.neighbourSide t a).2) ∧
        D'.deck (keep t).1 a = D.deck t a) :
    AgreesZeroTwo (D.zeroTwoMove D' hT hT' pillow pillow_injective keep label outerSide outerMap
      outerMap_apex faces_ne common_ends split p g hinj hkeep hpillow hface inner first second
      others) D D' :=
  ⟨hkeep, fun o ho => (inner o ho).2,
    fun i => (second i).2.trans (congrArg _ (first i).2.symm), fun t a ha => (others t a ha).2⟩

end SpineCalculus.MoveTransport

end
