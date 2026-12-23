import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Functor
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedEquivalence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedReversal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Functor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ClosedWord.Mirror
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRedirect
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SlideDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ColourClasses
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LineTrace

/-!
# A coloured number as the evaluation of a closed diagram

The number of a coloured closed braid is the evaluation of the closed diagram of the word read
from the other side, each colour replaced by its dual. For a labelled closure it is the evaluation
of every numbered diagram of the link with all components reversed, also in the quotient by
negligible morphisms.

## Main results

* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_endScalar_closeUp`
* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_endScalar_eval_quotient`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

open SlicedTangle BraidWord CableFormula

universe v u

variable {n : ℕ} {κ : Type*}

/-- The letters of a word read from the other side. -/
theorem mirrorLetters_natLetters_reverse (w : BraidWord (n + 1)) :
    mirrorLetters (n + 1) (natLetters w.reverse) =
      natLetters (w.map (Prod.map Fin.rev id) : BraidWord (n + 1)) := by
  simp only [mirrorLetters, natLetters, List.map_reverse, List.map_map, List.reverse_reverse]
  refine List.map_congr_left fun a _ => Prod.ext ?_ rfl
  show n + 1 - 2 - (a.1 : ℕ) = (Fin.rev a.1 : ℕ)
  rw [Fin.val_rev]
  omega

/-- The letters of a turned word read from the other side. -/
theorem mirrorLetters_natLetters_map_rev (w : BraidWord (n + 1)) :
    mirrorLetters (n + 1) (natLetters (w.map (Prod.map Fin.rev id) : BraidWord (n + 1))) =
      natLetters w.reverse := by
  simp only [mirrorLetters, natLetters, List.map_reverse, List.map_map]
  refine congrArg List.reverse (List.map_congr_left fun a _ => Prod.ext ?_ rfl)
  show n + 1 - 2 - (Fin.rev a.1 : ℕ) = (a.1 : ℕ)
  rw [Fin.val_rev]
  have := a.1.isLt
  omega

/-- The duals of upward ends, seen from the other side. -/
theorem dualEnds_upEnds {m : ℕ} (f : Fin m → κ) :
    dualEnds (upEnds f) = (List.ofFn (f ∘ Fin.rev)).map fun j => (j, false) := by
  refine List.ext_getElem (by simp [dualEnds, upEnds_eq_ofFn]) fun i h₁ h₂ => ?_
  simp [dualEnds, upEnds_eq_ofFn, TangleEnd.flip, Function.comp_def, Fin.rev]
  congr 1
  ext
  simp
  omega

/-- A closed word evaluates to the trace of its action on the line of the colours. -/
theorem eval_closeUp_cutClosure_ofFn {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] (F : κ → C)
    (c : Fin (n + 1) → κ) (w : BraidWord (n + 1))
    (h : topColours c w = c) :
    (closeUp (cutClosure (Coupon := NoCoupon κ) c w h)).eval F (noCouponMap F) =
      catTrace (act F (List.ofFn c) (natLetters w) ≫ eqToHom (congrArg (tensorList F)
        ((top_ofFn_natLetters c w).trans (congrArg List.ofFn h)))) := by
  have hc := (top_ofFn_natLetters c w).trans (congrArg List.ofFn h)
  have hct : top ((List.ofFn c).map fun j => (j, true)) (natLetters w) =
      (List.ofFn c).map fun j => (j, true) := by rw [top_map, hc]
  rw [eval_closeUp_cutClosure]
  refine Eq.trans ?_ (catTrace_act_relabel (endObject F) (fun j => (j, true)) hc hct)
  have key : ∀ {L L' : List (TangleEnd κ)} {v : List (ℕ × Bool)} (_ : L = L')
      (e : top L v = L)
      (e' : top L' v = L'),
      catTrace (act (endObject F) L v ≫ eqToHom (congrArg (endsObject F) e)) =
        catTrace (act (endObject F) L' v ≫ eqToHom (congrArg (endsObject F) e')) := by
    intro L L' v hL e e'
    subst hL
    rfl
  exact key (upEnds_eq_map c) ((top_natLetters w c).trans (congrArg upEnds h)) hct

/-- A word whose turned word closes up closes up read backwards. -/
theorem top_natLetters_reverse_eq {f : Fin (n + 1) → κ} {w : BraidWord (n + 1)}
    (h : topColours (f ∘ Fin.rev) (w.map (Prod.map Fin.rev id) : BraidWord (n + 1)) =
      f ∘ Fin.rev) :
    top (List.ofFn f) (natLetters w.reverse) = List.ofFn f := by
  have hc := (top_natLetters (w.map (Prod.map Fin.rev id) : BraidWord (n + 1))
    (f ∘ Fin.rev)).trans (congrArg upEnds h)
  have hm := top_mirrorLetters (upEnds (f ∘ Fin.rev))
    (natLetters (w.map (Prod.map Fin.rev id) : BraidWord (n + 1))) fun x hx => by
      have := add_two_le_of_mem_natLetters hx
      simp only [upEnds_eq_ofFn, List.length_ofFn]
      omega
  rw [hc, upEnds_eq_ofFn, List.length_ofFn, ← upEnds_eq_ofFn, mirrorLetters_natLetters_map_rev,
    dualEnds_upEnds, top_map] at hm
  have := List.map_injective_iff.2 (fun a b h => congrArg Prod.fst h) hm
  simpa [Function.comp_def] using this

end Canon.BraidLine

namespace Canon.SlicedTangle

/-- Every numbered diagram of the link with all components reversed evaluates as one of the link
with the dual colours. -/
theorem eval_eq_eval_dual {F : SpatialFramedLink} {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] (Y : Fin F.numComponents → C)
    {d₀ : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (h₀ : d₀.IsNumberedDiagram)
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : IsNumberedDiagram (F := F.reverseComponents fun _ => true) d) :
    d.eval Y (noCouponMap Y) = d₀.eval (fun j => ((Y j)ᘁ)) (noCouponMap fun j => ((Y j)ᘁ)) :=
  (eval_eq_of_equivalent (respectsCouponMoves_noCoupon Y)
    (hd.equivalent (h₀.redirect fun _ => true))).trans
      (eval_redirect_of_iso _root_.id (fun _ => true) (fun _ => Iso.refl _) d₀)

end Canon.SlicedTangle

namespace Canon.LusztigSpecialisation

open SlicedTangle BraidLine BraidWord CableFormula
open BraidGroup (ofWord)

universe u w

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type w} [Field k] [CharZero k]
  {ζ s : kˣ} {word : List I}
  {P : ObjectProperty (FinDimModule k (LusztigSpecialisation D ζ))} [P.IsMonoidal]
  [BraidedCategory P.FullSubcategory] [IsClosedUnderRightDuals P]

attribute [local instance] DualClosed.rightRigidCategory

/-- **A coloured number is the evaluation of a closed diagram**: the word read from the other
side, closed up, with the dual colours. -/
theorem IsColouredInvariant.eq_endScalar_closeUp (hD : D.IsFiniteType)
    [RibbonCategory P.FullSubcategory] [HasScalarEnd_o k (𝟙_ P.FullSubcategory)]
    (hβ : ∀ A B : P.FullSubcategory,
      IsRMatrixCommutor D ζ s word A.obj B.obj (β_ A B).hom.hom.hom.hom.hom)
    (hθ : ∀ A : P.FullSubcategory,
      IsInverseRibbonAction D ζ s word A.obj (RibbonCategory.twist A).hom.hom.hom.hom.hom)
    {n : ℕ} {J : Type*} {w : BraidWord (n + 1)} {f : Fin (n + 1) → J}
    {X : J → P.FullSubcategory} {x : k}
    (h : topColours (f ∘ Fin.rev) (w.map (Prod.map Fin.rev id) : BraidWord (n + 1)) =
      f ∘ Fin.rev)
    (hx : IsColouredInvariant D ζ s (fun j => (X j).obj) (ofWord w) f x) :
    x = endScalar k (X := 𝟙_ P.FullSubcategory)
      ((closeUp (cutClosure (Coupon := NoCoupon J) (f ∘ Fin.rev)
        (w.map (Prod.map Fin.rev id)) h)).eval (fun j => ((X j)ᘁ))
          (noCouponMap fun j => ((X j)ᘁ))) := by
  have hv := top_natLetters_reverse_eq h
  set u : BraidWord (n + 1) := w.map (Prod.map Fin.rev id) with hu
  set c := f ∘ Fin.rev
  rw [hx.eq_endScalar_catTrace hD hβ hθ hv, eval_closeUp_cutClosure_ofFn]
  congr 1
  have hcongr : ∀ {α : Type _} (g : α → P.FullSubcategory) {L L' : List α}
      {v v' : List (ℕ × Bool)} (_ : L = L') (_ : v = v') (e : top L v = L) (e' : top L' v' = L'),
      catTrace (act g L v ≫ eqToHom (congrArg (tensorList g) e)) =
        catTrace (act g L' v' ≫ eqToHom (congrArg (tensorList g) e')) := by
    intro α g L L' v v' hL hv e e'
    subst hL hv
    rfl
  have hc' : top (List.ofFn c) (natLetters u) = List.ofFn c :=
    (top_ofFn_natLetters c u).trans (congrArg List.ofFn h)
  have hvm : top (upEnds f) (natLetters w.reverse) = upEnds f := by
    rw [upEnds_eq_map, top_map, hv]
  have hlen : (upEnds f).length = n + 1 := by rw [upEnds_eq_ofFn, List.length_ofFn]
  have hlt : ∀ x ∈ natLetters w.reverse, x.1 + 1 < (upEnds f).length := fun x hx => by
    have := add_two_le_of_mem_natLetters hx
    omega
  have hdual : top (dualEnds (upEnds f))
      (mirrorLetters (upEnds f).length (natLetters w.reverse)) = dualEnds (upEnds f) := by
    rw [hlen, mirrorLetters_natLetters_reverse, dualEnds_upEnds, top_map, hc']
  have hdown : top ((List.ofFn c).map fun j => (j, false)) (natLetters u) =
      (List.ofFn c).map fun j => (j, false) := by rw [top_map, hc']
  calc
    _ = catTrace (act (endObject X) (upEnds f) (natLetters w.reverse) ≫
        eqToHom (congrArg (endsObject X) hvm)) := by
      have hvf : top ((List.ofFn f).map fun j => (j, true)) (natLetters w.reverse) =
          (List.ofFn f).map fun j => (j, true) := by rw [top_map, hv]
      exact (catTrace_act_relabel (endObject X) (fun j => (j, true)) hv hvf).symm.trans
        (hcongr _ (upEnds_eq_map f).symm rfl hvf hvm)
    _ = catTrace (act (endObject X) ((List.ofFn c).map fun j => (j, false)) (natLetters u) ≫
        eqToHom (congrArg (endsObject X) hdown)) := by
      refine (catTrace_act_mirror X _ _ hlt hvm hdual).symm.trans (hcongr _ ?_ ?_ hdual hdown)
      · exact dualEnds_upEnds f
      · rw [hlen, mirrorLetters_natLetters_reverse]
    _ = _ := catTrace_act_relabel (endObject X) (fun j => (j, false)) hc' hdown

section Labelled

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k]
  {ζ s : kˣ} {word : List I}
  {P : ObjectProperty (FinDimModule k (LusztigSpecialisation D ζ))} [P.IsMonoidal]
  [BraidedCategory P.FullSubcategory] [IsClosedUnderRightDuals P]
  [RibbonCategory P.FullSubcategory] [HasScalarEnd_o k (𝟙_ P.FullSubcategory)]
  {n : ℕ} {F : SpatialFramedLink} {β : BraidGroup (n + 1)}
  {f : Fin (n + 1) → Fin F.numComponents} {V : Fin F.numComponents → Type}
  [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
  [∀ j, Module (LusztigSpecialisation D ζ) (V j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (V j)]

/-- A coloured number as the evaluation of a numbered diagram of the link, with dual colours. -/
theorem IsColouredInvariant.exists_eq_endScalar_eval_dual (hD : D.IsFiniteType)
    (hβ : ∀ A B : P.FullSubcategory,
      IsRMatrixCommutor D ζ s word A.obj B.obj (β_ A B).hom.hom.hom.hom.hom)
    (hθ : ∀ A : P.FullSubcategory,
      IsInverseRibbonAction D ζ s word A.obj (RibbonCategory.twist A).hom.hom.hom.hom.hom)
    (hF : BraidGroup.IsLabelledClosure β F f) (X : Fin F.numComponents → P.FullSubcategory)
    (e : ∀ j, (X j).obj ≃ₗ[LusztigSpecialisation D ζ] V j) {x : k}
    (hx : IsColouredInvariant D ζ s V β f x) :
    ∃ (w : BraidWord (n + 1))
      (hc : topColours (f ∘ Fin.rev) (w.map (Prod.map Fin.rev id) : BraidWord (n + 1)) =
        f ∘ Fin.rev),
      (closeUp (cutClosure (Coupon := NoCoupon (Fin F.numComponents)) (f ∘ Fin.rev)
        (w.map (Prod.map Fin.rev id)) hc)).IsNumberedDiagram ∧
      x = endScalar k (X := 𝟙_ P.FullSubcategory)
        ((closeUp (cutClosure (Coupon := NoCoupon (Fin F.numComponents)) (f ∘ Fin.rev)
          (w.map (Prod.map Fin.rev id)) hc)).eval (fun j => ((X j)ᘁ))
            (noCouponMap fun j => ((X j)ᘁ))) := by
  obtain ⟨w, rfl, hc, hd⟩ := hF.exists_isNumberedDiagram
  refine ⟨w, hc, hd, ?_⟩
  obtain ⟨_, ⟨hs, -⟩, -⟩ := hβ (𝟙_ P.FullSubcategory) (𝟙_ P.FullSubcategory)
  obtain ⟨y, hy⟩ := exists_isColouredInvariant_of_isTypeOne hD hs
    (V := fun j => (X j).obj) (fun j => by
      obtain ⟨_, ⟨-, -, hX, -⟩, -⟩ := hβ (X j) (X j)
      exact hX) (ofWord w) f hx.2.2.2.1
  rw [← hy.eq_of_equiv hD e hx]
  exact hy.eq_endScalar_closeUp hD hβ hθ hc

variable [MonoidalPreadditive P.FullSubcategory] [MonoidalLinear k P.FullSubcategory]
  [HasScalarEnd_o k (𝟙_ (NegligibleQuotient P.FullSubcategory))]

/-- **The coloured number of a labelled closure in the quotient** by negligible morphisms. -/
theorem IsColouredInvariant.eq_endScalar_eval_quotient (hD : D.IsFiniteType)
    (hβ : ∀ A B : P.FullSubcategory,
      IsRMatrixCommutor D ζ s word A.obj B.obj (β_ A B).hom.hom.hom.hom.hom)
    (hθ : ∀ A : P.FullSubcategory,
      IsInverseRibbonAction D ζ s word A.obj (RibbonCategory.twist A).hom.hom.hom.hom.hom)
    (hF : BraidGroup.IsLabelledClosure β F f) (X : Fin F.numComponents → P.FullSubcategory)
    (e : ∀ j, (X j).obj ≃ₗ[LusztigSpecialisation D ζ] V j) {x : k}
    (hx : IsColouredInvariant D ζ s V β f x)
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (hd : IsNumberedDiagram (F := F.reverseComponents fun _ => true) d) :
    x = endScalar k (X := 𝟙_ (NegligibleQuotient P.FullSubcategory))
      (d.eval (fun j => (NegligibleQuotient.functor P.FullSubcategory).obj (X j))
        (noCouponMap fun j => (NegligibleQuotient.functor P.FullSubcategory).obj (X j))) := by
  have := NegligibleQuotient.functor_linear (T := P.FullSubcategory) k
  obtain ⟨w, hc, h₀, hx'⟩ := hx.exists_eq_endScalar_eval_dual hD hβ hθ hF X e
  rw [hx', eval_eq_eval_dual _ h₀ hd, eval_closeUp_cutClosure_ofFn, eval_closeUp_cutClosure_ofFn]
  exact (endScalar_catTrace_act_map NegligibleQuotient.isRibbonFunctor_functor
    (fun j => ((X j)ᘁ)) ((top_ofFn_natLetters _ _).trans (congrArg List.ofFn hc))).symm

end Labelled

end Canon.LusztigSpecialisation

end
