/-
The coloured invariant of a closed braid as the evaluation of a diagram.
-/
import Canon.Bridge.Proofs.Braid.Closure
import Canon.Bridge.Proofs.Braid.Group
import Canon.Bridge.Proofs.ReshetikhinTuraev.LineTrace
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedEquivalence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedReversal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Functor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ClosedWord.Mirror
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRedirect
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SlideDiagram

/-!
# The coloured invariant of a closed braid as the evaluation of a diagram

The trace of a braid word cut down to colours of its components is the evaluation of every sliced
diagram, numbered by the components, of a framed link that is a labelled closure of the word.

## Main results

* `HandleCalculus.colouredTrace_eq_eval`: the invariant as the evaluation of a numbered diagram.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory Limits TensorCat ReshetikhinTuraev
open scoped Manifold
open Canon (SlicedTangle BraidWord catTrace)
open Canon.SlicedTangle (NoCoupon noCouponMap)
open Canon.BraidGroup (ofWord toPerm IsLabelledClosure)

namespace HandleCalculus

/-- Words of one braid in the presentation of the other part of the library are words of one braid. -/
theorem braidGroup_mk_eq_of_ofWord_eq {n : ℕ} {u w : List (Fin (n - 1) × Bool)}
    (h : ofWord u = ofWord w) :
    Braid.BraidGroup.mk n (FreeGroup.mk u) = Braid.BraidGroup.mk n (FreeGroup.mk w) := by
  have key : ∀ x, Bridge.Braid.groupEquiv n (Braid.BraidGroup.mk n x) =
      PresentedGroup.mk (Canon.braidRels n) x :=
    DFunLike.congr_fun (FreeGroup.ext_hom (f := (Bridge.Braid.groupEquiv n).toMonoidHom.comp
      (Braid.BraidGroup.mk n)) (g := PresentedGroup.mk (Canon.braidRels n))
      fun i => Bridge.Braid.groupEquiv_σ i)
  apply (Bridge.Braid.groupEquiv n).injective
  rw [key, key, ← Braid.ofWord_eq_presentedGroup_mk, ← Braid.ofWord_eq_presentedGroup_mk]
  exact h

section OtherSide

open Canon.BraidLine Canon.CableFormula Canon.BraidWord Canon.SlicedTangle

variable {n : ℕ} {κ : Type*}

/-- A word seen from the other side: its letters in reverse order, the strands renumbered. -/
private theorem mirrorLetters_word (w : BraidWord (n + 1)) :
    mirrorLetters (n + 1) (natLetters w) =
      natLetters (w.reverse.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) := by
  rw [mirrorLetters, natLetters, natLetters, List.map_map, List.map_map, ← List.map_reverse]
  refine List.map_congr_left fun a _ => Prod.ext ?_ rfl
  have h := Fin.val_rev a.1
  simp only [Function.comp_apply, Prod.map_fst] at h ⊢
  omega

/-- Upward ends seen from the other side point down, in reverse order. -/
private theorem dualEnds_upward (c : Fin n → κ) :
    dualEnds (upEnds c) = (List.ofFn (c ∘ Fin.rev)).map fun j => (j, false) := by
  rw [dualEnds, upEnds_eq_map, List.map_map, ← List.map_reverse]
  refine congrArg (List.map _) (List.ext_getElem (by simp) fun i h _ => ?_)
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  exact congrArg c (Fin.ext (by simp; omega))

end OtherSide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C]

/-- A numbered diagram of a framed link is one of every equal framed link. -/
theorem isNumberedDiagram_congr {A B : Canon.SpatialFramedLink} (h : A = B)
    {d : SlicedTangle (Fin A.numComponents) (NoCoupon (Fin A.numComponents)) [] []}
    {d' : SlicedTangle (Fin B.numComponents) (NoCoupon (Fin B.numComponents)) [] []}
    (hd : HEq d d') (hA : d.IsNumberedDiagram) : d'.IsNumberedDiagram := by
  subst h
  exact eq_of_heq hd ▸ hA

section Eval

open Canon.BraidLine Canon.CableFormula Canon.BraidWord Canon.SlicedTangle

variable [Canon.RibbonCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The coloured trace of a word is the evaluation of a numbered diagram of its labelled closure
with all components reversed, the components carrying objects isomorphic to the colours. -/
theorem colouredTrace_eq_eval
    (htr : ∀ {X : C} (f : X ⟶ X), catTrace f = ribbonTrace θ f)
    {I : Type*} (V : I → C) [HasBiproduct V] {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (col : Component w → I) {F : Canon.SpatialFramedLink} {g : Fin n → Fin F.numComponents}
    (hg : IsLabelledClosure (ofWord w) F g) (Y : Fin F.numComponents → C)
    (eY : ∀ p, Y (g p) ≅ V (col (Component.mk w p)))
    (d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] [])
    (hd : SlicedTangle.IsNumberedDiagram (F := F.reverseComponents fun _ => true) d) :
    braidClosureValue.colouredTrace θ V w col = d.eval Y (noCouponMap Y) := by
  classical
  rcases n with _ | n
  · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => by
      have := a.1.isLt
      omega
    have hF0 : F.numComponents = 0 := by
      by_contra h
      exact (hg.surjective ⟨0, Nat.pos_of_ne_zero h⟩).choose.elim0
    have hempty : d.eval Y (noCouponMap Y) = 𝟙 (𝟙_ C) := by
      have hslices : d.slices = [] := by
        rcases hs : d.slices with _ | ⟨x, rest⟩
        · rfl
        · exfalso
          have h := d.isPath
          rw [hs] at h
          have hsrc := h.1
          obtain ⟨left, gen, right⟩ := x
          cases gen with
          | crossing a b o => exact (hF0 ▸ a.1).elim0
          | cup a => exact (hF0 ▸ a.1).elim0
          | cap a => exact (hF0 ▸ a.1).elim0
          | coupon box => exact box.elim
      obtain ⟨sl, hp⟩ := d
      subst hslices
      rfl
    rw [hempty, braidClosureValue.colouredTrace, ← htr]
    have h1 : FreeGroup.mk ([] : List (Fin (0 - 1) × Bool)) = 1 := rfl
    rw [h1, map_one, map_one]
    show catTrace (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C)
    rw [Category.comp_id]
    exact (Canon.catTrace_id _).trans Canon.catDim_unit
  obtain ⟨u, hu, hc, hd₀⟩ := hg.exists_isNumberedDiagram
  set u' : BraidWord (n + 1) := u.map (Prod.map Fin.rev _root_.id) with hu'
  have hlen : (upEnds g).length = n + 1 := length_upEnds g
  have hlt : ∀ (v : BraidWord (n + 1)) {m : ℕ}, m = n + 1 → ∀ x ∈ natLetters v, x.1 + 1 < m :=
    fun v m hm x hx => by
      have := add_two_le_of_mem_natLetters hx
      omega
  have hmirror : mirrorLetters (upEnds g).length (natLetters u.reverse) = natLetters u' := by
    rw [hlen, mirrorLetters_word, List.reverse_reverse]
  have hdown : top (dualEnds (upEnds g)) (natLetters u') = dualEnds (upEnds g) := by
    rw [dualEnds_upward, top_map, top_ofFn_natLetters, hc]
  have hvm : top (upEnds g) (natLetters u.reverse) = upEnds g := by
    have hl : (dualEnds (upEnds g)).length = n + 1 := by simp [dualEnds, hlen]
    have h := top_mirrorLetters (dualEnds (upEnds g)) (natLetters u') (hlt u' hl)
    rwa [hdown, hl, mirrorLetters_word, dualEnds_dualEnds, hu', ← List.map_reverse, List.map_map,
      Prod.map_comp_map, Fin.rev_involutive.comp_self, Function.comp_id, Prod.map_id,
      List.map_id] at h
  have hcongr : ∀ {κ : Type} (f : κ → C) {L L' : List κ} {v v' : List (ℕ × Bool)} (_ : L = L')
      (_ : v = v') (h : top L v = L) (h' : top L' v' = L'),
      catTrace (act f L v ≫ eqToHom (congrArg (Canon.tensorList f) h)) =
        catTrace (act f L' v' ≫ eqToHom (congrArg (Canon.tensorList f) h')) := by
    rintro κ f L _ v _ rfl rfl h h'
    rfl
  -- the closed word with the dual colours is the word on downward ends
  have hline : top (List.ofFn (g ∘ Fin.rev)) (natLetters u') = List.ofFn (g ∘ Fin.rev) := by
    rw [top_ofFn_natLetters, hc]
  have hside : ∀ b : Bool, top ((List.ofFn (g ∘ Fin.rev)).map fun j => (j, b)) (natLetters u') =
      (List.ofFn (g ∘ Fin.rev)).map fun j => (j, b) := fun b => by rw [top_map, hline]
  have heval : d.eval Y (noCouponMap Y) = catTrace (act (Canon.endObject Y) (upEnds g)
      (natLetters u.reverse) ≫ eqToHom (congrArg (Canon.endsObject Y) hvm)) := by
    refine (eval_eq_of_equivalent (respectsCouponMoves_noCoupon Y)
      (hd.equivalent (hd₀.redirect fun _ => true))).trans ?_
    refine (eval_redirect_of_iso _root_.id (fun _ => true) (fun j => Iso.refl (Y j)ᘁ) _).trans ?_
    refine (eval_closeUp_cutClosure _ _ _ hc).trans ?_
    refine (hcongr _ (upEnds_eq_map _) rfl ((top_natLetters u' _).trans (congrArg upEnds hc))
      (hside true)).trans ?_
    refine (catTrace_act_relabel _ _ hline (hside true)).trans ?_
    refine (catTrace_act_relabel (Canon.endObject Y) (fun j => (j, false)) hline
      (hside false)).symm.trans ?_
    refine (hcongr _ (dualEnds_upward g).symm hmirror.symm (hside false) (hmirror ▸ hdown)).trans ?_
    exact catTrace_act_mirror Y _ _ (hlt u.reverse hlen) hvm (hmirror ▸ hdown)
  rw [heval]
  have hcol : ∀ p q, g p = g q → col (Component.mk w p) = col (Component.mk w q) := fun p q h =>
    congrArg col (Quotient.sound (by
      show (Braid.strandPerm w).SameCycle p q
      rw [← Braid.track_perm_eq_strandPerm, Canon.BraidWord.track, Equiv.Perm.sameCycle_inv]
      exact (hg.apply_eq_iff p q).1 h))
  let pick : Fin F.numComponents → Fin (n + 1) := Function.surjInv hg.surjective
  have hpick : ∀ i, g (pick i) = i := Function.surjInv_eq hg.surjective
  let e : ∀ i, Y i ≅ V (col (Component.mk w (pick i))) := fun i =>
    eqToIso (congrArg Y (hpick i).symm) ≪≫ eY (pick i)
  rw [htr, ribbonTrace_act_upEnds θ Y (⨁ V) (fun i => (e i).hom ≫ biproduct.ι V _)
      (fun i => biproduct.π V _ ≫ (e i).inv) (fun i => by simp) g u.reverse hvm,
    List.reverse_reverse, braidGroup_mk_eq_of_ofWord_eq hu, braidClosureValue.colouredTrace]
  refine congrArg (fun z => ribbonTrace θ (z ≫ _)) ?_
  refine congrArg (braidClosureValue.tensorPowMap (n + 1)) (funext fun p => ?_)
  have hp : col (Component.mk w (pick (g p))) = col (Component.mk w p) := hcol _ _ (hpick _)
  rw [← hp]
  simp

end Eval

end HandleCalculus
