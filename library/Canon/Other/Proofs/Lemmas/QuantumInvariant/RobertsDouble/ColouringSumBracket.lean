import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.Braid.Closure.Realisation
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Conjugation
import Canon.Other.Proofs.Lemmas.Braid.Closure.Rotated
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Functor
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlicedPlanarity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidLine.Functor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ClosedWord
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ClosedWord.ColouredInvariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationColourIso
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvenKirbyBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ColourInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SlideDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.Sign
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Category
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.EvenBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.EvenColourValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnorientedKirbyBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Weyl.Specialisation

/-!
# The colouring sum of `PSU(2)_k` is the even Kirby bracket

For odd `k` the sum over colourings of a closed diagram by the simple objects of `PSU(2)_k`,
weighted by their dimensions, is the even Kirby bracket of the diagram at a square root of
`exp (π i / (k + 2))`. The category is reached from the tilting modules by ribbon functors, where
a closed word has the coloured number of its braid as trace.

## Main results

* `Canon.BraidGroup.IsFramedClosure.representsFramed_closureDiagram`
* `Canon.Sl2Level.endScalar_eval_closeUp_integerObj`
* `Canon.Sl2Level.colouringSum_integer_eq_bracketEval`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.BraidGroup

open BraidWord

/-- Turning a word by a half turn conjugates the inverse of its permutation by the reflection. -/
theorem toPerm_ofWord_turned {n : ℕ} : ∀ w : BraidWord n,
    toPerm (ofWord (w.reverse.map (Prod.map Fin.rev _root_.id) : BraidWord n)) =
      Fin.revPerm * (toPerm (ofWord w))⁻¹ * Fin.revPerm
  | [] => by ext; simp
  | (i, o) :: w => by
    have hl : left (Fin.rev i) = Fin.revPerm (right i) := by
      have := i.isLt; ext; simp [left, right, Fin.val_rev]; omega
    have hr : right (Fin.rev i) = Fin.revPerm (left i) := by
      have := i.isLt; ext; simp [left, right, Fin.val_rev]; omega
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    cases o <;>
    · simp only [ofWord_append, ofWord_cons, ofWord_nil, map_mul, mul_one, Prod.map_apply,
        cond_true, cond_false, map_inv, toPerm_σ, toPerm_ofWord_turned w, hl, hr,
        Equiv.swap_inv, id_eq, mul_inv_rev]
      rw [Equiv.swap_apply_apply, Equiv.swap_comm]
      ext p
      simp

/-- Every word of a braid that closes to a framed link has a diagram representing that link. -/
theorem IsFramedClosure.representsFramed_closureDiagram {n : ℕ} {w : BraidWord n} {F : SpatialFramedLink}
    (h : (ofWord w).IsFramedClosure F) (hn : 0 < n) :
    w.closureDiagram.RepresentsFramed F := by
  obtain ⟨_, M, -, hM⟩ := BraidWord.exists_represents_closureDiagram w hn
  exact ⟨M, hM, IsFramedClosure.isIsotopic
    ⟨w, rfl, M, hM, SpatialFramedLink.isIsotopic_refl _⟩ h⟩

end Canon.BraidGroup

namespace Canon.Sl2Level

open LusztigSpecialisation SlicedTangle BraidWord BraidLine CableFormula BraidGroup
open CartanDatum (typeA)

variable {k : ℕ}

/-- The inclusion of `PSU(2)_k` is a ribbon functor. -/
theorem isRibbonFunctor_integer_ι : IsRibbonFunctor (integer k).prop.ι where
  map_braiding _ _ := (Category.id_comp _).trans (Category.comp_id _).symm
  map_twist _ := rfl

/-- A closed word in the simple objects of `PSU(2)_k` evaluates to the coloured number of its
braid, read upwards. -/
theorem endScalar_eval_closeUp_integerObj {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    (c : Fin (n + 1) → J) (v : BraidWord (n + 1)) (h : topColours c v = c)
    (b : J → Fin (k / 2 + 1)) {x : ℂ}
    (hx : IsColouredInvariant (typeA 1) (param k) ((typeA 1).levelRoot (k + 2))
      (fun j => WeylModule (typeA 1) (param k) fun _ => 2 * (b j : ℕ))
      (ofWord (v.reverse : BraidWord (n + 1))) c x) :
    endScalar ℂ (X := 𝟙_ (integer k).prop.FullSubcategory)
      ((closeUp (cutClosure (Coupon := NoCoupon J) c v h)).eval (fun j => integerObj (b j))
        (noCouponMap fun j => integerObj (b j))) = x := by
  have hv : top (upEnds c) (natLetters v) = upEnds c :=
    (top_natLetters v c).trans (congrArg upEnds h)
  have hv₀ : top (List.ofFn c) (natLetters v) = List.ofFn c :=
    (top_ofFn_natLetters c v).trans (congrArg List.ofFn h)
  let T : J → Tilting k := fun j => weyl k (2 * (b j : ℕ)) (by have := (b j).2; omega)
  have step : ∀ {C : Type 1} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
      [BraidedCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C] [HasScalarEnd_o ℂ (𝟙_ C)]
      (G : J → C),
      endScalar ℂ (X := 𝟙_ C) (catTrace (act (endObject G) (upEnds c) (natLetters v) ≫
          eqToHom (congrArg (endsObject G) hv))) =
        endScalar ℂ (X := 𝟙_ C) (catTrace (act G (List.ofFn c) (natLetters v) ≫
          eqToHom (congrArg (tensorList G) hv₀))) := by
    intro C _ _ _ _ _ _ _ _ G
    refine congrArg (fun g : 𝟙_ C ⟶ 𝟙_ C => endScalar ℂ g) ?_
    have hgen : ∀ (L : List (TangleEnd J)) (hL : L = (List.ofFn c).map fun j => (j, true))
        (hv : top L (natLetters v) = L),
        catTrace (act (endObject G) L (natLetters v) ≫ eqToHom (congrArg (endsObject G) hv)) =
          catTrace (act G (List.ofFn c) (natLetters v) ≫
            eqToHom (congrArg (tensorList G) hv₀)) := by
      rintro L rfl hv
      exact catTrace_act_relabel (endObject G) (fun j => (j, true)) hv₀ hv
    exact hgen _ (upEnds_eq_map c) hv
  have h₁ := endScalar_catTrace_act_map (F := (integer k).prop.ι) (k := ℂ)
    isRibbonFunctor_integer_ι (fun j => integerObj (b j)) hv₀
  have h₂ := endScalar_catTrace_act_map (F := proj k) (k := ℂ)
    NegligibleQuotient.isRibbonFunctor_functor T hv₀
  refine (congrArg (fun g : 𝟙_ (integer k).prop.FullSubcategory ⟶ 𝟙_ _ => endScalar ℂ g)
    (eval_closeUp_cutClosure _ c v h)).trans ?_
  refine ((step _).trans (h₁.symm.trans (h₂.trans (step T).symm))).trans ?_
  refine (endScalar_unit_fullSubcategory (tiltingModules (typeA 1) (param k)) _).trans ?_
  exact catTrace_act_eq_of_isColouredInvariant (tiltingModules (typeA 1) (param k)) T
    CartanDatum.TypeA.isFiniteType (isRMatrixCommutor_rankOneBraiding (levelRoot_sq k))
    (isInverseRibbonAction_rMatrixRibbonOf (levelRoot_sq k)
      (isRankOneBraiding_rankOneBraided (levelRoot_sq k))) c v hv hx

/-- The coloured numbers of the trivial one-strand braid in even weights, weighted by dimensions,
sum to the even Kirby bracket of a circle. -/
theorem sum_colorWeight_mul_one_strand (hk : Odd k) {J : Type} [Fintype J] [DecidableEq J]
    {c : Fin 1 → J} (hc : Function.Surjective c) {s : ℂˣ} (hs : s ^ 2 = param k)
    (x : (J → Fin (k / 2 + 1)) → ℂ)
    (hx : ∀ b, IsColouredInvariant (typeA 1) (param k) s
      (fun j => WeylModule (typeA 1) (param k) fun _ => 2 * (b j : ℕ)) 1 c (x b)) :
    ∑ b, (∏ j, colorWeight (param k) (2 * b j)) * x b =
      bracketEval s ((LinkDiagram.circles 1).evenKirbyBracket (k + 2)) := by
  have hsub : Subsingleton J := hc.subsingleton
  let _ : Unique J := uniqueOfSubsingleton (c 0)
  have hcard : Fintype.card (LinkDiagram.circles 1).Component = 1 := by decide
  have hcw : ∀ i : ℕ, colorWeight (param k) (2 * i) = qNat (param k) (2 * i + 1) := fun i => by
    rw [colorWeight, qInt_natCast, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [LinkDiagram.evenKirbyBracket_circles, hcard, pow_one, map_sum, ← Fin.sum_univ_eq_sum_range
    fun i => bracketEval s (unknotColourValue (2 * i) ^ 2)]
  have hk2 : k / 2 + 1 = (k + 2 - 1) / 2 := by
    obtain ⟨m, rfl⟩ := hk
    omega
  refine Fintype.sum_equiv ((Equiv.funUnique J _).trans (finCongr hk2)) _ _ fun b => ?_
  rw [map_pow, RankOneBridge.bracketEval_unknotColourValue_even, hs, (hx b).eq_prod_one,
    Fintype.prod_unique, Fintype.prod_unique, Subsingleton.elim (c default) default, sq]
  refine congrArg₂ (· * ·) rfl ?_
  rw [hcw]
  exact (trace_pivotalElement_weylModule_A1 _ (fun _ => 2 * (b default : ℕ))).trans rfl

open Classical in
/-- At odd level the sum over colourings of a closed diagram in `PSU(2)_k` is the even Kirby
bracket of the diagram at a square root of `exp (π i / (k + 2))`. -/
theorem colouringSum_integer_eq_bracketEval (hk : Odd k)
    [Finite (SimpleClass (integer k).prop.FullSubcategory)]
    {s : ℂˣ} (hs : s ^ 2 = param k) {m : ℕ}
    (d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []) (hd : d.IsComponentLabelled) :
    colouringSum ℂ (integer k).prop.FullSubcategory d hd =
      bracketEval s (d.linkDiagram.evenKirbyBracket (k + 2)) := by
  rw [LinkDiagram.bracketEval_evenKirbyBracket_congr _ _ (b := (typeA 1).levelRoot (k + 2))
    (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, hs, levelRoot_sq])]
  clear hs s
  obtain ⟨N, L, -, hL⟩ := LinkDiagram.IsPlanar.exists_represents (isPlanar_linkDiagram d)
  set F := L.blackboard hL.1.immersed
  have hF : d.linkDiagram.RepresentsFramed F := ⟨L, hL, SpatialFramedLink.isIsotopic_refl _⟩
  have hm : F.numComponents = m := hF.represents.numComponents_eq.symm.trans hd.1
  obtain ⟨n, β, f, hl⟩ := exists_isLabelledClosure F
  set r₀ := (typeA 1).levelRoot (k + 2)
  rcases n with _ | n
  · obtain ⟨v, -, hv⟩ := hl.isFramedClosure
    obtain rfl : v = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => by
      have := a.1.isLt
      omega
    obtain rfl : m = 0 := by
      rw [← hm]
      exact le_antisymm (by simpa using Fintype.card_le_of_surjective f hl.surjective) zero_le
    let e : SlicedTangle (Fin 0) (NoCoupon (Fin 0)) [] [] := ⟨[], rfl⟩
    have he : e.IsComponentLabelled := ⟨by decide, fun i => i.elim0⟩
    have hiso : (closureDiagram ([] : BraidWord 0)).IsIso e.linkDiagram :=
      ⟨rfl, Equiv.refl _, fun x => x.elim0, fun x => x.1.elim0⟩
    have hiso' : e.linkDiagram.IsIso (LinkDiagram.circles 0) :=
      ⟨rfl, Equiv.refl _, fun x => x.elim0, fun x => x.1.elim0⟩
    rw [colouringSum_eq_of_representsFramed ℂ _ hd he hF (hv.of_isIso hiso),
      hF.evenKirbyBracket_eq ((hv.of_isIso hiso).of_isIso hiso')
        (SpatialFramedLink.isIsotopicUnoriented_refl _) (k + 2),
      LinkDiagram.evenKirbyBracket_circles_zero, map_one, colouringSum, Fintype.sum_unique,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact endScalar_id
  obtain ⟨w, rfl, hc, hnum⟩ := hl.exists_isNumberedDiagram
  rw [colouringSum_eq_of_representsFramed ℂ _ hd hnum.isComponentLabelled hF
    hnum.representsFramed]
  set c := f ∘ Fin.rev
  set v : BraidWord (n + 1) := w.map (Prod.map Fin.rev _root_.id) with hv
  have hcs : Function.Surjective c := hl.surjective.comp Fin.rev_surjective
  have hπ : toPerm (ofWord (v.reverse : BraidWord (n + 1))) =
      Fin.revPerm * (toPerm (ofWord w))⁻¹ * Fin.revPerm := by
    rw [hv, ← List.map_reverse, toPerm_ofWord_turned]
  have hiff : ∀ p q,
      c p = c q ↔ (toPerm (ofWord (v.reverse : BraidWord (n + 1)))).SameCycle p q := by
    intro p q
    have hrev : (Fin.revPerm (n := n + 1))⁻¹ = Fin.revPerm := rfl
    have hconj := Equiv.Perm.sameCycle_conj (f := (toPerm (ofWord w))⁻¹)
      (g := (Fin.revPerm : Equiv.Perm (Fin (n + 1)))) (x := p) (y := q)
    rw [hrev] at hconj
    rw [show c p = c q ↔ f p.rev = f q.rev from Iff.rfl, hl.apply_eq_iff, hπ, hconj,
      Equiv.Perm.sameCycle_inv]
    rfl
  have hcol : ∀ p, c (toPerm (ofWord (v.reverse : BraidWord (n + 1))) p) = c p := fun p =>
    (hiff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  choose x hx using fun b : Fin F.numComponents → Fin (k / 2 + 1) =>
    exists_isColouredInvariant_weylModule (D := typeA 1) (g := fun j _ => 2 * (b j : ℕ))
      CartanDatum.TypeA.isFiniteType (ζ := param k) (s := r₀)
      (by rw [NaturalModule.weightDenominator_A1, levelRoot_sq])
      (ofWord (v.reverse : BraidWord (n + 1))) c hcol
  have hsum : colouringSum ℂ (integer k).prop.FullSubcategory
      (closeUp (cutClosure c v hc)) hnum.isComponentLabelled =
        ∑ b : Fin F.numComponents → Fin (k / 2 + 1),
          (∏ j, colorWeight (param k) (2 * b j)) * x b := by
    rw [colouringSum]
    refine (Fintype.sum_equiv ((Equiv.refl _).arrowCongr (integerClassEquiv k)) _ _
      fun b => ?_).symm
    refine congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun j _ => (qdim_rep_integerClassEquiv (b j)).symm) ?_
    refine ((endScalar_eval_closeUp_integerObj c v hc b (hx b)).symm.trans ?_)
    refine congrArg (fun g : 𝟙_ (integer k).prop.FullSubcategory ⟶ 𝟙_ _ => endScalar ℂ g) ?_
    exact (eval_closed_congr (fun j => (rep_integerClassEquiv_iso (b j)).some) _).symm
  rw [hsum]
  have hw := hl.isFramedClosure.representsFramed_closureDiagram n.succ_pos
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => a.1.elim0
    have hiso : (closureDiagram ([] : BraidWord 1)).IsIso (LinkDiagram.circles 1) :=
      ⟨by decide, Equiv.refl _, fun x => x.elim0, fun x => x.1.elim0⟩
    rw [hF.evenKirbyBracket_eq (hw.of_isIso hiso) (SpatialFramedLink.isIsotopicUnoriented_refl _)]
    refine sum_colorWeight_mul_one_strand hk hcs (levelRoot_sq k) x fun b => ?_
    have h1 : ofWord (v.reverse : BraidWord 1) = 1 := ofWord_nil
    exact h1 ▸ hx b
  · obtain ⟨u, hasc, ht, hu⟩ :=
      RankOneBridge.exists_isAscending_ofWord (by omega) (ofWord (v.reverse : BraidWord (n + 1)))
    have hrev : u.closureDiagram.RepresentsFramed (F.reverseComponents fun _ => true) := by
      refine IsFramedClosure.representsFramed_closureDiagram ⟨v.reverse, hu.symm, ?_⟩ n.succ_pos
      rw [hv, ← List.map_reverse]
      exact representsFramed_closureDiagram_turned hw
    rw [hF.evenKirbyBracket_eq hrev ⟨_, SpatialFramedLink.isIsotopic_refl _⟩]
    exact RankOneBridge.sum_colorWeight_mul_eq_bracketEval_evenKirbyBracket hk n.succ_pos
      (hw := ht) hasc hcs (hu.symm ▸ hiff) (levelRoot_sq k) x (hu.symm ▸ hx)

end Canon.Sl2Level

end
