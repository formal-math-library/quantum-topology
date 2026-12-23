import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.HighestWeightDual
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LineValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LoopReversal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Recolour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRedirect
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.LoopColour

/-!
# Reversed loops with the opposite colours

A loop coloured by `V_α` may be run backwards with the colour `V_(-α)`, which is the dual of
`V_α`: one drawing with placeholder colours serves both graphs, its ends turned round at the
reversed loops, and the isomorphisms with the duals match the duality morphisms.

## Main results

* `Canon.UnrolledWeightModule.projective_rightDual`
* `Canon.SpaceRibbonGraph.value_withLoops_reverse`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function Set
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule SlicedTangle RenormalizedInvariant

universe v u w w'

section Category

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {κ : Type w}

/-- Isomorphisms of the ends that are equalities give an equality of lines. -/
lemma lineTurn_eq_eqToHom {κ' : Type w'} {F : κ → C} {F' : κ' → C}
    {T : TangleEnd κ → TangleEnd κ'} (ι : ∀ a, endObject F a ≅ endObject F' (T a)) :
    ∀ {l : List (TangleEnd κ)},
      (∀ a ∈ l, ∃ h : endObject F a = endObject F' (T a), (ι a).hom = eqToHom h) →
      ∃ h : endsObject F l = endsObject F' (l.map T), (lineTurn ι l).hom = eqToHom h
  | [], _ => ⟨rfl, rfl⟩
  | a :: l, hl => by
    obtain ⟨p, hp⟩ := hl a List.mem_cons_self
    obtain ⟨q, hq⟩ := lineTurn_eq_eqToHom ι fun b hb => hl b (List.mem_cons_of_mem _ hb)
    refine ⟨congrArg₂ (· ⊗ ·) p q, ?_⟩
    show (ι a).hom ⊗ₘ (lineTurn ι l).hom = _
    rw [hp, hq]
    have key : ∀ {A B A' B' : C} (p : A = A') (q : B = B'),
        eqToHom p ⊗ₘ eqToHom q = eqToHom (congrArg₂ (· ⊗ ·) p q) := by
      rintro A B A' B' rfl rfl
      simp
    exact key p q

namespace SlicedTangle

variable [BraidedCategory C] [RibbonCategory C]

/-- The isomorphisms of ends that turn the strands of the colours picked by `s` round, taking
the dual objects there. -/
def turnBackIso (H : κ → C) (s : κ → Bool) (a : TangleEnd κ) :
    endObject (colourBack H s) a ≅ endObject H (redirectEnd _root_.id s a) :=
  endBackIso (H a.1) (s a.1) a.2

/-- Turning strands round and taking the duals there matches the duality morphisms. -/
theorem matchesDualities_turnBackIso (H : κ → C) (s : κ → Bool) :
    MatchesDualities (redirectEnd_flip _root_.id s) (turnBackIso H s) where
  cup a := by
    have key : ∀ (q q' : TangleEnd κ) (hq : q.flip = q')
        (p : endObject _root_.id (TangleEnd.flip (H q.1, q.2)) =
          endObject _root_.id (H q'.1, q'.2)),
        cupMap _root_.id (H q.1, q.2) ≫ _ ◁ eqToHom p =
          cupMap H q ≫ _ ◁ eqToHom (congrArg (endObject H) hq) := by
      rintro ⟨c, _ | _⟩ _ rfl p <;> rfl
    exact ((matchesDualities_endBackIso H s).cup a).trans
      (key (redirectEnd _root_.id s a) _ (redirectEnd_flip _root_.id s a).symm _)
  cap a := by
    have key : ∀ (q q' : TangleEnd κ) (hq : q' = q.flip)
        (p : endObject _root_.id (H q'.1, q'.2) =
          endObject _root_.id (TangleEnd.flip (H q.1, q.2))),
        CategoryStruct.comp (endObject _root_.id (H q.1, q.2) ◁ eqToHom p)
            (capMap _root_.id (H q.1, q.2)) =
          CategoryStruct.comp (endObject H q ◁ eqToHom (congrArg (endObject H) hq))
            (capMap H q) := by
      rintro ⟨c, _ | _⟩ _ rfl p <;> rfl
    exact ((matchesDualities_endBackIso H s).cap a).trans (congrArg (CategoryStruct.comp _)
      (key (redirectEnd _root_.id s a) _ (redirectEnd_flip _root_.id s a) _))

variable {κ' : Type w'} {F F₁ : κ → C} {F' : κ' → C} {T : TangleEnd κ → TangleEnd κ'}
  {hT : ∀ a, T a.flip = (T a).flip}

/-- Isomorphic colours keep matching dualities. -/
theorem MatchesDualities.mapIso {ι : ∀ a, endObject F₁ a ≅ endObject F' (T a)}
    (hι : MatchesDualities hT ι) (e : ∀ c, F c ≅ F₁ c) :
    MatchesDualities hT fun a => endObjectMapIso e a ≪≫ ι a where
  cup a := by
    rw [← hι.cup a, ← cupMap_natural e a, Category.assoc, tensorHom_comp_tensorHom]
    rfl
  cap a := by
    rw [← capMap_natural e a, hι.cap a, tensorHom_comp_tensorHom_assoc]
    rfl

end SlicedTangle

end Category

variable {r : ℕ} [r.AtLeastTwo]

/-- The dual of a projective module is projective. -/
theorem UnrolledWeightModule.projective_rightDual (P : UnrolledWeightModule r) [Projective P] :
    Projective (Pᘁ : UnrolledWeightModule r) := by
  obtain ⟨X, ⟨R⟩⟩ := generated_of_projective P
  obtain ⟨e⟩ := nonempty_highestWeightModule_neg_iso_dual (r := r) Complex.I
  have hI : Projective ((idealGenerator r)ᘁ : UnrolledWeightModule r) :=
    Projective.of_iso e (projective_highestWeightModule fun n h => by
      simpa using congrArg Complex.im h)
  have := projective_tensor ((idealGenerator r)ᘁ : UnrolledWeightModule r)
    (Xᘁ : UnrolledWeightModule r)
  have h : Projective ((idealGenerator r ⊗ X)ᘁ : UnrolledWeightModule r) :=
    Projective.of_iso ((β_ _ _).symm ≪≫ (rightDualTensorIso (idealGenerator r) X).symm).symm.symm
      this
  exact Retract.projective (X := (Pᘁ : UnrolledWeightModule r))
    { i := (R.r)ᘁ
      r := (R.i)ᘁ
      retract := by rw [← comp_rightAdjointMate, R.retract, rightAdjointMate_id] }

/-- Two evaluations of the halves of a diagram, in colours carried to each other by isomorphisms
with the duals at the turned colours, have the same trace at the line between the halves. -/
private lemma typicalTrace_evalPath_turned (σ σ' : UnrolledWeightModule r → UnrolledWeightModule r)
    (s : UnrolledWeightModule r → Bool) (P : UnrolledWeightModule r → Prop)
    (e : ∀ W, σ W ≅ colourBack σ' s W)
    (hoff : ∀ W, ¬ P W → s W = false ∧ ∃ h : σ W = colourBack σ' s W, e W = eqToIso h)
    (hσ : ∀ m : List (TangleEnd (UnrolledWeightModule r)),
      m.map (Prod.map σ _root_.id) = m ↔ ∀ b ∈ m, ¬ P b.1)
    (hσ' : ∀ m : List (TangleEnd (UnrolledWeightModule r)),
      m.map (Prod.map σ' _root_.id) = m ↔ ∀ b ∈ m, ¬ P b.1)
    {l : List (TangleEnd (UnrolledWeightModule r))}
    {p q : List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))}
    (hp : IsPath [] p l) (hq : IsPath l q [])
    (hp' : IsPath [] (p.map (Slice.mapEnds (redirectEnd _root_.id s)
      (castBox (redirectEnd _root_.id s)))) (l.map (redirectEnd _root_.id s)))
    (hq' : IsPath (l.map (redirectEnd _root_.id s)) (q.map (Slice.mapEnds
      (redirectEnd _root_.id s) (castBox (redirectEnd _root_.id s)))) [])
    (hS : rightIdealGeneratedBy (idealGenerator r)
      (endsObject ((_root_.id : _ → UnrolledWeightModule r) ∘ σ) l))
    (hS' : rightIdealGeneratedBy (idealGenerator r)
      (endsObject ((_root_.id : _ → UnrolledWeightModule r) ∘ σ')
        (l.map (redirectEnd _root_.id s)))) :
    typicalTrace r _ hS'
        (evalPath (_root_.id ∘ σ') (pullCoupon _root_.id σ' couponColour (substituteBox σ')) _ hq' ≫
          evalPath (_root_.id ∘ σ')
            (pullCoupon _root_.id σ' couponColour (substituteBox σ')) _ hp') =
      typicalTrace r _ hS
        (evalPath (_root_.id ∘ σ) (pullCoupon _root_.id σ couponColour (substituteBox σ)) q hq ≫
          evalPath (_root_.id ∘ σ)
            (pullCoupon _root_.id σ couponColour (substituteBox σ)) p hp) := by
  let T : TangleEnd (UnrolledWeightModule r) → TangleEnd (UnrolledWeightModule r) :=
    redirectEnd _root_.id s
  let F : UnrolledWeightModule r → UnrolledWeightModule r := _root_.id ∘ σ
  let F' : UnrolledWeightModule r → UnrolledWeightModule r := _root_.id ∘ σ'
  let ι : ∀ b, endObject F b ≅ endObject F' (T b) := fun b =>
    endObjectMapIso (F := F) (F' := colourBack F' s) e b ≪≫ turnBackIso F' s b
  have hι : MatchesDualities (redirectEnd_flip _root_.id s) ι :=
    (matchesDualities_turnBackIso F' s).mapIso (F := F) e
  have hline : ∀ m : List (TangleEnd (UnrolledWeightModule r)), (∀ b ∈ m, ¬ P b.1) →
      m.map T = m ∧ ∃ h : endsObject F m = endsObject F' (m.map T),
        (lineTurn ι m).hom = eqToHom h := fun m hm => by
    refine ⟨(List.map_congr_left fun b hb => ?_).trans (List.map_id' m),
      lineTurn_eq_eqToHom ι fun ⟨W, o⟩ hb => ?_⟩
    · simp [T, redirectEnd, (hoff _ (hm b hb)).1]
    · obtain ⟨hs0, hW, he⟩ := hoff W (hm _ hb)
      obtain ⟨p₁, e₁⟩ : ∃ p : endObject F (W, o) = endObject (colourBack F' s) (W, o),
          (endObjectMapIso (F := F) (F' := colourBack F' s) e (W, o)).hom = eqToHom p := by
        have key : ∀ {A B : UnrolledWeightModule r} (p : A = B) (f : A ≅ B), f = eqToIso p →
            ∃ q : (Aᘁ : UnrolledWeightModule r) = (Bᘁ : UnrolledWeightModule r),
              (rightDualMapIso f.symm).hom = eqToHom q := by
          rintro A B rfl f rfl
          exact ⟨rfl, rightAdjointMate_id⟩
        cases o
        · exact key hW _ he
        · exact ⟨hW, congrArg Iso.hom he⟩
      obtain ⟨p₂, e₂⟩ : ∃ p, (endBackIso (F' W) (s W) o).hom = eqToHom p := by
        have key : ∀ (X : UnrolledWeightModule r) (b o : Bool), b = false →
            ∃ p, (endBackIso X b o).hom = eqToHom p := by
          rintro X _ (_ | _) rfl <;> exact ⟨rfl, rfl⟩
        exact key _ _ o hs0
      refine ⟨p₁.trans p₂, ?_⟩
      show CategoryStruct.comp (endObjectMapIso (F := F) (F' := colourBack F' s) e (W, o)).hom
        (endBackIso (F' W) (s W) o).hom = _
      rw [e₁, e₂]
      exact eqToHom_trans _ _
  have hcoupon : ∀ ⦃u m : List (TangleEnd (UnrolledWeightModule r))⦄
      (box : CouponColour (UnrolledWeightModule r) u m),
      (lineTurn ι u).hom ≫ pullCoupon (_root_.id : _ → UnrolledWeightModule r) σ' couponColour
          (substituteBox σ') (castBox T box) =
        pullCoupon (_root_.id : _ → UnrolledWeightModule r) σ couponColour (substituteBox σ) box ≫
          (lineTurn ι m).hom := by
    intro u m box
    have hiff : ∀ l : List (TangleEnd (UnrolledWeightModule r)),
        (∀ b ∈ l.map T, ¬ P b.1) ↔ ∀ b ∈ l, ¬ P b.1 := fun l =>
      ⟨fun h b hb => h (T b) (List.mem_map_of_mem hb), fun h b hb => by
        obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
        exact h b hb'⟩
    by_cases hum : (∀ b ∈ u, ¬ P b.1) ∧ ∀ b ∈ m, ¬ P b.1
    · obtain ⟨hu, pu, eu⟩ := hline u hum.1
      obtain ⟨hm, pm, em⟩ := hline m hum.2
      rw [eu, em]
      simp only [pullCoupon, couponColour, substituteBox, castBox,
        dif_pos (And.intro hu hm), dif_pos (And.intro ((hσ u).2 hum.1) ((hσ m).2 hum.2)),
        dif_pos (And.intro ((hσ' _).2 ((hiff u).2 hum.1)) ((hσ' _).2 ((hiff m).2 hum.2)))]
      simp
    · simp only [pullCoupon, couponColour, substituteBox, castBox,
        dif_neg fun (h' : _ ∧ _) => hum ⟨(hσ u).1 h'.1, (hσ m).1 h'.2⟩,
        dif_neg fun (h' : _ ∧ _) => hum ⟨(hiff u).1 ((hσ' _).1 h'.1), (hiff m).1 ((hσ' _).1 h'.2)⟩]
      simp
  have eq := evalPath_mapEnds (g := fun {_ _} b => castBox T b) hcoupon hι hq hq'
  have ep := evalPath_mapEnds (g := fun {_ _} b => castBox T b) hcoupon hι hp hp'
  replace eq := eq.trans (Category.comp_id _)
  replace ep := (Category.id_comp _).symm.trans ep
  replace eq := (Iso.eq_inv_comp _).2 eq
  refine (congrArg (typicalTrace r _ hS')
    ((congrArg₂ CategoryStruct.comp eq ep).trans (Category.assoc _ _ _))).trans ?_
  refine (isModifiedTrace_typicalTrace.cyclic hS' hS (lineTurn ι l).inv _).trans ?_
  refine congrArg (typicalTrace r _ hS) ((Category.assoc _ _ _).trans ?_)
  exact congrArg (CategoryStruct.comp _) ((Category.assoc _ _ _).trans
    ((congrArg (CategoryStruct.comp _) (Iso.hom_inv_id _)).trans (Category.comp_id _)))

namespace SpaceRibbonGraph

/-- There are placeholder colours, distinct and different from the colours of a graph and from two
other families of colours. -/
private lemma exists_placeholders_off (G : SpaceRibbonGraph r) {m : ℕ}
    (c c' : Fin m → UnrolledWeightModule r) :
    ∃ c₀ : Fin m → UnrolledWeightModule r, Function.Injective c₀ ∧
      ∀ i, c₀ i ∉ range G.1.strandColour ∧ c₀ i ∉ range c ∧ c₀ i ∉ range c' := by
  have : Infinite (UnrolledWeightModule r) :=
    Infinite.of_injective (highestWeightModule r) fun a b h =>
      eq_of_highestWeightModule_iso (eqToIso h)
  have hinf : (range G.1.strandColour ∪ (range c ∪ range c'))ᶜ.Infinite :=
    ((finite_range _).union ((finite_range _).union (finite_range _))).infinite_compl
  refine ⟨fun i => hinf.natEmbedding _ i,
    fun i j h => Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext h)), fun i => ?_⟩
  simpa [not_or] using (hinf.natEmbedding _ i).2

/-- **Running loops backwards with the opposite colours keeps the value.** -/
theorem value_withLoops_reverse (G : SpaceRibbonGraph r) (L : SpatialFramedLink)
    (s : Fin L.numComponents → Bool) (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd2 : Disjoint (L.reverseComponents s).toFramedLink.image G.1.image)
    (a : Fin L.numComponents → ℂ)
    (h : (G.withLoops L.toFramedLink
      (fun i => highestWeightModule r (a i)) hd).HasProjectiveStrand) :
    (G.withLoops (L.reverseComponents s).toFramedLink
        (fun i => highestWeightModule r (if s i then -a i else a i)) hd2).value =
      (G.withLoops L.toFramedLink (fun i => highestWeightModule r (a i)) hd).value := by
  classical
  let c : Fin L.numComponents → UnrolledWeightModule r := fun i => highestWeightModule r (a i)
  let c' : Fin L.numComponents → UnrolledWeightModule r := fun i =>
    highestWeightModule r (if s i then -a i else a i)
  obtain ⟨c₀, hc, hav'⟩ := G.exists_placeholders_off c c'
  have hav : ∀ i V, c₀ i = V →
      V ∉ range G.1.strandColour ∧ V ∉ range c ∧ V ∉ range c' := fun i V hV => hV ▸ hav' i
  have hG : ∀ i t, c₀ i ≠ G.1.strandColour t := fun i t h => (hav i _ h).1 ⟨t, rfl⟩
  let sκ : UnrolledWeightModule r → Bool := fun W => decide (∃ i, c₀ i = W ∧ s i = true)
  have hsκ : ∀ i, sκ (c₀ i) = s i := fun i => by
    cases h : s i <;> simp [sκ, hc.eq_iff, h]
  have hsκG : ∀ e, sκ (G.1.strandColour e) = false := fun e => by
    simp only [sκ, decide_eq_false_iff_not]
    exact fun ⟨i, hi, _⟩ => hG i e hi
  have hsκoff : ∀ W, (¬ ∃ i, c₀ i = W) → sκ W = false := fun W hW => by
    simp only [sκ, decide_eq_false_iff_not]
    exact fun ⟨i, hi, _⟩ => hW ⟨i, hi⟩
  -- the drawing and its reversal
  obtain ⟨G', d, hiso, hdraw⟩ :=
    Skein.RibbonLevel.exists_isIsotopic_isDrawing (G.withLoops L.toFramedLink c₀ hd)
  have hedge : ∀ i, sκ (G'.1.edgeColour i) = false := fun i => by
    obtain ⟨eL, eE, hcol⟩ := hiso.exists_strandEquiv
    obtain ⟨j, rfl⟩ := eE.surjective i
    rw [show G'.1.edgeColour (eE j) = (G.withLoops L.toFramedLink c₀ hd).1.edgeColour j from
      hcol (.inr j)]
    show sκ (Sum.elim (fun i => i.elim0) G.1.edgeColour (finSumFinEquiv.symm j)) = false
    rcases finSumFinEquiv.symm j with k | k
    · exact k.elim0
    · exact hsκG (.inr k)
  let T : TangleEnd (UnrolledWeightModule r) → TangleEnd (UnrolledWeightModule r) :=
    redirectEnd _root_.id sκ
  have hTfix : ∀ b : TangleEnd (UnrolledWeightModule r), sκ b.1 = false → T b = b := fun b hb => by
    simp [T, redirectEnd, hb]
  have hmap : ∀ m : List (TangleEnd (UnrolledWeightModule r)), (∀ b ∈ m, sκ b.1 = false) →
      m.map T = m := fun m hm =>
    (List.map_congr_left fun b hb => hTfix b (hm b hb)).trans (List.map_id' m)
  have hgfix : ∀ j, (⟨_, _, castBox T (G'.1.label j).box⟩ :
      CouponLabel _ (CouponColour (UnrolledWeightModule r))) = G'.1.label j := fun j => by
    refine CouponLabel.mk_castBox T _ ?_ ?_ <;> refine hmap _ fun b hb => ?_ <;>
      obtain ⟨i, hi⟩ := G'.1.exists_edgeColour_eq j (a := b) (by simp [hb]) <;>
      rw [← hi] <;> exact hedge i
  let d' : ClosedRibbonGraphDiagram (UnrolledWeightModule r) :=
    d.mapEnds T (castBox T) (redirectEnd_flip _root_.id sκ)
  have hd' : Skein.IsDrawing (Skein.RibbonPicture.ofGraph (G'.reverseLoops sκ).1) d' :=
    hdraw.reverseLoops sκ hedge (castBox T) hgfix
  have hK : L.reverseComponents (fun i => sκ (c₀ i)) = L.reverseComponents s :=
    congrArg L.reverseComponents (funext hsκ)
  have hiso' : (G.withLoops (L.reverseComponents s).toFramedLink c₀ hd2).IsIsotopic
      (G'.reverseLoops sκ) := by
    refine Relation.EqvGen.trans _ _ _ ?_ (hiso.reverseLoops sκ)
    refine Relation.EqvGen.symm _ _ ?_
    have key : ∀ f, f = s → ∀ hf : Disjoint (L.reverseComponents f).toFramedLink.image G.1.image,
        (((G.withLoops L.toFramedLink c₀ hd).reverseLoops sκ).IsIsotopic
          (G.withLoops (L.reverseComponents f).toFramedLink c₀ hf)) →
        ((G.withLoops L.toFramedLink c₀ hd).reverseLoops sκ).IsIsotopic
          (G.withLoops (L.reverseComponents s).toFramedLink c₀ hd2) := by
      rintro f rfl hf H
      exact H
    exact key (fun i => sκ (c₀ i)) (funext hsκ) (hK.symm ▸ hd2)
      (G.withLoops_reverseComponents_isIsotopic L sκ c₀ hsκG hd _)
  -- a line at a projective colour
  let σ := extend c₀ c id
  let σ' := extend c₀ c' id
  let F : UnrolledWeightModule r → UnrolledWeightModule r := _root_.id ∘ σ
  let F' : UnrolledWeightModule r → UnrolledWeightModule r := _root_.id ∘ σ'
  have hoff : ∀ W, (¬ ∃ i, c₀ i = W) → F W = W ∧ F' W = W := fun W hW =>
    ⟨extend_apply' c id W hW, extend_apply' c' id W hW⟩
  have hon : ∀ W (hW : ∃ i, c₀ i = W),
      F W = c hW.choose ∧ F' W = c' hW.choose ∧ sκ W = s hW.choose := fun W hW => by
    refine ⟨?_, ?_, ?_⟩ <;> conv_lhs => rw [← hW.choose_spec]
    exacts [hc.extend_apply c id _, hc.extend_apply c' id _, hsκ _]
  have hFF' : ∀ W, Nonempty (F W ≅ colourBack F' sκ W) := fun W => by
    by_cases hW : ∃ i, c₀ i = W
    · obtain ⟨h₁, h₂, h₃⟩ := hon W hW
      cases hs : s hW.choose
      · exact ⟨eqToIso (by simp [colourBack, h₁, h₂, h₃, c, c', hs])⟩
      · obtain ⟨e⟩ := nonempty_highestWeightModule_neg_iso_dual (r := r) (-a hW.choose)
        exact ⟨eqToIso (h₁.trans (congrArg (highestWeightModule r) (neg_neg _).symm)) ≪≫ e ≪≫
          eqToIso (by
            simp only [colourBack, h₃, hs, cond_true]
            exact congrArg (fun X : UnrolledWeightModule r => (Xᘁ : UnrolledWeightModule r))
              (h₂.trans (by simp [c', hs])).symm)⟩
    · exact ⟨eqToIso (by simp [colourBack, hoff W hW, hsκoff W hW])⟩
  let e : ∀ W, F W ≅ colourBack F' sκ W := fun W =>
    if hW : ∃ i, c₀ i = W then (hFF' W).some
    else eqToIso (by simp [colourBack, hoff W hW, hsκoff W hW])
  have hproj : ∀ W, Projective (σ W) → Projective (σ' W) := fun W hP => by
    by_cases hW : ∃ i, c₀ i = W
    · obtain ⟨h₁, h₂, -⟩ := hon W hW
      have hP' : Projective (c hW.choose) := by rw [← h₁]; exact hP
      obtain ⟨e⟩ := nonempty_highestWeightModule_neg_iso_dual (r := r) (a hW.choose)
      show Projective (F' W)
      rw [h₂]
      show Projective (highestWeightModule r (if s hW.choose then _ else _))
      split_ifs
      · exact Projective.of_iso e.symm (projective_rightDual _)
      · exact hP'
    · show Projective (F' W)
      rw [(hoff W hW).2, ← (hoff W hW).1]
      exact hP
  obtain ⟨V, ⟨t, ht⟩, hV⟩ :
      ∃ V, (∃ t, (G.withLoops L.toFramedLink c₀ hd).1.strandColour t = V) ∧ Projective (σ V) := by
    obtain ⟨t, ht⟩ := h
    have cast : ∀ {A B : UnrolledWeightModule r}, A = B → Projective B → Projective A :=
      fun e hB => e ▸ hB
    rcases t with i | i
    · revert ht
      refine Fin.addCases (m := L.numComponents) (n := G.1.numLoops) (fun j ht => ?_)
        (fun j ht => ?_) i
      · have hj : Projective (c j) := Fin.append_left c G.1.loopColour j ▸ ht
        exact ⟨c₀ j, ⟨.inl (Fin.castAdd _ j), Fin.append_left c₀ G.1.loopColour j⟩,
          cast (hc.extend_apply c id j) hj⟩
      · have hj : Projective (G.1.strandColour (.inl j)) :=
          cast (Fin.append_right c G.1.loopColour j).symm ht
        exact ⟨_, ⟨.inl (Fin.natAdd _ j), Fin.append_right c₀ G.1.loopColour j⟩,
          cast (G.extend_strandColour (L := L.toFramedLink) (c := c₀) hG c (.inl j)) hj⟩
    · have hi : Projective (Sum.elim (fun j => j.elim0) G.1.edgeColour (finSumFinEquiv.symm i)) :=
        ht
      refine ⟨_, ⟨.inr i, rfl⟩, ?_⟩
      show Projective (σ (Sum.elim (fun j => j.elim0) G.1.edgeColour (finSumFinEquiv.symm i)))
      revert hi
      rcases finSumFinEquiv.symm i with j | j
      · exact j.elim0
      · exact fun hi =>
          cast (G.extend_strandColour (L := L.toFramedLink) (c := c₀) hG c (.inr j)) hi
  obtain ⟨t', ht'⟩ := (hiso.exists_strandColour_eq_iff V).1 ⟨t, ht⟩
  obtain ⟨x, hx, b, hb, hbc⟩ := Skein.RibbonLevel.exists_end_of_isDrawing hdraw t'
  obtain ⟨l, p, q, hp, hq, epq, hbl⟩ := d.exists_line_of_end hx hb
  have hl : ∃ b ∈ l, Projective (σ b.1) := ⟨b, hbl, (hbc.trans ht').symm ▸ hV⟩
  have hl' : ∃ b ∈ l.map T, Projective (σ' b.1) := by
    obtain ⟨b, hb, hP⟩ := hl
    exact ⟨T b, List.mem_map_of_mem hb, hproj _ hP⟩
  have hS := generated_endsObject_comp hl
  have hS' := generated_endsObject_comp hl'
  obtain ⟨G₁, hiso₁, hd₁⟩ := G.exists_isDrawing_substitute hc hG hd hiso hdraw c
  obtain ⟨G₂, hiso₂, hd₂⟩ :=
    G.exists_isDrawing_substitute (L := (L.reverseComponents s).toFramedLink) hc hG hd2 hiso' hd' c'
  have hp' : IsPath [] (p.map (Slice.mapEnds T (castBox T))) (l.map T) :=
    hp.mapEnds T _ (redirectEnd_flip _root_.id sκ)
  have hq' : IsPath (l.map T) (q.map (Slice.mapEnds T (castBox T))) [] :=
    hq.mapEnds T _ (redirectEnd_flip _root_.id sκ)
  have epq' : d'.slices = p.map (Slice.mapEnds T (castBox T)) ++
      q.map (Slice.mapEnds T (castBox T)) := (congrArg (List.map _) epq).trans List.map_append
  show (G.withLoops (L.reverseComponents s).toFramedLink c' hd2).value =
    (G.withLoops L.toFramedLink c hd).value
  rw [value_eq_trace hiso₁ hd₁ hp hq epq hl hS, value_eq_trace hiso₂ hd₂ hp' hq' epq' hl' hS']
  have hfix : ∀ (c₁ : Fin L.numComponents → UnrolledWeightModule r), (∀ i, c₀ i ∉ range c₁) →
      ∀ m : List (TangleEnd (UnrolledWeightModule r)),
        (m.map (Prod.map (extend c₀ c₁ id) _root_.id) = m ↔ ∀ b ∈ m, ¬ ∃ i, c₀ i = b.1) := by
    refine fun c₁ hne m => ⟨fun h b hb ⟨i, hi⟩ => ?_, fun h => map_ends_eq_self fun b hb =>
      extend_apply' _ _ _ (h b hb)⟩
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hb
    have := congrArg (fun l => (l[n]?).map Prod.fst) h
    simp [List.getElem?_eq_getElem hn] at this
    rw [← hi, hc.extend_apply] at this
    exact hne i ⟨i, this⟩
  refine typicalTrace_evalPath_turned σ σ' sκ (fun W => ∃ i, c₀ i = W) e (fun W hW => ?_)
    (hfix c fun i => (hav i _ rfl).2.1) (hfix c' fun i => (hav i _ rfl).2.2) hp hq hp' hq' hS hS'
  exact ⟨hsκoff W hW, ((hoff W hW).1.trans
    ((hoff W hW).2.symm.trans (by simp [colourBack, hsκoff W hW, F']))),
    dif_neg hW⟩

end SpaceRibbonGraph

end Canon

end
