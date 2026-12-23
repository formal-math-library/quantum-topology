import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LineValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Recolour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationColourIso

/-!
# The value sees the colours of added loops only up to isomorphism

One drawing with placeholder colours serves both colourings, and its evaluation is natural in the
colours, so the traces at a line with a projective colour agree.

## Main results

* `Canon.SpaceRibbonGraph.value_withLoops_iso`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function Set
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule SlicedTangle RenormalizedInvariant

universe v u w

/-- Equalities of the colours at the ends of a line give the equality of its objects. -/
lemma endsObjectMapIso_eq_eqToHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {κ : Type w} {F F' : κ → C} (e : ∀ c, F c ≅ F' c) :
    ∀ {s : List (TangleEnd κ)}, (∀ a ∈ s, ∃ h : F a.1 = F' a.1, e a.1 = eqToIso h) →
      ∃ h : endsObject F s = endsObject F' s, (endsObjectMapIso e s).hom = eqToHom h
  | [], _ => ⟨rfl, rfl⟩
  | a :: s, hs => by
    obtain ⟨h, he⟩ := hs a List.mem_cons_self
    obtain ⟨h', e'⟩ := endsObjectMapIso_eq_eqToHom e fun b hb => hs b (List.mem_cons_of_mem _ hb)
    obtain ⟨p, ep⟩ : ∃ p : endObject F a = endObject F' a,
        (endObjectMapIso e a).hom = eqToHom p := by
      obtain ⟨c, _ | _⟩ := a
      · have key : ∀ {A B : C} (p : A = B) (f : A ≅ B), f = eqToIso p →
            ∃ q : (Aᘁ : C) = (Bᘁ : C), (rightDualMapIso f.symm).hom = eqToHom q := by
          rintro A B rfl f rfl
          exact ⟨rfl, rightAdjointMate_id⟩
        exact key h _ he
      · exact ⟨h, congrArg Iso.hom he⟩
    refine ⟨congrArg₂ (· ⊗ ·) p h', ?_⟩
    show (endObjectMapIso e a).hom ⊗ₘ (endsObjectMapIso e s).hom = _
    rw [ep, e']
    have key : ∀ {A B A' B' : C} (p : A = A') (q : B = B'),
        eqToHom p ⊗ₘ eqToHom q = eqToHom (congrArg₂ (· ⊗ ·) p q) := by
      rintro A B A' B' rfl rfl
      simp
    exact key p h'

variable {r : ℕ} [r.AtLeastTwo]

namespace SpaceRibbonGraph

/-- **Isomorphic colours of added loops give the same value.** -/
theorem value_withLoops_iso (G : SpaceRibbonGraph r)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hd : Disjoint L.image G.1.image)
    (c c' : Fin L.numComponents → UnrolledWeightModule r) (e : ∀ i, c i ≅ c' i)
    (h : (G.withLoops L c hd).HasProjectiveStrand) :
    (G.withLoops L c hd).value = (G.withLoops L c' hd).value := by
  classical
  have : Infinite (UnrolledWeightModule r) :=
    Infinite.of_injective (highestWeightModule r) fun a b h =>
      eq_of_highestWeightModule_iso (eqToIso h)
  have hinf : (range G.1.strandColour ∪ (range c ∪ range c'))ᶜ.Infinite :=
    ((finite_range _).union ((finite_range _).union (finite_range _))).infinite_compl
  let c₀ : Fin L.numComponents → UnrolledWeightModule r := fun i => hinf.natEmbedding _ i
  have hc : Function.Injective c₀ := fun i j h =>
    Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext h))
  have hav : ∀ i V, c₀ i = V →
      V ∉ range G.1.strandColour ∧ V ∉ range c ∧ V ∉ range c' := fun i V hV => by
    have := (hinf.natEmbedding _ i).2
    subst hV
    simpa [not_or, c₀] using this
  have hG : ∀ i t, c₀ i ≠ G.1.strandColour t := fun i t h => (hav i _ h).1 ⟨t, rfl⟩
  -- a drawing and a line at a projective colour
  obtain ⟨G', d, hiso, hdraw⟩ :=
    Skein.RibbonLevel.exists_isIsotopic_isDrawing (G.withLoops L c₀ hd)
  let σ := extend c₀ c id
  let σ' := extend c₀ c' id
  obtain ⟨V, ⟨t, ht⟩, hV, hV'⟩ : ∃ V, (∃ t, (G.withLoops L c₀ hd).1.strandColour t = V) ∧
      Projective (σ V) ∧ Projective (σ' V) := by
    obtain ⟨t, ht⟩ := h
    have cast : ∀ {A B : UnrolledWeightModule r}, A = B → Projective B → Projective A :=
      fun e hB => e ▸ hB
    rcases t with i | i
    · revert ht
      refine Fin.addCases (m := L.numComponents) (n := G.1.numLoops) (fun j ht => ?_)
        (fun j ht => ?_) i
      · have hj : Projective (c j) := Fin.append_left c G.1.loopColour j ▸ ht
        exact ⟨c₀ j, ⟨.inl (Fin.castAdd _ j), Fin.append_left c₀ G.1.loopColour j⟩,
          cast (hc.extend_apply c id j) hj,
          cast (hc.extend_apply c' id j) (Projective.of_iso (e j) hj)⟩
      · have hj : Projective (G.1.strandColour (.inl j)) :=
          cast (Fin.append_right c G.1.loopColour j).symm ht
        exact ⟨_, ⟨.inl (Fin.natAdd _ j), Fin.append_right c₀ G.1.loopColour j⟩,
          cast (G.extend_strandColour hG c (.inl j)) hj,
          cast (G.extend_strandColour hG c' (.inl j)) hj⟩
    · have hi : Projective (Sum.elim (fun j => j.elim0) G.1.edgeColour (finSumFinEquiv.symm i)) :=
      ht
      refine ⟨_, ⟨.inr i, rfl⟩, ?_⟩
      show Projective (σ (Sum.elim (fun j => j.elim0) G.1.edgeColour (finSumFinEquiv.symm i))) ∧
        Projective (σ' (Sum.elim (fun j => j.elim0) G.1.edgeColour (finSumFinEquiv.symm i)))
      revert hi
      rcases finSumFinEquiv.symm i with j | j
      · exact j.elim0
      · exact fun hi => ⟨cast (G.extend_strandColour hG c (.inr j)) hi,
          cast (G.extend_strandColour hG c' (.inr j)) hi⟩
  obtain ⟨t', ht'⟩ := (hiso.exists_strandColour_eq_iff V).1 ⟨t, ht⟩
  obtain ⟨x, hx, a, ha, hac⟩ := Skein.RibbonLevel.exists_end_of_isDrawing hdraw t'
  have haV : a.1 = V := hac.trans ht'
  obtain ⟨s, p, q, hp, hq, epq, has⟩ := d.exists_line_of_end hx ha
  have hs : ∃ b ∈ s, Projective (σ b.1) := ⟨a, has, haV.symm ▸ hV⟩
  have hs' : ∃ b ∈ s, Projective (σ' b.1) := ⟨a, has, haV.symm ▸ hV'⟩
  have hS := generated_endsObject_comp hs
  have hS' := generated_endsObject_comp hs'
  obtain ⟨G₁, hiso₁, hd₁⟩ := G.exists_isDrawing_substitute hc hG hd hiso hdraw c
  obtain ⟨G₂, hiso₂, hd₂⟩ := G.exists_isDrawing_substitute hc hG hd hiso hdraw c'
  rw [value_eq_trace hiso₁ hd₁ hp hq epq hs hS, value_eq_trace hiso₂ hd₂ hp hq epq hs' hS']
  -- the isomorphisms of the colours
  let F : UnrolledWeightModule r → UnrolledWeightModule r := _root_.id ∘ σ
  let F' : UnrolledWeightModule r → UnrolledWeightModule r := _root_.id ∘ σ'
  have hoff : ∀ W, (¬ ∃ i, c₀ i = W) → F W = W ∧ F' W = W := fun W hW =>
    ⟨extend_apply' c id W hW, extend_apply' c' id W hW⟩
  have hon : ∀ W (hW : ∃ i, c₀ i = W), F W = c hW.choose ∧ F' W = c' hW.choose := fun W hW => by
    constructor <;> conv_lhs => rw [← hW.choose_spec]
    exacts [hc.extend_apply c id _, hc.extend_apply c' id _]
  let φ : ∀ W, F W ≅ F' W := fun W => if hW : ∃ i, c₀ i = W
    then eqToIso (hon W hW).1 ≪≫ e hW.choose ≪≫ eqToIso (hon W hW).2.symm
    else eqToIso ((hoff W hW).1.trans (hoff W hW).2.symm)
  have hfix : ∀ (c₁ : Fin L.numComponents → UnrolledWeightModule r), (∀ i, c₀ i ∉ range c₁) →
      ∀ l : List (TangleEnd (UnrolledWeightModule r)),
        (l.map (Prod.map (extend c₀ c₁ id) _root_.id) = l ↔ ∀ b ∈ l, ¬ ∃ i, c₀ i = b.1) := by
    refine fun c₁ hne l => ⟨fun h b hb ⟨i, hi⟩ => ?_, fun h => map_ends_eq_self fun b hb =>
      extend_apply' _ _ _ (h b hb)⟩
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hb
    have := congrArg (fun l => (l[n]?).map Prod.fst) h
    simp [List.getElem?_eq_getElem hn] at this
    rw [← hi, hc.extend_apply] at this
    exact hne i ⟨i, this⟩
  have hcoupon : ∀ ⦃l m : List (TangleEnd (UnrolledWeightModule r))⦄
      (box : CouponColour (UnrolledWeightModule r) l m),
      pullCoupon (_root_.id : _ → UnrolledWeightModule r) σ couponColour (substituteBox σ) box ≫
          (endsObjectMapIso φ m).hom =
        (endsObjectMapIso φ l).hom ≫
          pullCoupon (_root_.id : _ → UnrolledWeightModule r) σ' couponColour
            (substituteBox σ') box := by
    intro l m box
    have h₁ := hfix c fun i => (hav i _ rfl).2.1
    have h₂ := hfix c' fun i => (hav i _ rfl).2.2
    by_cases hl : (∀ b ∈ l, ¬ ∃ i, c₀ i = b.1) ∧ ∀ b ∈ m, ¬ ∃ i, c₀ i = b.1
    · obtain ⟨pl, el⟩ := endsObjectMapIso_eq_eqToHom φ (s := l) fun b hb =>
        ⟨_, dif_neg (hl.1 b hb)⟩
      obtain ⟨pm, em⟩ := endsObjectMapIso_eq_eqToHom φ (s := m) fun b hb =>
        ⟨_, dif_neg (hl.2 b hb)⟩
      rw [el, em]
      simp only [σ, σ', pullCoupon, couponColour, substituteBox, castBox,
        dif_pos (And.intro ((h₁ l).2 hl.1) ((h₁ m).2 hl.2)),
        dif_pos (And.intro ((h₂ l).2 hl.1) ((h₂ m).2 hl.2))]
      simp
    · simp only [σ, σ', pullCoupon, couponColour, substituteBox, castBox,
        dif_neg fun (h' : _ ∧ _) => hl ⟨(h₁ l).1 h'.1, (h₁ m).1 h'.2⟩,
        dif_neg fun (h' : _ ∧ _) => hl ⟨(h₂ l).1 h'.1, (h₂ m).1 h'.2⟩]
      simp
  have eq := evalPath_natural φ hcoupon q hq
  have ep := evalPath_natural φ hcoupon p hp
  replace eq := (Category.comp_id _).symm.trans eq
  replace ep := ep.trans (Category.id_comp _)
  rw [eq, ← ep]
  refine (congrArg (typicalTrace r _ hS) (Category.assoc _ _ _)).trans ?_
  refine (isModifiedTrace_typicalTrace.cyclic hS hS' (endsObjectMapIso φ s).hom _).trans ?_
  exact congrArg (typicalTrace r _ hS') (Category.assoc _ _ _)

end SpaceRibbonGraph

end Canon

end
