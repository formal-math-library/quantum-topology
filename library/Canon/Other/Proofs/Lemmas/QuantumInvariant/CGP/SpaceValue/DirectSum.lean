import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LineValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Recolour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationSum
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.LoopColour

/-!
# The value is additive on direct sums in the colour of a loop

A drawing of a graph with a loop of a placeholder colour gives the values for all colours of the
loop. The choices of a summand at the ends of that colour that are carried along the drawing are
the two constant ones, so the trace at a line with a projective colour is additive.

## Main results

* `Canon.SpaceRibbonGraph.value_withLoops_eq_add`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function Set
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule SlicedTangle RenormalizedInvariant

universe v u w

section Lines

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {κ : Type w}

/-- Morphisms of the colours that are equalities at the ends of a line give the equality of its
objects. -/
lemma endsHom_eq_eqToHom {F F' : κ → C} (φ : ∀ c, F c ⟶ F' c) (ψ : ∀ c, F' c ⟶ F c) :
    ∀ {s : List (TangleEnd κ)}, (∀ a ∈ s, ∃ h : F a.1 = F' a.1,
      φ a.1 = eqToHom h ∧ ψ a.1 = eqToHom h.symm) →
      ∃ h : endsObject F s = endsObject F' s, endsHom (endHom φ ψ) s = eqToHom h
  | [], _ => ⟨rfl, rfl⟩
  | a :: s, hs => by
    obtain ⟨h, hφ, hψ⟩ := hs a List.mem_cons_self
    obtain ⟨h', e⟩ := endsHom_eq_eqToHom φ ψ fun b hb => hs b (List.mem_cons_of_mem _ hb)
    have he : ∃ p : endObject F a = endObject F' a, endHom φ ψ a = eqToHom p := by
      obtain ⟨c, _ | _⟩ := a
      · have key : ∀ {A B : C} (p : A = B) (g : B ⟶ A), g = eqToHom p.symm →
            ∃ q : (Aᘁ : C) = (Bᘁ : C), gᘁ = eqToHom q := by
          rintro A B rfl g rfl
          exact ⟨rfl, rightAdjointMate_id⟩
        exact key h _ hψ
      · exact ⟨h, hφ⟩
    obtain ⟨p, ep⟩ := he
    refine ⟨congrArg₂ (· ⊗ ·) p h', ?_⟩
    show endHom φ ψ a ⊗ₘ endsHom (endHom φ ψ) s = _
    rw [ep, e, tensorHom_def]
    have key : ∀ {A B A' B' : C} (p : A = A') (q : B = B'),
        (eqToHom p ▷ B) ≫ (A' ◁ eqToHom q) = eqToHom (congrArg₂ (· ⊗ ·) p q) := by
      rintro A B A' B' rfl rfl
      simp
    exact key p h'

end Lines

/-- Choices on two words make choices on the word of both. -/
lemma ColourSplit.append_mem_chains {κ : Type w}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type u} {δ : κ}
    {p q : List (Slice κ Coupon)} {U V : List (List Bool)} (hU : U ∈ ColourSplit.chains δ p)
    (hV : V ∈ ColourSplit.chains δ q) : U ++ V ∈ ColourSplit.chains δ (p ++ q) := by
  induction p generalizing U with
  | nil =>
    obtain rfl : U = [] := Finset.mem_singleton.1 hU
    exact hV
  | cons x p ih =>
    obtain ⟨⟨A, As⟩, h, rfl⟩ := Finset.mem_image.1 hU
    obtain ⟨hA, hAs⟩ := Finset.mem_product.1 h
    exact Finset.mem_image.2 ⟨(A, As ++ V), Finset.mem_product.2 ⟨hA, ih hAs⟩, rfl⟩

variable {r : ℕ} [r.AtLeastTwo]

namespace SpaceRibbonGraph

/-- A drawing with placeholder colour `δ` on the loop: under every substitution for `δ` it draws
the graph with the loop of that colour. -/
theorem exists_loopDrawing (G : SpaceRibbonGraph r) (hG : G.HasProjectiveStrand)
    (U : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hU : U.numComponents = 1)
    (hd : Disjoint U.image G.1.image) (T : Finset (UnrolledWeightModule r)) :
    ∃ (δ : UnrolledWeightModule r) (d : ClosedRibbonGraphDiagram (UnrolledWeightModule r))
      (V : UnrolledWeightModule r),
      δ ∉ T ∧ V ≠ δ ∧ Projective V ∧ (∃ x ∈ d.slices, ∃ a ∈ x.src ++ x.tgt, a.1 = V) ∧
      (∃ x ∈ d.slices, ∃ a ∈ x.tgt, a.1 = δ) ∧
      (∀ Us ∈ ColourSplit.chains δ d.slices, ColourSplit.IsChain [] d.slices Us →
        ∃ b, Us = ColourSplit.constChain δ b d.slices) ∧
      ∀ Z, ∃ σ : UnrolledWeightModule r → UnrolledWeightModule r, σ δ = Z ∧
        (∀ c, c ≠ δ → σ c = c) ∧ ∃ G' : SpaceRibbonGraph r,
          (G.withLoops U (fun _ => Z) hd).IsIsotopic G' ∧
          Skein.IsDrawing (Skein.RibbonPicture.ofGraph G'.1)
            (d.mapColours σ (substituteBox σ)) := by
  classical
  obtain ⟨c₀, hc₀, hG₀⟩ := G.exists_placeholders (T.card + 1)
  obtain ⟨k, hk⟩ : ∃ k, c₀ k ∉ T := by
    by_contra! h
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (T.card + 1)))) (t := T)
      c₀ (fun k _ => h k) hc₀.injOn
    simp at this
  let δ := c₀ k
  have : Subsingleton (Fin U.numComponents) := hU ▸ inferInstance
  have i₀ : Fin U.numComponents := ⟨0, hU ▸ Nat.one_pos⟩
  let c : Fin U.numComponents → UnrolledWeightModule r := fun _ => δ
  have hc : Function.Injective c := fun i j _ => Subsingleton.elim i j
  have hcG : ∀ (i : Fin U.numComponents) e, c i ≠ G.1.strandColour e := fun _ e => hG₀ k e
  obtain ⟨e₀, he₀⟩ := hG
  let G₀ := G.withLoops U c hd
  have hmem : ∃ e, G₀.1.strandColour e = G.1.strandColour e₀ := by
    rcases e₀ with i | i
    · exact ⟨.inl (Fin.natAdd _ i), Fin.append_right c G.1.loopColour i⟩
    · refine ⟨.inr (finSumFinEquiv (.inr i)), ?_⟩
      show Sum.elim (fun i => i.elim0) G.1.edgeColour
        (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) = G.1.edgeColour i
      rw [Equiv.symm_apply_apply]
      rfl
  obtain ⟨eV, heV⟩ := hmem
  obtain ⟨-, G', d, hiso, hdraw, -⟩ :=
    exists_hasValue G₀ ⟨eV, by rw [heV]; exact he₀⟩
  obtain ⟨eL, eE, hcol⟩ := hiso.exists_strandEquiv
  -- the colour of the loop
  let i₁ : Fin G'.1.numLoops := eL (Fin.castAdd G.1.numLoops i₀)
  have hi₁ : G'.1.loopColour i₁ = δ := (hcol (.inl _)).trans (Fin.append_left c G.1.loopColour i₀)
  have huniq : ∀ e, G'.1.strandColour e = δ → e = .inl i₁ := fun e he => by
    obtain ⟨e, rfl⟩ := (Equiv.sumCongr eL eE).surjective e
    rw [hcol] at he
    rcases e with i | i
    · refine congrArg (fun j => Sum.inl (eL j)) ?_
      revert he
      refine Fin.addCases (m := U.numComponents) (fun j _ => ?_) (fun j he => ?_) i
      · exact congrArg _ (Subsingleton.elim j i₀)
      · exact absurd ((Fin.append_right c G.1.loopColour j).symm.trans he).symm (hcG i₀ (.inl j))
    · have he' : Sum.elim (fun j => j.elim0) G.1.edgeColour (finSumFinEquiv.symm i) = δ := he
      revert he'
      rcases finSumFinEquiv.symm i with j | j
      · exact j.elim0
      · exact fun he' => absurd he'.symm (hcG i₀ (.inr j))
  have hbox : ∀ x ∈ d.slices, ∀ ⦃s t : List (TangleEnd (UnrolledWeightModule r))⦄
      (box : CouponColour (UnrolledWeightModule r) s t), x.gen = .coupon box →
        ∀ a ∈ s ++ t, a.1 ≠ δ :=
    hdraw.forall_couponLabel (fun l => ∀ a ∈ l.bottom ++ l.top, a.1 ≠ δ) fun j a ha e => by
      obtain ⟨i, hi⟩ := G'.1.exists_edgeColour_eq j ha
      exact Sum.inr_ne_inl (huniq (.inr i) (hi.trans e))
  obtain ⟨hconn, hsep⟩ := Skein.isPreconnected_colourSet_loop i₁ hi₁ huniq
  refine ⟨δ, d, G.1.strandColour e₀, hk, fun e => hcG i₀ e₀ e.symm, he₀, ?_, ?_,
    fun Us => hdraw.exists_eq_constChain hbox hsep hconn, fun Z => ?_⟩
  · obtain ⟨x, hx, a, ha, e⟩ :=
      Skein.RibbonLevel.exists_end_of_isDrawing hdraw (Equiv.sumCongr eL eE eV)
    exact ⟨x, hx, a, ha, e.trans ((hcol eV).trans heV)⟩
  · obtain ⟨x, hx, a, ha, e⟩ := Skein.RibbonLevel.exists_end_of_isDrawing hdraw (Sum.inl i₁)
    obtain ⟨s, p, q, hp, -, epq, has⟩ := d.exists_line_of_end hx ha
    rcases IsPath.eq_or_exists_tgt hp with rfl | ⟨z, hz, rfl⟩
    · simp at has
    · exact ⟨z, epq ▸ List.mem_append_left q hz, a, has, e.trans hi₁⟩
  · refine ⟨extend c (fun _ => Z) id, hc.extend_apply _ _ i₀, fun b hb => ?_,
      G.exists_isDrawing_substitute hc hcG hd hiso hdraw fun _ => Z⟩
    exact extend_apply' _ _ _ fun ⟨_, h⟩ => hb h.symm

/-- **The value is additive on direct sums in the colour of a loop.** -/
theorem value_withLoops_eq_add (G : SpaceRibbonGraph r) (hG : G.HasProjectiveStrand)
    (U : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hU : U.numComponents = 1)
    (hd : Disjoint U.image G.1.image) {Y A B : UnrolledWeightModule r} (i : A ⟶ Y) (q : Y ⟶ A)
    (i' : B ⟶ Y) (q' : Y ⟶ B) (hiq : i ≫ q = 𝟙 A) (hiq' : i' ≫ q' = 𝟙 B) (h₁ : i ≫ q' = 0)
    (h₂ : i' ≫ q = 0) (htot : q ≫ i + q' ≫ i' = 𝟙 Y) :
    (G.withLoops U (fun _ => Y) hd).value =
      (G.withLoops U (fun _ => A) hd).value + (G.withLoops U (fun _ => B) hd).value := by
  classical
  obtain ⟨δ, d, V, hδT, hVδ, hV, ⟨x, hx, a, ha, haV⟩, hδ, hconst, hsub⟩ :=
    G.exists_loopDrawing hG U hU hd {Y, A, B}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hδT
  obtain ⟨σ, hσ, hσ', GY, hisoY, hdY⟩ := hsub Y
  choose τ hτ hτ' Gb hisob hdb using fun b : Bool => hsub (bif b then A else B)
  obtain ⟨s, p, w, hp, hw, epw, has⟩ := d.exists_line_of_end hx ha
  have hσV : σ a.1 = V := by rw [haV]; exact hσ' V hVδ
  have hτV : ∀ b, τ b a.1 = V := fun b => by rw [haV]; exact hτ' b V hVδ
  have hs₀ : ∃ c ∈ s, Projective (σ c.1) := ⟨a, has, hσV.symm ▸ hV⟩
  have hs : ∀ b, ∃ c ∈ s, Projective (τ b c.1) := fun b => ⟨a, has, (hτV b).symm ▸ hV⟩
  have hS := generated_endsObject_comp hs₀
  have hSb := fun b => generated_endsObject_comp (hs b)
  -- the splitting of the colours
  let inc : ∀ b : Bool, (bif b then A else B) ⟶ Y := fun b => Bool.rec i' i b
  let prj : ∀ b : Bool, Y ⟶ (bif b then A else B) := fun b => Bool.rec q' q b
  have hip : ∀ b, inc b ≫ prj b = 𝟙 _ := fun b => by cases b; exacts [hiq', hiq]
  let F : UnrolledWeightModule r → UnrolledWeightModule r := _root_.id ∘ σ
  let Fb : Bool → UnrolledWeightModule r → UnrolledWeightModule r := fun b => _root_.id ∘ τ b
  have hY : ∀ c, c = δ → F c = Y := fun c h => h ▸ hσ
  have hAB : ∀ b c, c = δ → Fb b c = bif b then A else B := fun b c h => h ▸ hτ b
  have haway : ∀ b c, c ≠ δ → Fb b c = F c := fun b c h => (hτ' b c h).trans (hσ' c h).symm
  let D : ColourSplit δ F Fb :=
    { incl := fun b c => if h : c = δ then eqToHom (hAB b c h) ≫ inc b ≫ eqToHom (hY c h).symm
        else eqToHom (haway b c h)
      proj := fun b c => if h : c = δ then eqToHom (hY c h) ≫ prj b ≫ eqToHom (hAB b c h).symm
        else eqToHom (haway b c h).symm
      incl_proj := fun b c => by
        split_ifs with h
        · simp [reassoc_of% hip b]
        · simp
      incl_proj_ne := by
        have e₁ : inc true ≫ prj false = 0 := h₁
        have e₂ : inc false ≫ prj true = 0 := h₂
        simp [reassoc_of% e₁, reassoc_of% e₂]
      total := by
        have e : prj true ≫ inc true + prj false ≫ inc false = 𝟙 Y := htot
        simp only [↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        rw [← Preadditive.comp_add, ← Category.assoc, ← Category.assoc (prj false),
          ← Preadditive.add_comp, e]
        simp
      proj_incl_away := fun b c h => by simp [dif_neg h] }
  have hfix : ∀ (ρ : UnrolledWeightModule r → UnrolledWeightModule r) (Z : UnrolledWeightModule r),
      ρ δ = Z → δ ≠ Z → (∀ c, c ≠ δ → ρ c = c) →
      ∀ s : List (TangleEnd (UnrolledWeightModule r)),
        (s.map (Prod.map ρ _root_.id) = s ↔ ∀ e ∈ s, e.1 ≠ δ) := by
    refine fun ρ Z hZ hne hρ s => ⟨fun h e he eq => ?_, fun h => map_ends_eq_self fun e he =>
      hρ _ (h e he)⟩
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
    have := congrArg (fun l => (l[n]?).map Prod.fst) h
    simp [List.getElem?_eq_getElem hn, eq, hZ] at this
    exact hne this.symm
  have hne : ∀ b : Bool, δ ≠ bif b then A else B := fun b => by cases b; exacts [hδT.2.2, hδT.2.1]
  have hcoupon : ∀ b ⦃l m : List (TangleEnd (UnrolledWeightModule r))⦄
      (box : CouponColour (UnrolledWeightModule r) l m),
      D.lineIncl b l ≫
        pullCoupon (_root_.id : _ → UnrolledWeightModule r) σ couponColour (substituteBox σ) box ≫
          D.lineProj b m =
        pullCoupon (_root_.id : _ → UnrolledWeightModule r) (τ b) couponColour
          (substituteBox (τ b)) box := by
    intro b l m box
    by_cases h : (∀ e ∈ l, e.1 ≠ δ) ∧ ∀ e ∈ m, e.1 ≠ δ
    · obtain ⟨p₁, e₁⟩ := endsHom_eq_eqToHom (D.incl b) (D.proj b) (s := l) fun e he =>
        ⟨haway b _ (h.1 e he), dif_neg (h.1 e he), dif_neg (h.1 e he)⟩
      obtain ⟨p₂, e₂⟩ := endsHom_eq_eqToHom (D.proj b) (D.incl b) (s := m) fun e he =>
        ⟨(haway b _ (h.2 e he)).symm, dif_neg (h.2 e he), dif_neg (h.2 e he)⟩
      rw [show D.lineIncl b l = eqToHom p₁ from e₁, show D.lineProj b m = eqToHom p₂ from e₂]
      simp only [pullCoupon, couponColour, substituteBox, castBox,
        dif_pos (And.intro ((hfix σ Y hσ hδT.1 hσ' l).2 h.1) ((hfix σ Y hσ hδT.1 hσ' m).2 h.2)),
        dif_pos (And.intro ((hfix _ _ (hτ b) (hne b) (hτ' b) l).2 h.1)
          ((hfix _ _ (hτ b) (hne b) (hτ' b) m).2 h.2))]
      simp
    · simp only [pullCoupon, couponColour, substituteBox, castBox,
        dif_neg fun (h' : _ ∧ _) => h ⟨(hfix σ Y hσ hδT.1 hσ' l).1 h'.1,
          (hfix σ Y hσ hδT.1 hσ' m).1 h'.2⟩,
        dif_neg fun (h' : _ ∧ _) => h ⟨(hfix _ _ (hτ b) (hne b) (hτ' b) l).1 h'.1,
          (hfix _ _ (hτ b) (hne b) (hτ' b) m).1 h'.2⟩]
      simp
  have key := D.trace_evalPath_add
    (pullCoupon (_root_.id : _ → UnrolledWeightModule r) σ couponColour (substituteBox σ))
    hcoupon isModifiedTrace_typicalTrace hp hw hS hSb (epw ▸ hδ) fun Us hUs Vs hVs hch => by
      rw [← epw] at hch ⊢
      exact hconst _ (epw.symm ▸ ColourSplit.append_mem_chains hUs hVs) hch
  rw [value_eq_trace hisoY hdY hp hw epw hs₀ hS,
    show G.withLoops U (fun _ => A) hd = G.withLoops U (fun _ =>
      bif true then A else B) hd from rfl,
    show G.withLoops U (fun _ => B) hd = G.withLoops U (fun _ =>
      bif false then A else B) hd from rfl,
    value_eq_trace (hisob true) (hdb true) hp hw epw (hs true) (hSb true),
    value_eq_trace (hisob false) (hdb false) hp hw epw (hs false) (hSb false)]
  exact key

end SpaceRibbonGraph

end Canon

end
