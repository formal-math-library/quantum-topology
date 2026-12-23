/-
A coupon on the loop and a parallel strand as a combination of loops with simple colours.
-/
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.LoopFamilies

/-!
# The loop as a combination of simple loops

An endomorphism of a colour of a semisimple category is a sum through simple objects, so a
coupon on the loop and a parallel strand of the unit colour has the map of a combination of
loops with simple colours; such a loop is one with an isomorphism and its inverse on it.

## Main results

* `BordismPresentation.ModularFunctor.exists_sum_through_simples`.
* `BordismPresentation.ModularFunctor.IsHandleMap.map_loop_eq_map_pair_iso`.
* `BordismPresentation.ModularFunctor.IsHandleMap.map_pairCoupon_eq_sum`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold TensorCat

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- **An endomorphism of `x ⊗ 𝟙` is a sum through simple objects.** -/
theorem exists_sum_through_simples [MonoidalPreadditive C] [IsFusion ℂ C] {x : C}
    (f : x ⊗ 𝟙_ C ⟶ x ⊗ 𝟙_ C) :
    ∃ (n : ℕ) (p : Fin n → TensorCat.SimpleClass C) (π : ∀ j, x ⟶ (p j).out)
      (ι : ∀ j, (p j).out ⟶ x)
      (s : Fin n → ℂ), f = ∑ j, (π j ≫ ι j) ⊗ₘ 𝟙 (𝟙_ C) ∧
        ∀ j, ι j ≫ π j = s j • 𝟙 (p j).out := by
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ x
  set g := (ρ_ x).inv ≫ f ≫ (ρ_ x).hom with hg
  choose s hs using fun j => IsLocallyFinite.exists_eq_smul_id_of_simple (k := ℂ) _
    (TensorCat.SimpleClass.simple_out (D.idx j)) (D.ι j ≫ g ≫ D.π j)
  refine ⟨D.n, D.idx, fun j => g ≫ D.π j, D.ι, s, ?_, hs⟩
  have e : ∑ j, (g ≫ D.π j) ≫ D.ι j = g := D.comp_total g
  rw [← sum_tensor, e, tensorHom_id, hg]
  have := rightUnitor_naturality ((ρ_ x).inv ≫ f ≫ (ρ_ x).hom)
  rw [← cancel_mono (ρ_ x).hom, this]
  simp

variable [RightRigidCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {Th : GraphTheory C} {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T}
  {X : SmoothModel S} {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier} {l : T.index → C}
  (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))
  (hA : ∀ K : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z,
    (⟨Z, K, 0⟩ : DecoratedCobordism (Y.decorate l) (Y.decorate l)).IsAdmissible)
  (h : RespectsEval θ Th)

include hg hq h

/-- **A loop is the loop with two inverse coupons on it.** -/
theorem IsHandleMap.map_loop_eq_map_pair_iso {p w : C} (φ : p ≅ wᘁ)
    {K₀ K₁ : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z}
    (hK₀ : K₀.figure = keepFigure X G q j₁ j₂ l ⊔ (rod (loopLine X a b q j₁ j₂) (Ico 0 4) p, ∅))
    (hK₁ : K₁.figure = keepFigure X G q j₁ j₂ l ⊔
      (rod (loopLine X a b q j₁ j₂) (outsideHeights 0) p, ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ longPlace)
          (columnFigure ((RibbonDiagramB.coupon (.of (p, true)) (.of (w, false)) φ.hom).comp
            (RibbonDiagramB.coupon (.of (w, false)) (.of (p, true)) φ.inv))))
    (v : Th.functor.obj ⟨Y.decorate l⟩) :
    Th.functor.map (Cob.homMk (S := ⟨Y.decorate l⟩) (T := ⟨Y.decorate l⟩) ⟨Z, K₁, 0⟩ (hA K₁)) v =
      Th.functor.map (Cob.homMk (S := ⟨Y.decorate l⟩) (T := ⟨Y.decorate l⟩) ⟨Z, K₀, 0⟩ (hA K₀))
        v := by
  have hfam := hq.isCubeFamily_loop hg (l := l) (K := fun i => bif i then K₁ else K₀) 0 (x := p)
    (E := fun i => bif i then
      (RibbonDiagramB.coupon (.of (p, true)) (.of (w, false)) φ.hom).comp
        (RibbonDiagramB.coupon (.of (w, false)) (.of (p, true)) φ.inv)
      else RibbonDiagramB.id (.of (p, true))) fun i => by
    cases i
    · simp only [cond_false]
      rw [hK₀, sup_assoc, hq.rod_outside_sup_id hg]
    · rw [shiftedPlace_zero]
      exact hK₁
  refine (h.map_eq_smul_of_eval (c := 1) (by simp [RibbonDiagramB.ends]) ?_ hfam (fun _ => hA _)
    v).trans (one_smul _ _)
  rw [one_smul]
  exact φ.hom_inv_id

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The traded coupon is a combination of simple loops.** -/
theorem IsHandleMap.map_pairCoupon_eq_sum {x : C} {n : ℕ} {p : Fin n → C} {π : ∀ j, x ⟶ p j}
    {ι : ∀ j, p j ⟶ x} {s : Fin n → ℂ} (hs : ∀ j, ι j ≫ π j = s j • 𝟙 (p j))
    {f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true))) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true)))}
    (hf : f = ∑ j, (π j ≫ ι j) ⊗ₘ 𝟙 (𝟙_ C))
    {K K₀ Kx : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z}
    {L : Fin n → CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z}
    (hK : K.figure = pairRest X G q j₁ j₂ l x (𝟙_ C) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) ⊔
      Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ pairPlace)
        (columnFigure (RibbonDiagramB.coupon _ _ f)))
    (hK₀ : K₀.figure = keepFigure X G q j₁ j₂ l ⊔ (rod (loopLine X a b q j₁ j₂) (Ico 0 4) x, ∅) ⊔
      Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ sparePlace)
        (columnFigure ((RibbonDiagramB.coupon FreeMonoidalCategory.unit (.of (𝟙_ C, true))
          (𝟙 (𝟙_ C))).comp (RibbonDiagramB.coupon (.of (𝟙_ C, true)) FreeMonoidalCategory.unit
          (𝟙 (𝟙_ C))))))
    (hKx : Kx.figure = keepFigure X G q j₁ j₂ l ⊔ (rod (loopLine X a b q j₁ j₂) (Ico 0 4) x, ∅))
    (hL : ∀ j, (L j).figure =
      keepFigure X G q j₁ j₂ l ⊔ (rod (loopLine X a b q j₁ j₂) (Ico 0 4) (p j), ∅))
    (v : Th.functor.obj ⟨Y.decorate l⟩) :
    Th.functor.map (Cob.homMk (S := ⟨Y.decorate l⟩) (T := ⟨Y.decorate l⟩) ⟨Z, K, 0⟩ (hA K)) v =
      ∑ j, s j • Th.functor.map
        (Cob.homMk (S := ⟨Y.decorate l⟩) (T := ⟨Y.decorate l⟩) ⟨Z, L j, 0⟩ (hA (L j))) v := by
  let e : ∀ j, RibbonDiagramB C (.of (x, true)) (.of (x, true)) := fun j =>
    (RibbonDiagramB.coupon (.of (x, true)) (.of (p j, true)) (π j)).comp
      (RibbonDiagramB.coupon (.of (p j, true)) (.of (x, true)) (ι j))
  obtain ⟨V, hV⟩ := hq.exists_pairMembers hg hK₀
    fun j => RibbonDiagramB.tensor (e j) (RibbonDiagramB.id (.of (𝟙_ C, true)))
  obtain ⟨M, hM⟩ := hq.exists_loopMembers hg hKx e
  -- the coupon is the sum
  have h1 : Th.functor.map (Cob.homMk (S := ⟨Y.decorate l⟩) (T := ⟨Y.decorate l⟩) ⟨Z, K, 0⟩
      (hA K)) v = ∑ j, Th.functor.map
        (Cob.homMk (S := ⟨Y.decorate l⟩) (T := ⟨Y.decorate l⟩) ⟨Z, V j, 0⟩ (hA (V j))) v := by
    have hfam := hq.isCubeFamily_pair hg (l := l) (K := fun o : Option (Fin n) => o.elim K V)
      (E := fun o => o.elim (RibbonDiagramB.coupon _ _ f) fun j =>
        RibbonDiagramB.tensor (e j) (RibbonDiagramB.id (.of (𝟙_ C, true)))) fun o => by
      cases o
      exacts [hK, hV _]
    have key := h.sum_smul_map_eq_zero (fun o : Option (Fin n) => o.elim (1 : ℂ) fun _ => -1)
      (by simp [RibbonDiagramB.ends]) ?_ hfam (fun o => hA _) v
    · simp [Fintype.sum_option, add_neg_eq_zero] at key
      exact key
    · rw [Fintype.sum_option]
      have : ∀ f' : x ⊗ 𝟙_ C ⟶ x ⊗ 𝟙_ C, f' = ∑ j, (π j ≫ ι j) ⊗ₘ 𝟙 (𝟙_ C) →
          (1 : ℂ) • f' + ∑ j, (-1 : ℂ) • ((π j ≫ ι j) ⊗ₘ 𝟙 (𝟙_ C)) = 0 := fun f' e => by
        rw [one_smul, e, ← Finset.smul_sum, neg_one_smul, add_neg_cancel]
      exact this f hf
  refine h1.trans (Finset.sum_congr rfl fun j _ => ?_)
  -- without the spare column
  have h2 : Th.functor.map (Cob.homMk (S := ⟨Y.decorate l⟩) (T := ⟨Y.decorate l⟩) ⟨Z, V j, 0⟩
      (hA (V j))) v = Th.functor.map
        (Cob.homMk (S := ⟨Y.decorate l⟩) (T := ⟨Y.decorate l⟩) ⟨Z, M j, 0⟩ (hA (M j))) v := by
    have hfam := hq.isCubeFamily_spare hg (K := fun i => bif i then V j else M j)
      ((hV j).trans (hq.pairRest_sup_tensor hg l x (𝟙_ C) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) (e j))) (hM j)
    exact (h.map_eq_smul_of_closed (c := 1)
      (by rw [one_smul]; exact Category.comp_id (𝟙 (𝟙_ C))) hfam (fun _ => hA _) v).trans
      (one_smul _ _)
  -- the two coupons in the other order
  have hfam := hq.isCubeFamily_loop hg (l := l) (K := fun i => bif i then M j else L j) 2
    (E := fun i => bif i then (RibbonDiagramB.coupon (.of (p j, true)) (.of (x, true)) (ι j)).comp
        (RibbonDiagramB.coupon (.of (x, true)) (.of (p j, true)) (π j))
      else RibbonDiagramB.id (.of (p j, true))) fun i => by
    cases i
    · simp only [cond_false]
      rw [hL j, sup_assoc, hq.rod_outside_sup_id hg]
    · simp only [cond_true]
      rw [hM j, sup_assoc, sup_assoc, ← shiftedPlace_zero]
      exact congrArg (keepFigure X G q j₁ j₂ l ⊔ ·)
        (hq.rod_outside_sup_comp_shift hg x (p j) (π j) (ι j))
  refine h2.trans (h.map_eq_smul_of_eval (by simp [RibbonDiagramB.ends]) ?_ hfam (fun _ => hA _) v)
  exact hs j

end BordismPresentation.ModularFunctor

end
