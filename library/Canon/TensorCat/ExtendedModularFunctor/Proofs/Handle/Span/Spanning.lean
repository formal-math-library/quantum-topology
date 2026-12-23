/-
The sum over simple colours of a cohandle followed by a handle is bijective.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.LoopGraphs
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.LoopScalars
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Trade
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.RespectsEval

/-!
# The handles of all simple colours span the glued surface

Surgery along the loop of a handle space read backwards and followed by the handle space makes
every filling of the glued surface a multiple of its composite with a fixed combination of
cohandles followed by handles with simple colours.  So this combination is bijective.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.exists_bijective_sum_of_members`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold TensorCat

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]
  {S T' : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T'}
  {X : SmoothModel S} {Y : SmoothModel T'} {B : BordismB X.surface Y.surface}
  {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}

/-- **Cohandles followed by handles span.** Let a cobordism `W' p` followed by a cobordism `W p`
show, for every simple colour `p`, the loop with an isomorphism and its inverse on it. Then some
combination of these composites is bijective. -/
theorem HasInvariantValue.exists_bijective_sum_of_members (h : IsModular ℂ θ)
    {I : InvariantData θ} {D : ℂ} (hD : D ^ 2 = premodularDim ℂ θ) {T : GraphTheory C}
    (hT : HasInvariantValue I D T) (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂)
    (hq : IsHandleMap G X Y B q (1 / 4)) {l : T'.index → C}
    {σ' : TensorCat.SimpleClass C → C} (φ : ∀ p : TensorCat.SimpleClass C, p.out ≅ (σ' p)ᘁ)
    {M : TensorCat.SimpleClass C → Cob (cobordismLaws C)}
    (W : ∀ p : TensorCat.SimpleClass C, M p ⟶ ⟨Y.decorate l⟩)
    (W' : ∀ p : TensorCat.SimpleClass C, ⟨Y.decorate l⟩ ⟶ M p)
    (K : TensorCat.SimpleClass C → CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z)
    (hK : ∀ p : TensorCat.SimpleClass C, (K p).figure = keepFigure X G q j₁ j₂ l ⊔
      (rod (loopLine X a b q j₁ j₂) (outsideHeights 0) p.out, ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ longPlace)
          (columnFigure
            ((RibbonDiagramB.coupon (.of (p.out, true)) (.of (σ' p, false)) (φ p).hom).comp
              (RibbonDiagramB.coupon (.of (σ' p, false)) (.of (p.out, true)) (φ p).inv))))
    (hKW : ∀ p : TensorCat.SimpleClass C,
      W' p ≫ W p = Cob.homMk (S := (⟨Y.decorate l⟩ : Cob (cobordismLaws C)))
        (T := ⟨Y.decorate l⟩) ⟨Z, K p, 0⟩ (hq.isAdmissible_double hg (K p) 0)) :
    ∃ c : TensorCat.SimpleClass C → ℂ,
      Bijective fun v : T.functor.obj (⟨Y.decorate l⟩ : Cob (cobordismLaws C)) =>
        ∑ p, c p • T.functor.map (W p) (T.functor.map (W' p) v) := by
  classical
  have := h.1.1
  obtain ⟨x, f, hf⟩ := exists_trade h I hD hT
  obtain ⟨n, p, π, ι, s, hfs, hs⟩ := exists_sum_through_simples f
  obtain ⟨K₀, hK₀⟩ := hq.exists_spareGraph hg l x
    ((RibbonDiagramB.coupon FreeMonoidalCategory.unit (.of (𝟙_ C, true)) (𝟙 (𝟙_ C))).comp
      (RibbonDiagramB.coupon (.of (𝟙_ C, true)) FreeMonoidalCategory.unit (𝟙 (𝟙_ C))))
  obtain ⟨Kx, hKx⟩ := hq.exists_keepLoopGraph hg l x
  choose L hL using fun p : TensorCat.SimpleClass C => hq.exists_keepLoopGraph hg l p.out
  obtain ⟨V, hV⟩ := hq.exists_pairMembers hg hK₀ (fun _ : Unit => RibbonDiagramB.coupon
    (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true)))
    (FreeMonoidalCategory.tensor (.of (x, true)) (.of (𝟙_ C, true))) f)
  have hA := fun K : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z =>
    hq.isAdmissible_double hg K 0
  have hev : RespectsEval θ T := hT.respectsEval (θ := θ) h
  set c : TensorCat.SimpleClass C → ℂ := fun m => ∑ j : Fin n, if p j = m then s j else 0 with hc
  refine ⟨c, ?_⟩
  let F : T.functor.obj (⟨Y.decorate l⟩ : Cob (cobordismLaws C)) →ₗ[ℂ]
      T.functor.obj (⟨Y.decorate l⟩ : Cob (cobordismLaws C)) :=
    { toFun := fun v => ∑ m, c m • T.functor.map (W m) (T.functor.map (W' m) v)
      map_add' := fun v w => by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum, smul_comm r] }
  -- the trade is this sum
  have key : ∀ v, T.functor.map (Cob.homMk (S := (⟨Y.decorate l⟩ : Cob (cobordismLaws C)))
      (T := (⟨Y.decorate l⟩ : Cob (cobordismLaws C))) ⟨Z, V (), 0⟩ (hA _)) v = F v := fun v => by
    rw [hq.map_pairCoupon_eq_sum hg hA hev hs hfs (hV ()) hK₀ hKx (fun j => hL (p j)) v]
    show _ = ∑ m, c m • _
    simp only [hc, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    refine congrArg (s j • ·) ?_
    rw [← hq.map_loop_eq_map_pair_iso hg hA hev (φ (p j)) (hL (p j)) (hK (p j)) v,
      ← hKW (p j)]
    exact ConcreteCategory.congr_hom (T.functor.map_comp _ _) v
  show Bijective F
  suffices hsur : Surjective F from ⟨LinearMap.injective_iff_surjective.2 hsur, hsur⟩
  refine fun y => (?_ : y ∈ LinearMap.range F)
  have hy := (T.span ⟨Y.decorate l⟩).ge (Submodule.mem_top (x := y))
  refine Submodule.span_le.2 ?_ hy
  rintro _ ⟨v, rfl⟩
  obtain ⟨r, hr⟩ := hf hg hq l (V ()) (hV ()) (hA _) v
  refine ⟨r • T.vector v, ?_⟩
  rw [map_smul, ← key, GraphTheory.map_vector]
  show r • T.vector _ = T.vector v
  rw [GraphTheory.vector, GraphTheory.vector, hr, Linear.comp_smul]
  rfl

end BordismPresentation.ModularFunctor

end
