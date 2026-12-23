/-
The sum over simple colours of a cohandle followed by a handle is bijective.
-/
import Canon.Bordism.Glue
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Decorate
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Member
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Spanning
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Square

/-!
# The handles of all simple colours span the glued surface

Surgery along the loop of a handle space read backwards and followed by the handle space makes
every filling of the glued surface a multiple of its composite with a fixed combination of
cohandles followed by handles with simple colours.  So this combination is bijective.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.exists_bijective_handle_sum`.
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
  {q : X.surface.carrier × ℝ → B.carrier}

omit [Linear ℂ C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- A member for given colours at the feet. -/
theorem IsHandleMap.exists_member {Z : BordismB Y.surface Y.surface}
    {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
    (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))
    {lS : S.index → C} {l : T'.index → C} {V V' : C} (hV : lS a = V) (hV' : lS b = V')
    (hl : ∀ j, lS (G.keep j) = l j) (f : V ⟶ V'ᘁ) (g : V'ᘁ ⟶ V) :
    ∃ (W : DecoratedCobordism (X.decorate lS) (Y.decorate l))
      (W' : DecoratedCobordism (Y.decorate l) (X.decorate lS))
      (K : CobordismGraph (S := Y.decorate l) (S' := Y.decorate l) Z)
      (hW : IsHandle G X Y (RibbonDiagramB.coupon (.of (V, true)) (.of (V', false)) f) W)
      (hW' : IsCohandle G X Y (RibbonDiagramB.coupon (.of (V', false)) (.of (V, true)) g) W'),
      K.figure = keepFigure X G q j₁ j₂ l ⊔
        (rod (loopLine X a b q j₁ j₂) (outsideHeights 0) V, ∅) ⊔
        Figure.image (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂ ∘ longPlace)
          (columnFigure ((RibbonDiagramB.coupon (.of (V, true)) (.of (V', false)) f).comp
            (RibbonDiagramB.coupon (.of (V', false)) (.of (V, true)) g))) ∧
      Cob.homMk (S := (⟨Y.decorate l⟩ : Cob (cobordismLaws C))) (T := ⟨X.decorate lS⟩) W'
          hW'.isAdmissible ≫ Cob.homMk W hW.isAdmissible =
        Cob.homMk (S := ⟨Y.decorate l⟩) (T := ⟨Y.decorate l⟩) ⟨Z, K, 0⟩
          (hq.isAdmissible_double hg K 0) := by
  subst hV hV'
  obtain ⟨W, W', _, _, K, _, hW, hW', hc, hK⟩ := hq.exists_loopMember hg lS l hl f g
  exact ⟨W, W', K, hW, hW', hK, hc⟩

/-- **Cohandles followed by handles span.** -/
theorem HasInvariantValue.exists_bijective_handle_sum (h : IsModular ℂ θ) {I : InvariantData θ}
    {D : ℂ} (hD : D ^ 2 = premodularDim ℂ θ) {T : GraphTheory C} (hT : HasInvariantValue I D T)
    (hq : IsHandleMap G X Y B q (1 / 4)) {l : T'.index → C} {σ' : TensorCat.SimpleClass C → C}
    (φ : ∀ p : TensorCat.SimpleClass C, p.out ≅ (σ' p)ᘁ)
    {lS : TensorCat.SimpleClass C → S.index → C}
    (ha : ∀ p : TensorCat.SimpleClass C, lS p a = p.out)
    (hb : ∀ p : TensorCat.SimpleClass C, lS p b = σ' p)
    (hl : ∀ p j, lS p (G.keep j) = l j) :
    ∃ (c : TensorCat.SimpleClass C → ℂ)
      (W : ∀ p : TensorCat.SimpleClass C, DecoratedCobordism (X.decorate (lS p)) (Y.decorate l))
      (W' : ∀ p : TensorCat.SimpleClass C, DecoratedCobordism (Y.decorate l) (X.decorate (lS p)))
      (hW : ∀ p : TensorCat.SimpleClass C, IsHandle G X Y
        (RibbonDiagramB.coupon (.of (p.out, true)) (.of (σ' p, false)) (φ p).hom) (W p))
      (hW' : ∀ p : TensorCat.SimpleClass C, IsCohandle G X Y
        (RibbonDiagramB.coupon (.of (σ' p, false)) (.of (p.out, true)) (φ p).inv) (W' p)),
      Bijective fun v : T.functor.obj (⟨Y.decorate l⟩ : Cob (cobordismLaws C)) =>
        ∑ p, c p • T.functor.map
          (Cob.homMk (S := (⟨X.decorate (lS p)⟩ : Cob (cobordismLaws C)))
            (T := (⟨Y.decorate l⟩ : Cob (cobordismLaws C))) (W p) (hW p).isAdmissible)
          (T.functor.map (Cob.homMk (S := (⟨Y.decorate l⟩ : Cob (cobordismLaws C)))
            (T := (⟨X.decorate (lS p)⟩ : Cob (cobordismLaws C))) (W' p) (hW' p).isAdmissible)
            v) := by
  classical
  obtain ⟨Z, j₁, j₂, hg⟩ := exists_isGluing (BordismB.reverse B) B
  choose W W' K hW hW' hK hKW using fun p => hq.exists_member hg (ha p) (hb p) (hl p) (φ p).hom
    (φ p).inv
  obtain ⟨c, hc⟩ := HasInvariantValue.exists_bijective_sum_of_members h hD hT hg hq φ
    (fun p => Cob.homMk (S := (⟨X.decorate (lS p)⟩ : Cob (cobordismLaws C)))
      (T := (⟨Y.decorate l⟩ : Cob (cobordismLaws C))) (W p) (hW p).isAdmissible)
    (fun p => Cob.homMk (S := (⟨Y.decorate l⟩ : Cob (cobordismLaws C)))
      (T := (⟨X.decorate (lS p)⟩ : Cob (cobordismLaws C))) (W' p) (hW' p).isAdmissible)
    K hK hKW
  exact ⟨c, W, W', hW, hW', hc⟩

end BordismPresentation.ModularFunctor

end
