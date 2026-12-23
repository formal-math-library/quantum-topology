/-
Every handle space read backwards carries a reversed handle cobordism.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Turned
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Decorating a reversed handle space

The graph of a handle turned over is the graph of a reversed handle: the verticals are run from
the top down and the coupon on the arc has its bases exchanged, so that it may be coloured by any
morphism the other way.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.exists_cohandleGraph`.
* `BordismPresentation.ModularFunctor.exists_isCohandle`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function
open CGP.UnitBall (flipHeight)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C]
  {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {q : X.surface.carrier × ℝ → B.carrier}

omit [Category.{v} C] in
/-- A point of the axis turned over, with the velocity negated, is a point of the axis. -/
theorem image_turned_axisPoints (x : C × Bool) {I J : Set ℝ} (h : ∀ t, t ∈ I ↔ 1 - t ∈ J) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (flipHeight z.1, -turnVec z.2.1, turnVec z.2.2.1, z.2.2.2)) '' axisPoints x I =
      axisPoints x J := by
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, α, hα, β, hβ, γ, rfl⟩, rfl⟩
    exact ⟨1 - t, (h t).1 ht, α, hα, β, hβ, -γ, by simp [flipHeight, turnVec_apply]⟩
  · rintro ⟨t, ht, α, hα, β, hβ, γ, rfl⟩
    exact ⟨_, ⟨1 - t, (h _).2 (by rwa [sub_sub_cancel]), α, hα, β, hβ, -γ, rfl⟩,
      by simp [flipHeight, turnVec_apply]⟩

/-- The verticals with their velocities negated are those run from the top down. -/
theorem IsHandleMap.image_negTangent_verticalPart (hq : IsHandleMap G X Y B q (1 / 4))
    {M : Set (MarkedPoint C X.surface)} (hM : ∀ p ∈ M, ∃ i V, p = X.mark i V) {I J : Set ℝ}
    (hI : I ⊆ Ioo 0 1) (h : ∀ t, t ∈ I ↔ 1 - t ∈ J) :
    negTangent '' (verticalPart M I (fun t x => q (x, t))).1 =
      (verticalPart M J (fun t x => q (x, 1 - t))).1 := by
  have key : ∀ (i : S.index) (V : C) (t : ℝ), 1 - t ∈ I → ∀ c d e : ℝ,
      negTangent (⟨q (X.disc i 0, 1 - t),
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, s)) (1 - t) 1,
          d • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => q (x, 1 - t)) (X.disc i 0) (X.framing i) +
            e • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, s)) (1 - t) 1, V⟩ :
          Σ x : B.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
        ⟨q (X.disc i 0, 1 - t),
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, 1 - s)) t 1,
          d • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => q (x, 1 - t)) (X.disc i 0) (X.framing i) +
            (-e) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, 1 - s)) t 1,
          V⟩ := by
    intro i V t ht c d e
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, s)) (1 - t) :=
      ((hq.regular_disc i (p := ((0 : ℂ), 1 - t))
        ⟨mem_ball_self hq.radius_pos, hI ht⟩).mdifferentiableAt (n := ∞) (by simp)).comp (1 - t)
          ((differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id).mdifferentiableAt
    have hs : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
    set v : EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, s)) (1 - t) 1
    have hvel : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, 1 - s)) t 1 :
        EuclideanSpace ℝ (Fin (2 + 1))) = -v := by
      show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        ((fun s => q (X.disc i 0, s)) ∘ fun s : ℝ => 1 - s) t 1 = _
      rw [mfderiv_comp t hd hs.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hs.hasFDerivAt.fderiv]
      show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, s)) (1 - t)
        (ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ) 1) = _
      rw [ContinuousLinearMap.toSpanSingleton_apply_one]
      exact map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => q (X.disc i 0, s)) (1 - t)) (1 : ℝ)
    refine figurePoint_ext rfl ?_ ?_ V
    · exact ((congrArg (c • ·) hvel).trans (smul_neg c v)).symm
    · refine congrArg₂ HAdd.hAdd rfl ?_
      exact ((congrArg ((-e) • ·) hvel).trans (neg_smul_neg e v)).symm
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, t, ht, c, hc, d, hd, e, rfl⟩, rfl⟩
    obtain ⟨i, V, rfl⟩ := hM p hp
    obtain ⟨u, rfl⟩ : ∃ u, t = 1 - u := ⟨1 - t, (sub_sub_cancel 1 t).symm⟩
    exact ⟨_, hp, u, by simpa using (h _).1 ht, c, hc, d, hd, -e, key i V u ht _ d e⟩
  · rintro ⟨p, hp, t, ht, c, hc, d, hd, e, rfl⟩
    obtain ⟨i, V, rfl⟩ := hM p hp
    have ht' : 1 - t ∈ I := (h _).2 (by rwa [sub_sub_cancel])
    exact ⟨_, ⟨_, hp, 1 - t, ht', c, hc, d, hd, -e, rfl⟩,
      (key i V t ht' _ d (-e)).trans (by rw [neg_neg]; rfl)⟩

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **The graph of a reversed handle**: in the reversed space of a handle the verticals and the arc
with a coupon coloured by `f` form a graph whose figure is that of a reversed handle. -/
theorem IsHandleMap.exists_cohandleGraph [Limits.HasZeroMorphisms C]
    (hq : IsHandleMap G X Y B q (1 / 4)) (lS : S.index → C) (l : T.index → C)
    (hl : ∀ j, lS (G.keep j) = l j) (f : (lS b)ᘁ ⟶ lS a) :
    ∃ K : CobordismGraph (S := Y.decorate l) (S' := X.decorate lS) (BordismB.reverse B),
      K.figure = cohandleFigure X a b q (range G.keep) lS (1 / 4)
        (RibbonDiagramB.coupon (.of (lS b, false)) (.of (lS a, true)) f) := by
  obtain ⟨K, hK⟩ := hq.exists_handleGraph lS l hl (0 : lS a ⟶ (lS b)ᘁ)
  set A' : Arrow C := Arrow.mk ((RibbonDiagramB.rowIso (.of (lS b, false))).hom ≫ f ≫
    (RibbonDiagramB.rowIso (.of (lS a, true))).inv)
  have hcol₀ := columnFigure_coupon_arc (lS a, true) (lS b, false) (0 : lS a ⟶ (lS b)ᘁ)
  have hcol₁ := columnFigure_coupon_arc (lS b, false) (lS a, true) f
  obtain ⟨K', hK'⟩ := exists_turnedGraph K A' (by
    intro w hw
    rw [hK, handleFigure, hcol₀] at hw
    rcases hw with (hw | hw) | ⟨w₀, rfl, h₁, -⟩
    · exact absurd hw (notMem_empty w)
    · exact absurd hw (notMem_empty w)
    · rw [h₁]
      exact ⟨rfl, rfl⟩)
  refine ⟨K', hK'.trans (Prod.ext ?_ ?_)⟩
  · rw [hK]
    show negTangent '' ((_ ∪ _) ∪ _) = (_ ∪ _) ∪ _
    have hrev : ∀ {x y t : ℝ}, t ∈ Ioc x y ↔ 1 - t ∈ Ico (1 - y) (1 - x) := fun {x y t} =>
      ⟨fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    rw [image_union, image_union,
      hq.image_negTangent_verticalPart (M := (fun i => X.mark i (lS i)) '' range G.keep)
        (fun p hp => by obtain ⟨i, -, rfl⟩ := hp; exact ⟨i, _, rfl⟩) (I := Ioo 0 1) subset_rfl
        (J := Ioo 0 1) (fun t => ⟨fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
          fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩),
      hq.image_negTangent_verticalPart (M := {X.mark a (lS a), X.mark b (lS b)})
        (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨_, _, rfl⟩) (I := Ioc 0 (1 / 4))
        (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) (J := Ico (3 / 4) 1)
        (fun t => (hrev (t := t)).trans (by norm_num))]
    refine congrArg₂ Union.union rfl ?_
    show negTangent '' (pushPoint _ '' _) = pushPoint _ '' _
    rw [hcol₀, hcol₁]
    show negTangent '' (pushPoint _ '' (_ ∪ _)) = pushPoint _ '' (_ ∪ _)
    have e₀ : ∀ t, t ∈ Ioc (-1 : ℝ) (1 / 3) ↔ 1 - t ∈ Ico (2 / 3 : ℝ) 2 :=
      fun t => (hrev (t := t)).trans (by norm_num)
    have e₁ : ∀ t, t ∈ Ico (2 / 3 : ℝ) 2 ↔ 1 - t ∈ Ioc (-1 : ℝ) (1 / 3) := fun t =>
      ⟨fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
    rw [union_comm (axisPoints (lS b, false) _), ← image_turned_axisPoints (lS a, true) e₀,
      ← image_turned_axisPoints (lS b, false) e₁, ← image_union, image_image, image_image]
    refine image_congr fun z hz => ?_
    have hz' : z.1 ∈ columnSlab := by
      rcases hz with ⟨t, ht, _, -, _, -, _, rfl⟩ | ⟨t, ht, _, -, _, -, _, rfl⟩ <;>
        exact axis_mem_columnSlab ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (pushPoint_comp_flipHeight ((hq.regular_arc _ (arcPlace_mem hq.radius_pos
      (columnSlab_subset_column hz'))).mdifferentiableAt (n := ∞) (by simp) |>.comp z.1
        ((contDiff_arcPlace _).differentiable (by simp) _).mdifferentiableAt)).symm
  · rw [hK]
    show _ '' ((∅ ∪ ∅) ∪ _) = (∅ ∪ ∅) ∪ _
    rw [empty_union, empty_union, empty_union, hcol₀, hcol₁]
    have hsq : ∀ s : unitSquare,
        flipHeight (RibbonDiagramB.square s.1) = RibbonDiagramB.square (turnSquare s).1 := fun s =>
      Prod.ext rfl (Prod.ext rfl (by
        show 1 - (1 / 3 + (s : ℝ × ℝ).2 / 3) = 1 / 3 + (1 - (s : ℝ × ℝ).2) / 3
        ring))
    have e : (arcChart X a b q (1 / 4) ∘ flipHeight) ∘
        unitSquare.domRestrict RibbonDiagramB.square =
          (arcChart X a b q (1 / 4) ∘ unitSquare.domRestrict RibbonDiagramB.square) ∘ turnSquare :=
      funext fun s => congrArg (arcChart X a b q (1 / 4)) (hsq s)
    ext z
    constructor
    · rintro ⟨w, ⟨_, rfl, -, h₂⟩, rfl⟩
      exact ⟨_, rfl, rfl, e.symm ▸ isSameCoupon_comp_turnSquare h₂⟩
    · rintro ⟨_, rfl, h₁, h₂⟩
      refine ⟨(z.1 ∘ turnSquare, _), ⟨_, rfl, rfl, ?_⟩,
        Prod.ext (funext fun s => congrArg z.1 (turnSquare_turnSquare s)) h₁.symm⟩
      have h₃ := isSameCoupon_comp_turnSquare (e ▸ h₂)
      refine (congrArg (IsSameCoupon · (z.1 ∘ turnSquare)) ?_).mp h₃
      exact funext fun s => congrArg _ (turnSquare_turnSquare s)

/-- **Every handle space read backwards carries a reversed handle cobordism**, for every morphism
of the colours at the feet. -/
theorem exists_isCohandle [Limits.HasZeroMorphisms C] (hq : IsHandleMap G X Y B q (1 / 4))
    {lS : S.index → C} {l : T.index → C} {V V' : C} (hV : lS a = V) (hV' : lS b = V')
    (hl : ∀ j, lS (G.keep j) = l j) (f : V'ᘁ ⟶ V) :
    ∃ W : DecoratedCobordism (Y.decorate l) (X.decorate lS),
      W.toBordismB = BordismB.reverse B ∧
        IsCohandle G X Y (RibbonDiagramB.coupon (.of (V', false)) (.of (V, true)) f) W := by
  subst hV hV'
  obtain ⟨K, hK⟩ := hq.exists_cohandleGraph lS l hl f
  exact ⟨⟨BordismB.reverse B, K, 0⟩, rfl, rfl, rfl, hl, rfl, q,
    ⟨hq.radius_pos, hq.radius_le, hq.continuousOn, hq.surjOn, hq.eq_iff, hq.bottom, hq.top_body,
      hq.top_disc, hq.eq_inCollar, hq.eq_outCollar, hq.regular_keep, hq.regular_arc⟩, hK⟩

end BordismPresentation.ModularFunctor

end
