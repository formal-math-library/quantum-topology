/-
The picture of the S-move in five slabs.
-/
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.MovingIso
import Canon.DGGPR.Proofs.Spanning.Neck.CouponBall
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Legs

/-!
# Five slabs

The picture is cut at the heights `1/8`, `1/4`, `1/2`, `3/4`.  Five diagrams between the cuts
stack to one diagram whose value is the composite of their values, and a curve figure is that of
any curve it runs along forwards.

## Main definitions and results

* `BordismPresentation.ModularFunctor.cutHeight`: the affine maps onto the five intervals.
* `BordismPresentation.ModularFunctor.exists_stack_five`: the stack.
* `BordismPresentation.ModularFunctor.exists_movingPoints_between`: the slab of ribbons running
  up between two cuts, as moving points.
* `BordismPresentation.ModularFunctor.curveFigureOn_eq_of_forwards`: forward reparametrisation.
* `BordismPresentation.ModularFunctor.chart_comp_shear`: a sheared chart of the slab.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open DGGPR.Spanning (coneSlab isOpen_coneSlab)
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The affine maps of `[0, 1]` onto the intervals between `0`, `1/8`, `1/4`, `1/2`, `3/4`, `1`. -/
def cutHeight (i : Fin 5) (t : ℝ) : ℝ :=
  (![0, 1 / 8, 1 / 4, 1 / 2, 3 / 4] : Fin 5 → ℝ) i +
    (![1 / 8, 1 / 8, 1 / 4, 1 / 4, 1 / 4] : Fin 5 → ℝ) i * t

/-- **A chart of the slab sheared inside the slab** is again one. -/
theorem chart_comp_shear {χ : ℝ × ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ coneSlab) (hinj : InjOn χ coneSlab)
    (hpos : ∀ p ∈ coneSlab, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt (Manifold.sphereOrientation 3) χ p)
    (Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞)
    (hT : ∀ p, (Φ p).2.2 = p.2.2)
    (hdet : ∀ p, 0 < det3 (fderiv ℝ Φ p (1, 0, 0)) (fderiv ℝ Φ p (0, 1, 0))
      (fderiv ℝ Φ p (0, 0, 1))) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (χ ∘ Φ.symm) coneSlab ∧
      InjOn (χ ∘ Φ.symm) coneSlab ∧ ∀ p ∈ coneSlab, (Manifold.Orientation.ofModel
        𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt (Manifold.sphereOrientation 3)
          (χ ∘ Φ.symm) p := by
  have hmaps : MapsTo Φ.symm coneSlab coneSlab := fun p hp => by
    have h : (Φ.symm p).2.2 = p.2.2 := by rw [← hT (Φ.symm p), Φ.apply_symm_apply]
    exact show (Φ.symm p).2.2 ∈ Ioo (0 : ℝ) 1 by rw [h]; exact hp
  refine ⟨hχ.comp Φ.symm.contMDiff.contMDiffOn hmaps,
    hinj.comp Φ.symm.injective.injOn hmaps, fun p hp => ?_⟩
  have hd := ((hχ.contMDiffAt (isOpen_coneSlab.mem_nhds (hmaps hp))).mdifferentiableAt (by simp))
  refine (hpos _ (hmaps hp)).comp ?_ hd (Φ.symm.contMDiff.mdifferentiableAt (by simp))
  exact (preservesAt_space_of_det3_pos (hdet (Φ.symm p))).of_comp_left
    (((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).preservesAt_id p
      ).congr_of_eventuallyEq (Eventually.of_forall fun x => (Φ.apply_symm_apply x).symm))
    (Φ.contMDiff.mdifferentiableAt (by simp)) (Φ.symm.contMDiff.mdifferentiableAt (by simp))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
theorem figure_of_isStack {A B D : Boundary C} {F : Diagram A B} {G : Diagram B D}
    {H : Diagram A D} (h : F.IsStack G H) :
    H.figure = F.figure.map (squeeze false) ⊔ G.figure.map (squeeze true) :=
  Prod.ext h.1 h.2

/-- **Five slabs stack to one diagram.** -/
theorem exists_stack_five (hθ : TensorCat.IsRibbon θ) {A B₁ B₂ B₃ B₄ E : Boundary C}
    (S₀ : Diagram A B₁) (S₁ : Diagram B₁ B₂) (S₂ : Diagram B₂ B₃) (S₃ : Diagram B₃ B₄)
    (S₄ : Diagram B₄ E) (hA : A.IsCentred) (h₁ : B₁.IsCentred) (h₂ : B₂.IsCentred)
    (h₃ : B₃.IsCentred) (h₄ : B₄.IsCentred) (hE : E.IsCentred) :
    ∃ G : Diagram A E, G.figure = S₀.figure.map (heightMap (cutHeight 0)) ⊔
        S₁.figure.map (heightMap (cutHeight 1)) ⊔ S₂.figure.map (heightMap (cutHeight 2)) ⊔
        S₃.figure.map (heightMap (cutHeight 3)) ⊔ S₄.figure.map (heightMap (cutHeight 4)) ∧
      G.presentedVal hθ hA hE = S₀.presentedVal hθ hA h₁ ≫ S₁.presentedVal hθ h₁ h₂ ≫
        S₂.presentedVal hθ h₂ h₃ ≫ S₃.presentedVal hθ h₃ h₄ ≫ S₄.presentedVal hθ h₄ hE := by
  obtain ⟨P, hP⟩ := S₀.exists_isStack S₁
  obtain ⟨Q, hQ⟩ := P.exists_isStack S₂
  obtain ⟨R, hR⟩ := S₃.exists_isStack S₄
  obtain ⟨G, hG⟩ := Q.exists_isStack R
  refine ⟨G, ?_, ?_⟩
  · have hd : ∀ top, Differentiable ℝ (squeeze top) := fun top =>
      (contDiff_squeeze top).differentiable (by simp)
    have hsup : ∀ (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S T : Figure C),
        (S ⊔ T).map g = S.map g ⊔ T.map g := fun g S T =>
      Prod.ext (image_union _ _ _) (image_union _ _ _)
    have e0 : squeeze false ∘ squeeze false ∘ squeeze false = heightMap (cutHeight 0) := by
      funext p; simp [squeeze, heightMap, cutHeight, level]; ring
    have e1 : squeeze false ∘ squeeze false ∘ squeeze true = heightMap (cutHeight 1) := by
      funext p; simp [squeeze, heightMap, cutHeight, level]; ring
    have e2 : squeeze false ∘ squeeze true = heightMap (cutHeight 2) := by
      funext p; simp [squeeze, heightMap, cutHeight, level]; ring
    have e3 : squeeze true ∘ squeeze false = heightMap (cutHeight 3) := by
      funext p; simp [squeeze, heightMap, cutHeight, level]; ring
    have e4 : squeeze true ∘ squeeze true = heightMap (cutHeight 4) := by
      funext p; simp [squeeze, heightMap, cutHeight, level]; ring
    simp only [figure_of_isStack hG, figure_of_isStack hQ, figure_of_isStack hR,
      figure_of_isStack hP, hsup, Figure.map_map (hd _) (hd _),
      Figure.map_map ((hd _).comp (hd _)) (hd _), e0, e1, sup_assoc]
    rw [e2, e3, e4]
  · rw [hG.presentedVal_eq hθ hA h₃ hE, hQ.presentedVal_eq hθ hA h₂ h₃,
      hP.presentedVal_eq hθ hA h₁ h₂, hR.presentedVal_eq hθ h₃ h₄ hE, Category.assoc,
      Category.assoc]

omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- **A ribbon along a curve run forwards.** Near each of its parameters the curve `γ` is `g`
after the increasing `φ`, and the framing is a positive multiple of that of `g` up to multiples
of the velocity. -/
theorem curveFigureOn_eq_of_forwards {a b : ℝ} (hab : a ≤ b) {γ g ν ν' : ℝ → ℝ × ℝ × ℝ}
    {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Icc a b))
    (hg : ∀ s ∈ Icc (φ a) (φ b), DifferentiableAt ℝ g s)
    (hφ : ∀ s ∈ Icc a b, DifferentiableAt ℝ φ s ∧ 0 < deriv φ s)
    (h : ∀ s ∈ Icc a b, γ =ᶠ[𝓝 s] g ∘ φ)
    (hν : ∀ s ∈ Icc a b, ∃ k > (0 : ℝ), ∃ m : ℝ, ν s = k • ν' (φ s) + m • deriv g (φ s))
    (σ : ℝ) (X : C) :
    curveFigureOn (Icc a b) γ ν σ X = curveFigureOn (Icc (φ a) (φ b)) g ν' σ X := by
  have hmono : MonotoneOn φ (Icc a b) :=
    (strictMonoOn_of_deriv_pos (convex_Icc a b) hφc fun s hs =>
      (hφ s (interior_subset hs)).2).monotoneOn
  have himg : φ '' Icc a b = Icc (φ a) (φ b) := (hmono.image_Icc_subset).antisymm
    (intermediate_value_Icc hab hφc)
  have hder : ∀ s ∈ Icc a b, deriv γ s = deriv φ s • deriv g (φ s) := fun s hs => by
    rw [(h s hs).deriv_eq, deriv.scomp s (hg _ (himg ▸ mem_image_of_mem φ hs)) (hφ s hs).1]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨s, hs, c, hc, d, hd, e, rfl⟩
    obtain ⟨k, hk, m, hm⟩ := hν s hs
    refine ⟨φ s, himg ▸ mem_image_of_mem φ hs, c * deriv φ s, mul_pos hc (hφ s hs).2, d * k,
      mul_pos hd hk, d * m + e * deriv φ s, ?_⟩
    rw [(h s hs).eq_of_nhds, hder s hs, hm]
    simp only [Function.comp_apply, Prod.mk.injEq]
    refine ⟨trivial, ?_, ?_, trivial⟩ <;> module
  · rintro ⟨u, hu, c, hc, d, hd, e, rfl⟩
    rw [← himg] at hu
    obtain ⟨s, hs, rfl⟩ := hu
    obtain ⟨k, hk, m, hm⟩ := hν s hs
    have hp := (hφ s hs).2
    refine ⟨s, hs, c / deriv φ s, div_pos hc hp, d / k, div_pos hd hk,
      (e - d / k * m) / deriv φ s, ?_⟩
    rw [(h s hs).eq_of_nhds, hder s hs, hm]
    simp only [Function.comp_apply, Prod.mk.injEq]
    refine ⟨trivial, ?_, ?_, trivial⟩ <;> match_scalars <;> field_simp <;> ring

omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- A map differentiable along a ribbon moves its figure to that of the moved curve. -/
theorem curveFigureOn_map_of_differentiableAt {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hΦ : ∀ s ∈ I, DifferentiableAt ℝ Φ (γ s))
    (hγ : ∀ s ∈ I, DifferentiableAt ℝ γ s) (ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C) :
    (curveFigureOn I γ ν σ X).map Φ =
      curveFigureOn I (Φ ∘ γ) (fun s => fderiv ℝ Φ (γ s) (ν s)) σ X := by
  have hd : ∀ s ∈ I, deriv (Φ ∘ γ) s = fderiv ℝ Φ (γ s) (deriv γ s) := fun s hs =>
    fderiv_comp_deriv s (hΦ s hs) (hγ s hs)
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _)
  · rintro ⟨_, ⟨s, hs, x, hx, y, hy, e, rfl⟩, rfl⟩
    exact ⟨s, hs, x, hx, y, hy, e, by simp [hd s hs]⟩
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨_, ⟨s, hs, x, hx, y, hy, e, rfl⟩, by simp [hd s hs]⟩

omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- **Ribbons running up between two cuts.** Positions and framings given over the heights near
`[a, b]`, at rest near both ends, are those of moving points, whose figure moved to these heights
consists of the ribbons over `[a, b]`. -/
theorem exists_movingPoints_between {ι : Type} {a b η : ℝ} (hab : a < b) (hη : 0 < η)
    (hη' : 2 * η < b - a) (p ν : ι → ℝ → ℝ × ℝ) (col : ι → C) (dir : ι → Bool)
    (hp : ∀ i, ContDiffOn ℝ ∞ (p i) (Ioo (a - η) (b + η)))
    (hν : ∀ i, ContDiffOn ℝ ∞ (ν i) (Ioo (a - η) (b + η)))
    (hmem : ∀ i, ∀ t ∈ Icc a b, p i t ∈ openSquare)
    (hne : ∀ i, ∀ t ∈ Icc a b, ν i t ≠ 0)
    (hinj : ∀ i j, ∀ t ∈ Icc a b, p i t = p j t → i = j)
    (hlow : ∀ i, ∀ t ∈ Ioo (a - η) (a + η), p i t = p i a ∧ ν i t = ν i a)
    (hhigh : ∀ i, ∀ t ∈ Ioo (b - η) (b + η), p i t = p i b ∧ ν i t = ν i b) :
    ∃ W : MovingPoints ι C, W.colour = col ∧ W.dir = dir ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        W.pos i t = p i (a + (b - a) * t) ∧ W.frame i t = ν i (a + (b - a) * t)) ∧
      (∀ i t, ∃ t' ∈ Icc (0 : ℝ) 1, W.pos i t = W.pos i t' ∧ W.frame i t = W.frame i t') ∧
      W.figure.map (heightMap fun t => a + (b - a) * t) =
        ⨆ i, curveFigureOn (Icc a b) (fun t => ((p i t).1, (p i t).2, t))
          (fun t => ((ν i t).1, (ν i t).2, 0)) (outward (dir i)) (col i) := by
  have hw : 0 < b - a := by linarith
  set d := η / (b - a) with hd
  have hd0 : 0 < d := div_pos hη hw
  have hdw : (b - a) * d = η := mul_div_cancel₀ η hw.ne'
  -- a function at rest near both ends continues by constants
  let ext : (ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ := fun f t =>
    if t ≤ 0 then f a else if 1 ≤ t then f b else f (a + (b - a) * t)
  have key : ∀ f : ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ f (Ioo (a - η) (b + η)) →
      (∀ t ∈ Ioo (a - η) (a + η), f t = f a) → (∀ t ∈ Ioo (b - η) (b + η), f t = f b) →
      ContDiff ℝ ∞ (ext f) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ext f t = f (a + (b - a) * t)) ∧
        ∀ t, (t < d → ext f t = f a) ∧ (1 - d < t → ext f t = f b) := by
    intro f hf hl hh
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, ext f t = f (a + (b - a) * t) := fun t ht => by
      simp only [ext]
      split_ifs with h0 h1
      · rw [show t = 0 by linarith [ht.1]]; simp
      · rw [show t = 1 by linarith [ht.2]]; simp
      · rfl
    have hlo : ∀ t, t < d → ext f t = f a := fun t ht => by
      simp only [ext]
      split_ifs with h0 h1
      · rfl
      · exfalso; nlinarith
      · exact hl _ ⟨by nlinarith, by nlinarith⟩
    have hhi : ∀ t, 1 - d < t → ext f t = f b := fun t ht => by
      simp only [ext]
      split_ifs with h0 h1
      · exfalso; nlinarith
      · rfl
      · exact hh _ ⟨by nlinarith, by nlinarith⟩
    refine ⟨contDiff_iff_contDiffAt.2 fun t => ?_, hin, fun t => ⟨hlo t, hhi t⟩⟩
    rcases lt_or_ge t d with ht | ht
    · exact (contDiffAt_const (c := f a)).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds ht) fun s hs => hlo s hs)
    rcases lt_or_ge (1 - d) t with ht' | ht'
    · exact (contDiffAt_const (c := f b)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds ht') fun s hs => hhi s hs)
    have h1 : ContDiffAt ℝ ∞ (fun s => f (a + (b - a) * s)) t :=
      (hf.contDiffAt (Ioo_mem_nhds (by nlinarith) (by nlinarith))).comp t (by fun_prop)
    exact h1.congr_of_eventuallyEq (eventually_of_mem
      (Ioo_mem_nhds (show 0 < t by linarith) (show t < 1 by linarith)) fun s hs =>
        hin s (Ioo_subset_Icc_self hs))
  have hrange : ∀ t, ∃ t' ∈ Icc (0 : ℝ) 1, ∀ f, ext f t = ext f t' := fun t => by
    rcases le_total t 0 with h | h
    · refine ⟨0, by norm_num, fun f => ?_⟩
      simp [ext, h]
    rcases le_total 1 t with h' | h'
    · refine ⟨1, by norm_num, fun f => ?_⟩
      simp [ext, h', show ¬t ≤ 0 by linarith]
    · exact ⟨t, ⟨h, h'⟩, fun f => rfl⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + (b - a) * t ∈ Icc a b := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hP := fun i => key (p i) (hp i) (fun t ht => (hlow i t ht).1) fun t ht => (hhigh i t ht).1
  have hN := fun i => key (ν i) (hν i) (fun t ht => (hlow i t ht).2) fun t ht => (hhigh i t ht).2
  let W : MovingPoints ι C :=
    { pos := fun i => ext (p i)
      frame := fun i => ext (ν i)
      colour := col
      dir := dir
      pos_contDiff := fun i => (hP i).1
      frame_contDiff := fun i => (hN i).1
      pos_mem := fun i t => by
        obtain ⟨t', ht', he⟩ := hrange t
        rw [he, (hP i).2.1 t' ht']
        exact hmem i _ (hseg t' ht')
      frame_ne_zero := fun i t => by
        obtain ⟨t', ht', he⟩ := hrange t
        rw [he, (hN i).2.1 t' ht']
        exact hne i _ (hseg t' ht')
      pos_injective := fun i j t h => by
        obtain ⟨t', ht', he⟩ := hrange t
        rw [he, he, (hP i).2.1 t' ht', (hP j).2.1 t' ht'] at h
        exact hinj i j _ (hseg t' ht') h
      const_near := ⟨d / 2, half_pos hd0, fun i t =>
        ⟨fun h => ⟨by rw [((hP i).2.2 t).1 (by linarith), ((hP i).2.2 0).1 hd0],
            by rw [((hN i).2.2 t).1 (by linarith), ((hN i).2.2 0).1 hd0]⟩,
          fun h => ⟨by rw [((hP i).2.2 t).2 (by linarith), ((hP i).2.2 1).2 (by linarith)],
            by rw [((hN i).2.2 t).2 (by linarith), ((hN i).2.2 1).2 (by linarith)]⟩⟩⟩ }
  refine ⟨W, rfl, rfl, fun i t ht => ⟨(hP i).2.1 t ht, (hN i).2.1 t ht⟩,
    fun i t => (hrange t).imp fun t' ht' => ⟨ht'.1, ht'.2 _, ht'.2 _⟩, ?_⟩
  have hsm : Differentiable ℝ (heightMap fun t => a + (b - a) * t) :=
    (contDiff_heightMap (by fun_prop)).differentiable (by simp)
  have hderiv : ∀ t, deriv (fun t => a + (b - a) * t) t = b - a := fun t => by simp
  have hmap : ∀ F : ι → Figure C, (⨆ i, F i).map (heightMap fun t => a + (b - a) * t) =
      ⨆ i, (F i).map (heightMap fun t => a + (b - a) * t) := fun F => by
    refine Prod.ext ?_ ?_
    · simp only [Figure.map, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
    · simp only [Figure.map, Prod.snd_iSup, iSup_eq_iUnion, image_iUnion]
  rw [MovingPoints.figure_eq_iSup_curveFigure, hmap]
  refine iSup_congr fun i => ?_
  have hγ : Differentiable ℝ (W.curve i) :=
    (((hP i).1.fst).prodMk (((hP i).1.snd).prodMk contDiff_id)).differentiable (by simp)
  rw [curveFigure, curveFigureOn_map hsm hγ]
  -- read the moved world line as the graph over `[a, b]`
  have hlin : ∀ s, HasDerivAt (fun t => a + (b - a) * t) (b - a) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul (b - a)).const_add a
  have hnear : ∀ (f : ℝ → ℝ × ℝ), (∀ t ∈ Ioo (a - η) (a + η), f t = f a) →
      (∀ t ∈ Ioo (b - η) (b + η), f t = f b) → ∀ s ∈ Icc (0 : ℝ) 1,
      ext f =ᶠ[𝓝 s] fun t => f (a + (b - a) * t) := fun f hl hh s hs => by
    filter_upwards [Ioo_mem_nhds (show -d < s by linarith [hs.1])
      (show s < 1 + d by linarith [hs.2])]
      with t ht
    simp only [ext]
    split_ifs with h0 h1
    · exact (hl _ ⟨by nlinarith [ht.1], by nlinarith [ht.1]⟩).symm
    · exact (hh _ ⟨by nlinarith [ht.2], by nlinarith [ht.2]⟩).symm
    · rfl
  refine (curveFigureOn_eq_of_forwards (g := fun t => ((p i t).1, (p i t).2, t))
    (ν' := fun t => ((ν i t).1, (ν i t).2, 0)) (φ := fun t => a + (b - a) * t) zero_le_one
    (by fun_prop) (fun s hs => ?_)
    (fun s _ => ⟨(hlin s).differentiableAt, by rw [(hlin s).deriv]; exact hw⟩)
    (fun s hs => ?_) (fun s hs => ⟨1, one_pos, 0, ?_⟩) _ _).trans (by simp [W])
  · simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at hs
    have := ((hp i).contDiffAt (Ioo_mem_nhds (show a - η < s by linarith [hs.1])
      (show s < b + η by linarith [hs.2]))).differentiableAt (by simp)
    exact this.fst.prodMk (this.snd.prodMk differentiableAt_id)
  · filter_upwards [hnear (p i) (fun t ht => (hlow i t ht).1) (fun t ht => (hhigh i t ht).1) s hs]
      with t ht
    simp only [Function.comp_apply, MovingPoints.curve, heightMap, W, ht]
  · rw [fderiv_heightMap (by fun_prop), hderiv]
    simp [MovingPoints.normal, heightLin_apply, W, (hN i).2.1 s hs]

end BordismPresentation.ModularFunctor

end
