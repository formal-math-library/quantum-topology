import Canon.Lemmas.Links2.SkeinCategory.FramePath
import Canon.Lemmas.Links2.SkeinCategory.MotionHomotopy
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FrameIso
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.TimedTracks
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.TurnLaws
import Canon.Published2.SkeinCategory.IsotopyFunctor
import Canon.Published2.SkeinCategory.PointsFunctor.Sanity

/-!
# Tests of the functors of points and isotopies

* For one plane that is shifted, such a functor exists, and it depends on the place of the plane.
* For one plane that makes a full turn, such a functor gives the twist of the ribbon category.
-/

namespace Published2.SkeinCategory.IsotopyFunctorSanity

open Bundle CategoryTheory MonoidalCategory Set TopologicalSpace RibbonGraphB
open Published2.Links.SkeinCategory
open scoped ContDiff Manifold

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (r : TensorCat.RibbonStructure C)

/-- The centre of the unit square shifted by `e`, with the first coordinate direction. -/
noncomputable def shifted (e : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (((1 / 2, 1 / 2) : ℝ × ℝ) + e, (1, 0))

/-- The frames with the first coordinate direction. -/
def parallelFrames : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {x | x.2 = (1, 0)}

theorem convex_parallelFrames : Convex ℝ parallelFrames := by
  intro x hx y hy a b _ _ hab
  change a • x.2 + b • y.2 = (1, 0)
  rw [show x.2 = (1, 0) from hx, show y.2 = (1, 0) from hy, ← add_smul, hab, one_smul]

theorem ne_zero_of_mem_parallelFrames : ∀ x ∈ parallelFrames, x.2 ≠ 0 := fun x hx h =>
  one_ne_zero (congrArg Prod.fst ((show x.2 = (1, 0) from hx).symm.trans h))

theorem shifted_mem (e : ℝ × ℝ) : shifted e ∈ parallelFrames :=
  rfl

theorem planeFrame_shifted (e : ℝ × ℝ) : planeFrame (shifted e) = (· + e) := by
  funext p
  refine Prod.ext ?_ ?_ <;> simp [planeFrame, shifted] <;> ring

theorem det_shift (e p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (· + e) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  rw [← planeFrame_shifted]
  exact det_mfderiv_planeFrame_pos (ne_zero_of_mem_parallelFrames _ (shifted_mem e)) p

/-- Points of the plane with vectors that depend smoothly on two parameters are a smooth family of
tangent vectors. -/
theorem contMDiff_frames {x : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : ContDiff ℝ ∞ x) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      fun z => (⟨(x z).1, (x z).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := by
  intro z
  rw [contMDiffAt_totalSpace]
  simp only [trivializationAt_model_space_apply]
  exact ⟨hx.fst.contMDiff z, hx.snd.contMDiff z⟩

/-- The functor of points and coupons of the plane is the one built from chosen drawings. -/
theorem pointCoupon_eq_functor : SkeinCat.pointCoupon k r.twist r.isRibbon =
    SkeinPoint.functor k r (U := ⊤) fun _ _ => trivial :=
  SkeinPointTests.eq_functor k r _
    ⟨fun V => congrArg (SkeinCat.obj k r.twist) (SkeinCat.point_toSurface_inclusion _ _ _ V true),
      fun _ _ f _ hT => (SkeinCat.arrow_mk_homMk_single k r.twist le_top
        (E := SkeinCat.couponDiagram f) (by rw [SkeinCat.couponDiagram_figure]; exact hT)).symm⟩

/-- The path of the shifted frame from `a` to `b`. -/
theorem isFramePath_shifted (a b : ℝ × ℝ) : IsFramePath fun (_ : Fin 1) t =>
    frameSegment (shifted a) (shifted b) (SkeinCat.traced.time t) :=
  isFramePath_comp_time (x := fun _ => frameSegment (shifted a) (shifted b))
    (fun _ => contDiff_frameSegment _ _)
    (fun _ ht _ => ne_zero_of_mem_parallelFrames _
      (frameSegment_mem convex_parallelFrames (shifted_mem a) (shifted_mem b) ht))
    (fun _ _ => Function.injective_of_subsingleton _) isLevelChange_time

/-- The isomorphism that a shift of the plane traces out is given by the tangle of its centre. -/
theorem arrow_mk_frameMotion_app (a b : ℝ × ℝ) (X : Fin 1 → C) :
    Arrow.mk ((SkeinCat.frameMotion k r.twist convex_parallelFrames ne_zero_of_mem_parallelFrames
      (shifted_mem a) (shifted_mem b)).hom.app
        ((SkeinCat.pointCoupon k r.twist r.isRibbon).obj (X 0))) =
      Arrow.mk ((framedMotion (isFramePath_shifted a b)).tangle X (fun _ => true) k r.twist) := by
  set P := SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ)) centreFramed trivial
    (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) (X 0) true
  have e₀ : (SkeinCat.pointCoupon k r.twist r.isRibbon).obj (X 0) = SkeinCat.obj k r.twist P :=
    congrArg (SkeinCat.obj k r.twist)
      (SkeinCat.point_toSurface_inclusion (U := ⊤) _ trivial _ (X 0) true)
  rw [e₀, SkeinCat.arrow_mk_frameMotion_hom_app]
  have hend : ∀ t, SkeinCat.traced.time t = t →
      (fun c : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (planeFrame (frameSegment (shifted a) (shifted b) t)) c.1, c.2)) '' P.pts =
      range fun i => ((framedMotion (isFramePath_shifted a b)).point i t, X i, true) := by
    intro t ht
    rw [show P.pts = {(centreFramed, X 0, true)} from rfl, image_singleton, range_unique]
    exact congrArg singleton (Prod.ext ((tangentMap_planeFrame _).trans (congrArg
      (fun s => (⟨(frameSegment (shifted a) (shifted b) s).1,
        (frameSegment (shifted a) (shifted b) s).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) ht.symm))
          rfl)
  refine SkeinCat.arrow_mk_homMk_eq_of_figure_eq k r.twist
    (SurfaceBoundary.ext_pts (hend 0 SkeinCat.traced.time_zero))
    (SurfaceBoundary.ext_pts (hend 1 SkeinCat.traced.time_one)) ?_
  rw [figure_diagram_framedMotion, iSup_unique, SurfaceDiagram.figure_mapLevel,
    SurfaceDiagram.isVertical_verticals P]
  exact (cylinder_single_across_eq_frameStrand (SkeinCat.isEmbeddingIsotopy_frameSegment
    convex_parallelFrames ne_zero_of_mem_parallelFrames (shifted_mem a) (shifted_mem b)).contMDiff
      SkeinCat.traced.contDiff_time ((contDiff_frameSegment _ _).comp SkeinCat.traced.contDiff_time)
      _ _ _ (fun _ => planeFrame_centre _) fun t =>
        (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0))
          (mfderiv_planeFrame _ (1 / 2, 1 / 2))).trans (by simp)).symm

/-- The functor of points in a shifted plane, on the paths of shifts. -/
noncomputable def shiftFunctor :
    FundamentalGroupoid (ℝ × ℝ) ⥤ (Fin 1 → C) ⥤ SkeinCat k r.twist (⊤ : Opens (ℝ × ℝ)) where
  obj e := Pi.eval (fun _ : Fin 1 => C) 0 ⋙ SkeinCat.pointCoupon k r.twist r.isRibbon ⋙
    SkeinCat.frameInduced k r.twist (ne_zero_of_mem_parallelFrames _ (shifted_mem e.as))
  map {a b} _ := Functor.whiskerLeft _ (Functor.whiskerLeft _
    (SkeinCat.frameMotion k r.twist convex_parallelFrames ne_zero_of_mem_parallelFrames
      (shifted_mem a.as) (shifted_mem b.as)).hom)
  map_id a := by
    have h := congrArg Iso.hom (SkeinCat.frameMotion_trans k r.twist (C := C) convex_parallelFrames
      ne_zero_of_mem_parallelFrames (shifted_mem a.as) (shifted_mem a.as) (shifted_mem a.as))
    rw [Iso.trans_hom] at h
    rw [(cancel_epi (SkeinCat.frameMotion k r.twist (C := C) convex_parallelFrames
      ne_zero_of_mem_parallelFrames (shifted_mem a.as) (shifted_mem a.as)).hom).1
        (h.trans (Category.comp_id _).symm)]
    rfl
  map_comp {a b c} _ _ := by
    rw [← SkeinCat.frameMotion_trans k r.twist convex_parallelFrames ne_zero_of_mem_parallelFrames
      (shifted_mem a.as) (shifted_mem b.as) (shifted_mem c.as)]
    rfl

/-- **Example.** The functor of points and isotopies for the shifts of a plane. -/
theorem exists_isIsotopyFunctor_shift :
    ∃ F : FundamentalGroupoid (ℝ × ℝ) ⥤ (Fin 1 → C) ⥤ SkeinCat k r.twist (⊤ : Opens (ℝ × ℝ)),
      IsIsotopyFunctor k r (fun (e : ℝ × ℝ) (_ : Fin 1) p => p + e) (W := fun _ _ => ⊤)
        (fun _ _ => le_rfl) (fun _ i j h => absurd (Subsingleton.elim i j) h)
        (fun _ _ _ => Opens.mem_top _) (fun e _ => add_left_injective e) (fun e _ => det_shift e)
        F := by
  refine ⟨shiftFunctor k r, fun e => ?_, fun {a b} γ β h X => ?_⟩
  · have key : ∀ (g : ℝ × ℝ → ℝ × ℝ) (hinj : Function.Injective g)
        (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det),
        planeFrame (shifted e) = g → (shiftFunctor k r).obj ⟨e⟩ =
          pointsFunctor k r (fun _ : Fin 1 => g) (V := ⊤) (W := fun _ => ⊤) (fun _ => le_rfl)
            (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ _ => Opens.mem_top _)
            (fun _ => hinj) (fun _ => hdet) := by
      rintro _ hinj hdet rfl
      exact (congrArg (fun G => Pi.eval (fun _ : Fin 1 => C) 0 ⋙ G ⋙ _)
        (pointCoupon_eq_functor k r)).trans (PointsFunctorSanity.pointsFunctor_one k r (V := ⊤)
          (fun _ => trivial) (contMDiff_planeFrame _) hinj hdet).symm
    exact key _ _ _ (planeFrame_shifted e)
  · refine (arrow_mk_frameMotion_app k r a b X).trans ?_
    let s (t : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
      frameSegment (shifted a) (shifted b) (SkeinCat.traced.time t)
    let U (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) := (ξ.proj, ξ.snd)
    let q (i : Fin 1) (t : ℝ) := U (β.point i t)
    have hs : ContDiff ℝ ∞ s := (isFramePath_shifted a b).contDiff 0
    have hq : ∀ i, ContDiff ℝ ∞ (q i) := fun i =>
      have h := contMDiff_tangent_plane_iff.1 (β.contMDiff_point i)
      h.1.prodMk h.2
    have hqs : ∀ i, ∀ t (ht : t ∈ Icc (0 : ℝ) 1), q i t = shifted (γ ⟨t, ht⟩) := fun i t ht => by
      have key := (h i ⟨t, ht⟩).trans ((congrArg (fun g : ℝ × ℝ → ℝ × ℝ =>
        tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g ⟨(1 / 2, 1 / 2), ((1, 0) : ℝ × ℝ)⟩)
          (planeFrame_shifted (γ ⟨t, ht⟩)).symm).trans (tangentMap_planeFrame _))
      exact congrArg U key
    let W (i : Fin 1) (z : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) := (1 - z.1) • s z.2 + z.1 • q i z.2
    have hW : ∀ i, ContDiff ℝ ∞ (W i) := fun i => by
      have := hq i
      fun_prop
    have hmem : ∀ i, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, W i (σ, t) ∈ parallelFrames :=
      fun i σ hσ t ht => convex_parallelFrames (frameSegment_mem convex_parallelFrames
        (shifted_mem a) (shifted_mem b) (SkeinCat.traced.time_mem_Icc t))
          (hqs i t ht ▸ shifted_mem _) (sub_nonneg.2 hσ.2) hσ.1 (sub_add_cancel _ _)
    have hs0 : s 0 = shifted a :=
      (congrArg (frameSegment _ _) SkeinCat.traced.time_zero).trans (frameSegment_zero _ _)
    have hs1 : s 1 = shifted b :=
      (congrArg (frameSegment _ _) SkeinCat.traced.time_one).trans (frameSegment_one _ _)
    have hq0 : ∀ i, q i 0 = shifted a := fun i =>
      (hqs i 0 (left_mem_Icc.2 zero_le_one)).trans (congrArg shifted γ.source)
    have hq1 : ∀ i, q i 1 = shifted b := fun i =>
      (hqs i 1 (right_mem_Icc.2 zero_le_one)).trans (congrArg shifted γ.target)
    have hW0 : ∀ i σ, W i (σ, 0) = shifted a := fun i σ => by
      simp only [W, hs0, hq0, ← add_smul, sub_add_cancel, one_smul]
    have hW1 : ∀ i σ, W i (σ, 1) = shifted b := fun i σ => by
      simp only [W, hs1, hq1, ← add_smul, sub_add_cancel, one_smul]
    let T (x : (ℝ × ℝ) × (ℝ × ℝ)) : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := ⟨x.1, x.2⟩
    have hst : ∀ᶠ t in nhds (0 : ℝ), s t = s 0 := (isFramePath_shifted a b).bottom 0
    have hen : ∀ᶠ t in nhds (1 : ℝ), s t = s 1 := (isFramePath_shifted a b).top 0
    let B (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : FramedMotion (⊤ : Opens (ℝ × ℝ)) 1 :=
      { point i t := T (W i (σ, t))
        contMDiff_point i := contMDiff_tangent_plane_iff.2
          ⟨((hW i).comp (contDiff_const.prodMk contDiff_id)).fst,
            ((hW i).comp (contDiff_const.prodMk contDiff_id)).snd⟩
        proj_mem _ _ _ := Opens.mem_top _
        proj_injective _ _ := Function.injective_of_subsingleton _
        framing_ne_zero i t ht := ne_zero_of_mem_parallelFrames _ (hmem i σ hσ t ht)
        eventually_eq_start i := by
          filter_upwards [nhdsWithin_le_nhds hst, β.eventually_eq_start i] with t h1 h2
          simp only [W, h1, show q i t = q i 0 from congrArg U h2]
        eventually_eq_end i := by
          filter_upwards [nhdsWithin_le_nhds hen, β.eventually_eq_end i] with t h1 h2
          simp only [W, h1, show q i t = q i 1 from congrArg U h2] }
    exact FramedMotion.arrow_mk_tangle_eq_of_homotopy r.isRibbon (fun i z => T (W i z))
      (fun i => (contMDiff_frames (hW i)).contMDiffOn) (fun σ hσ => ⟨B σ hσ, fun _ _ => rfl⟩)
      (fun i t => congrArg T (by simp [W, s])) (fun i t => congrArg T (a₁ := q i t) (by simp [W]))
      (fun σ _ i => congrArg T ((hW0 i σ).trans (hW0 i 0).symm))
      (fun σ _ i => congrArg T ((hW1 i σ).trans (hW1 i 0).symm)) X _

/-- **Non-example.** A functor with the same value at all places of a plane is not the functor of
points and isotopies. -/
theorem not_isIsotopyFunctor_const
    (G : (Fin 1 → C) ⥤ SkeinCat k r.twist (⊤ : Opens (ℝ × ℝ))) :
    ¬ IsIsotopyFunctor k r (fun (e : ℝ × ℝ) (_ : Fin 1) p => p + e) (W := fun _ _ => ⊤)
      (fun _ _ => le_rfl) (fun _ i j h => absurd (Subsingleton.elim i j) h)
      (fun _ _ _ => Opens.mem_top _) (fun e _ => add_left_injective e) (fun e _ => det_shift e)
      ((Functor.const _).obj G) := by
  intro h
  have key (e : ℝ × ℝ) : (SkeinCat.boundary k r.twist (G.obj fun _ => 𝟙_ C)).pts =
      range fun _ : Fin 1 => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (· + e)
        ⟨(1 / 2, 1 / 2), ((1, 0) : ℝ × ℝ)⟩, 𝟙_ C, true) :=
    (congrArg (fun F => (SkeinCat.boundary k r.twist (F.obj fun _ => 𝟙_ C)).pts)
      (h.obj_eq e)).trans (PointsFunctorSanity.pts_obj_pointsFunctor k r
        (fun _ => contMDiff_id.add contMDiff_const) _ _ _)
  obtain ⟨_, hi⟩ := ((key 0).symm.trans (key (1, 0))).le ⟨0, rfl⟩
  have := congrArg (fun c => (c.1.proj : ℝ × ℝ).1) hi
  simp [tangentMap] at this

/-- The centre of the unit square with the first coordinate direction turned by the angle `φ`. -/
noncomputable def turned (φ : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((1 / 2, 1 / 2), (1 * Real.cos φ, 1 * Real.sin φ))

/-- **Value.** When the plane makes a full turn around the centre of the unit square, the point of
colour `X` traces out the twist of `X`. -/
theorem map_turn {E : Type*} [TopologicalSpace E] {f : E → Fin 1 → ℝ × ℝ → ℝ × ℝ}
    {W : E → Fin 1 → Opens (ℝ × ℝ)} {hW : ∀ e i, W e i ≤ ⊤}
    {hdisj : ∀ e, Pairwise fun i j => Disjoint (W e i : Set (ℝ × ℝ)) (W e j)}
    {hf : ∀ e i p, f e i p ∈ W e i} {hinj : ∀ e i, Function.Injective (f e i)}
    {hdet : ∀ e i p,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f e i) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det}
    {F : FundamentalGroupoid E ⥤ (Fin 1 → C) ⥤ SkeinCat k r.twist ⊤}
    (h : IsIsotopyFunctor k r f hW hdisj hf hinj hdet F) {a b : E} (γ : Path a b)
    (hγ : ∀ t i, f (γ t) i = planeFrame (turned (2 * Real.pi * SkeinCat.traced.time t)))
    (X : Fin 1 → C) : Arrow.mk ((F.map (Path.Homotopic.Quotient.mk γ)).app X) =
      Arrow.mk ((SkeinPoint.functor k r (U := ⊤) fun _ _ => trivial).map
        (r.twist.hom.app (X 0))) := by
  let φ (t : ℝ) : ℝ := 2 * Real.pi * SkeinCat.traced.time t
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul SkeinCat.traced.contDiff_time
  have h0 : ∀ᶠ t in nhds (0 : ℝ), φ t = 0 := isLevelChange_time.time_bottom.mono fun t ht => by
    simp [φ, ht]
  have h1 : ∀ᶠ t in nhds (1 : ℝ), φ t = 2 * Real.pi := isLevelChange_time.time_top.mono
    fun t ht => by simp [φ, ht]
  have hx : IsFramePath fun (_ : Fin 1) t => turned (φ t) :=
    { contDiff _ := contDiff_const.prodMk ((contDiff_const.mul hφ.cos).prodMk
        (contDiff_const.mul hφ.sin))
      snd_ne_zero t _ _ h := by
        have := Real.sin_sq_add_cos_sq (φ t)
        have h1 : 1 * Real.cos (φ t) = 0 := congrArg Prod.fst h
        have h2 : 1 * Real.sin (φ t) = 0 := congrArg Prod.snd h
        rw [one_mul] at h1 h2
        rw [h1, h2] at this
        norm_num at this
      injective _ _ := Function.injective_of_subsingleton _
      bottom _ := h0.mono fun t ht => by rw [ht, h0.self_of_nhds]
      top _ := h1.mono fun t ht => by rw [ht, h1.self_of_nhds] }
  have hpts : ∀ t, turned (φ t) = ((1 / 2, 1 / 2), (1, 0)) →
      (SkeinCat.rowBoundary (SkeinCat.pointRow (X 0))).pts =
        framedPoints (fun _ : Fin 1 => turned (φ t)) fun _ => X 0 := fun t ht => by
    rw [SkeinCat.pts_rowBoundary_pointRow, framedPoints, range_unique, ht]
  have hA := hpts 0 (by simp [turned, h0.self_of_nhds])
  have hB := hpts 1 (by simp [turned, h1.self_of_nhds])
  have key := SkeinCat.pointCoupon_map_twist k r.twist r.isRibbon (X 0)
    (p := fun _ => (1 / 2, 1 / 2)) (r := fun _ => 1) contDiff_const contDiff_const hφ
    (fun _ _ => one_pos) (h0.mono fun t ht => ⟨rfl, rfl, ht⟩)
    (h1.mono fun t ht => ⟨rfl, rfl, ht⟩) hx hA hB
  rw [← pointCoupon_eq_functor, key]
  refine (h.map_eq γ (framedMotion hx) (fun i t => ?_) X).trans ?_
  · rw [hγ]
    exact (tangentMap_planeFrame _).symm
  · exact (congrArg (fun X => Arrow.mk ((framedMotion hx).tangle X (fun _ => true) k r.twist))
      (funext fun i => congrArg X (Subsingleton.elim i 0))).trans
        (SkeinCat.arrow_mk_homMk_eq_of_figure_eq k r.twist (SurfaceBoundary.ext_pts hA.symm)
          (SurfaceBoundary.ext_pts hB.symm) ((hx.exists_diagram hA hB).choose_spec.trans
            (figure_diagram_framedMotion (fun _ => X 0) hx).symm))

end Published2.SkeinCategory.IsotopyFunctorSanity
