/-
Tests for the value of skein categories on families of discs.
-/
import Canon.Lemmas.FurtherNotions.PlaneDiscs
import Canon.Lemmas.FurtherNotions.SmoothFamilies
import Canon.Lemmas.RibbonGraph.Surface.Pullback
import Canon.Models.Published5.SkeinDiscs.Paths
import Canon.Models.Published5.SkeinDiscs.Turn
import Canon.Models.Published5.SkeinDiscs.Union
import Canon.Published5.SkeinDiscs
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Tests for skein categories on families of discs

* `exists_strips`, `not_exists_reflection`, `not_exists_exp`, `map_ne_id`: families of discs in the
  plane.
* `continuous_iteratedFDeriv`, `continuous_iff_continuousJets`, `continuous_of_contMDiff`,
  `exists_turn`: the topology is the smooth one, and smooth isotopies are paths.
* `points_shear`, `coupons_plane`, `strand_shift`, `framing_shear`, `strands_const`,
  `strands_comp`, `exists_figure_strands`: points, coupons and strands.
* `exists_functor`, `isDiscValue_zero`, `exists_isDiscValue_of_subsingleton`,
  `not_isDiscValue_const`: the values on objects and coupons are those of a functor, the value for
  no disc and the one over the zero ring, and a functor that is no value.
* `obj_obj_injective`, `obj_eq_obj`, `map_app_heq`, `functor_unique`: uniqueness.
* `map_app_eq_traced`: an isotopy of the surface acts by the tangle that it traces.
* `map_app_eq_twist`: a full turn of a disc acts by the twist of the coefficients.
-/

namespace Published5.SkeinDiscs.Test

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace RibbonGraphB FurtherNotions
open scoped ContDiff Topology Manifold

universe w v u

/-! ### Families of discs -/

/-- Example. The plane holds any number of disjoint discs: the strips between the integers. -/
theorem exists_strips (r : ℕ) : ∃ e : DiscFamily r (⊤ : Opens (ℝ × ℝ)),
    ∀ (i : Fin r) (p : ℝ × ℝ), e.map i p = ((i : ℝ) + Real.sigmoid p.1, p.2) := by
  refine ⟨⟨fun i p => ((i : ℝ) + Real.sigmoid p.1, p.2), fun _ _ => trivial, fun i => ?_,
    fun i p => ?_, fun i j p q h => ?_⟩, fun _ _ => rfl⟩
  · exact ((contDiff_const.add ((contDiff_sigmoid.of_le le_top).comp contDiff_fst)).prodMk
      contDiff_snd).contMDiff
  · exact (mul_pos (Real.sigmoid_pos p.1) (sub_pos.2 (Real.sigmoid_lt_one p.1))).trans_eq
      (PlaneDiscs.det_mfderiv_fst ((Real.hasDerivAt_sigmoid p.1).const_add (i : ℝ))).symm
  · obtain ⟨h, h'⟩ := Prod.mk.injEq _ _ _ _ ▸ h
    have h1 : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by
      linarith [Real.sigmoid_pos p.1, Real.sigmoid_lt_one q.1]
    have h2 : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := by
      linarith [Real.sigmoid_pos q.1, Real.sigmoid_lt_one p.1]
    obtain rfl : i = j := Fin.ext (le_antisymm (Nat.lt_succ_iff.1 (by exact_mod_cast h1))
      (Nat.lt_succ_iff.1 (by exact_mod_cast h2)))
    exact ⟨rfl, Prod.ext (Real.sigmoid_injective (by linarith)) h'⟩

/-- Failing example. A reflection of the plane is no disc. -/
theorem not_exists_reflection : ¬ ∃ e : DiscFamily 1 (⊤ : Opens (ℝ × ℝ)),
    ∀ p : ℝ × ℝ, e.map 0 p = (-p.1, p.2) := by
  rintro ⟨e, he⟩
  have h := e.det_pos 0 0
  rw [funext he, PlaneDiscs.det_mfderiv_fst (hasDerivAt_neg _)] at h
  linarith

/-- Failing example. The plane is wound around the origin by the exponential map, which is no
disc. -/
theorem not_exists_exp : ¬ ∃ e : DiscFamily 1 (⊤ : Opens (ℝ × ℝ)),
    ∀ p : ℝ × ℝ, e.map 0 p = (Real.exp p.1 * Real.cos p.2, Real.exp p.1 * Real.sin p.2) := by
  rintro ⟨e, he⟩
  have h := (e.injective 0 0 (0, 0) (0, 2 * Real.pi) (by rw [he, he]; simp)).2
  exact Real.two_pi_pos.ne (congrArg Prod.snd h)

/-- Failing example. Next to a disc that fills the plane there is no room for a second one. -/
theorem map_ne_id (e : DiscFamily 2 (⊤ : Opens (ℝ × ℝ))) : e.map 0 ≠ id := fun h =>
  absurd (e.injective 0 1 (e.map 1 0) 0 (by rw [h]; rfl)).1 zero_ne_one

/-! ### The space of families -/

/-- The derivatives of all orders at a point depend continuously on the family. -/
theorem continuous_iteratedFDeriv {r : ℕ} (i : Fin r) (m : ℕ) (p : ℝ × ℝ) :
    Continuous fun e : DiscFamily r (⊤ : Opens (ℝ × ℝ)) => iteratedFDeriv ℝ m (e.map i) p := by
  refine Metric.continuous_iff'.2 fun e ε hε => ?_
  have h := IsOpen.mem_nhds (x := e) (isOpen_generateFrom_of_mem ⟨e, i,
    OpenPartialHomeomorph.refl (ℝ × ℝ), rfl, {p}, m, ε, isCompact_singleton, mapsTo_univ _ _, hε,
    rfl⟩) ⟨mapsTo_univ _ _, fun _ _ _ _ => by rwa [sub_self, norm_zero]⟩
  exact Filter.mem_of_superset h fun e' he' => (dist_eq_norm _ _).trans_lt (he'.2 p rfl m le_rfl)

section Space

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {r : ℕ} {U : Opens M}

/-- A family of families of discs is continuous exactly when the discs depend continuously on the
parameter, with all their derivatives. -/
theorem continuous_iff_continuousJets {X : Type*} [TopologicalSpace X] {σ : X → DiscFamily r U} :
    Continuous σ ↔ ∀ i, SmoothFamilies.ContinuousJets fun x => (σ x).map i :=
  continuous_iff

/-- A smooth family of families of discs is continuous.  So smooth isotopies are paths. -/
theorem continuous_of_contMDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : E → DiscFamily r U}
    (hσ : ∀ i, ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun z : E × (ℝ × ℝ) => (σ z.1).map i z.2) : Continuous σ :=
  continuous_iff.2 fun i => .of_contMDiff (hσ i)

/-- A disc can make a full turn. -/
theorem exists_turn (e : DiscFamily 1 U) : ∃ γ : Path e e, ∀ (t : unitInterval) (p : ℝ × ℝ),
    (γ t).map 0 p = e.map 0 ((Block.spin 1 (2 * Real.pi * t)).app p) := by
  have he : ∀ t : ℝ, t = 0 ∨ t = 1 → turn e t = e := fun t ht => by
    have h : (turn e t).map = e.map := funext fun i => by
      rw [Subsingleton.elim i 0, map_turn_eq_map e ht]
    cases e
    exact DiscFamily.mk.congr_simp _ _ h _ _ _ _
  exact ⟨⟨⟨fun t => turn e t, (continuous_of_contMDiff (σ := turn e) fun _ =>
    (isEmbeddingIsotopy_turn e).contMDiff).comp continuous_subtype_val⟩, he _ (.inl rfl),
    he _ (.inr rfl)⟩, fun _ _ => rfl⟩

end Space

/-! ### Points, coupons and strands -/

section Figures

/-- The point in the disc `(x, y) ↦ (x e^y, y)` of the plane: the disc moves the centre `(1/2, 1/2)`
of the unit square and the first coordinate direction. -/
theorem points_shear {e : DiscFamily 1 (⊤ : Opens (ℝ × ℝ))}
    (he : ∀ p : ℝ × ℝ, e.map 0 p = (p.1 * Real.exp p.2, p.2)) {C : Type*} (X : Fin 1 → C) :
    (e.points X).pts = {((⟨(1 / 2 * Real.exp (1 / 2), 1 / 2), (Real.exp (1 / 2), 0)⟩ :
      TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X 0, true)} := by
  have h : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (e.map 0) (1 / 2, 1 / 2) : ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0) =
      (Real.exp (1 / 2), 0) := by
    rw [funext he]
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0))
      (mfderiv_eq_fderiv.trans (PlaneDiscs.hasFDerivAt_shear _).fderiv)).trans ?_
    simp
  refine range_unique.trans (congrArg singleton (Prod.ext ?_ rfl))
  show (⟨e.map 0 (1 / 2, 1 / 2), (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (e.map 0) (1 / 2, 1 / 2) :
    ℝ × ℝ →L[ℝ] ℝ × ℝ) (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) = _
  rw [h, he]

/-- The strand traced by the plane when it moves by `1` in the first coordinate direction. -/
theorem strand_shift : strand (fun t (_ : Fin 1) (p : ℝ × ℝ) => (p.1 + t, p.2)) 0 0 =
      ((1 / 2, 1 / 2), 0) ∧
    strand (fun t (_ : Fin 1) (p : ℝ × ℝ) => (p.1 + t, p.2)) 0 1 = ((3 / 2, 1 / 2), 1) := by
  simp only [strand, SkeinCat.traced.time_zero, SkeinCat.traced.time_one]
  norm_num

/-- The framing of the strand of the disc `(x, y) ↦ (x e^y, y)`. -/
theorem framing_shear (s : ℝ) :
    framing (fun _ (_ : Fin 1) (p : ℝ × ℝ) => (p.1 * Real.exp p.2, p.2)) 0 s =
      (Real.exp (1 / 2), 0, 0) := by
  have h := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0))
    (mfderiv_eq_fderiv.trans (PlaneDiscs.hasFDerivAt_shear (1 / 2, 1 / 2)).fderiv)
  exact Prod.ext ((congrArg Prod.fst h).trans (by simp))
    (Prod.ext ((congrArg Prod.snd h).trans (by simp)) rfl)

variable {C : Type u} {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {r : ℕ} {U : Opens M}

/-- The points in the discs that an embedding of the surface has moved. -/
theorem map_points {f : M → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) {e e' : DiscFamily r U}
    (h : ∀ i, e'.map i = f ∘ e.map i) (X : Fin r → C) (h₁ : ∀ p ∈ U, f p ∈ U) (h₂ : InjOn f U)
    (h₃ : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    (e.points X).map f U h₁ h₂ h₃ = e'.points X := by
  refine SurfaceBoundary.ext_pts ((range_comp _ _).symm.trans (congrArg range (funext fun i => ?_)))
  refine Prod.ext ?_ rfl
  show tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (e.map i) _) =
    tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (e'.map i) _
  rw [h, tangentMap_comp_at _ (hf.mdifferentiableAt (by simp))
    ((e.contMDiff i).mdifferentiableAt (by simp))]

variable [Category.{v} C]

/-- When an isotopy of the surface moves the discs, the strands are those that it traces on the
points in the discs. -/
theorem strands_comp {σ : ℝ → M → M} (hσ : ∀ t, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (σ t))
    (e : DiscFamily r U) (X : Fin r → C) :
    strands (fun t i => σ t ∘ e.map i) X = SkeinCat.traced.figure σ (e.points X) := by
  have h : ∀ (i : Fin r) (s : ℝ), framing (fun t i => σ t ∘ e.map i) i s =
      SkeinCat.traced.framing σ (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (e.map i)
        (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) s := fun i s =>
    congrArg (fun w : ℝ × ℝ => (w.1, w.2, (0 : ℝ))) (congrArg (fun L => L ((1 : ℝ), (0 : ℝ)))
      (mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, ℝ × ℝ))
        ((1 : ℝ) / 2, (1 : ℝ) / 2) ((hσ (SkeinCat.traced.time s)).mdifferentiableAt (by simp))
        ((e.contMDiff i).mdifferentiableAt (by simp))))
  have h' : outward true = 1 := rfl
  refine Prod.ext ?_ rfl
  ext z
  constructor
  · rintro ⟨i, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨i, rfl⟩, s, hs, a, ha, b, hb, c, ?_⟩
    simp only [h, h', mul_one]
    rfl
  · rintro ⟨_, ⟨i, rfl⟩, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨i, s, hs, a, ha, b, hb, c, ?_⟩
    simp only [h, h', mul_one]
    rfl

/-- Discs that stand still trace vertical ribbons. -/
theorem strands_const (e : DiscFamily r U) (X : Fin r → C) :
    strands (fun _ => e.map) X = (e.points X).cylinder := by
  refine (strands_comp (fun _ => contMDiff_id) e X).trans ((SkeinCat.traced.figure_const _ id
    (fun _ => id) (injOn_id _) fun p _ => ?_).trans (congrArg SurfaceBoundary.cylinder
      (map_points contMDiff_id (fun _ => rfl) X _ _ _)))
  rw [mfderiv_id]
  exact Function.injective_id

variable [MonoidalCategory C] [RightRigidCategory C]

/-- In the disc that fills the plane, the coupon is the one in the unit square. -/
theorem coupons_plane {e : DiscFamily 1 (⊤ : Opens (ℝ × ℝ))} (he : e.map 0 = id) {X Y : Fin 1 → C}
    (f : X ⟶ Y) : e.coupons f = (RibbonDiagramB.figure (RibbonDiagramB.coupon
      (FreeMonoidalCategory.of (X 0, true)) (FreeMonoidalCategory.of (Y 0, true))
        (f 0))).toSurface :=
  (iSup_unique _).trans ((congrArg (fun g => SurfaceFigure.map g _) he).trans
    (Prod.ext (by simp [SurfaceFigure.map, mapDeriv_id]) (by simp [SurfaceFigure.map])))

end Figures

/-! ### The values -/

section Values

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {r : ℕ} {U : Opens M}

/-- For no disc at all the value is the empty object. -/
theorem isDiscValue_zero : IsDiscValue k θ (r := 0) (U := U)
    ((Functor.const _).obj
      ((Functor.const _).obj (SkeinCat.obj k θ (SurfaceBoundary.empty U C)))) := by
  have points_zero : ∀ (e : DiscFamily 0 U) (X : Fin 0 → C),
      e.points X = SurfaceBoundary.empty U C :=
    fun _ _ => SurfaceBoundary.ext_pts (range_eq_empty _)
  have key : ∀ (e e' : DiscFamily 0 U) (X Y : Fin 0 → C) (T₀ : SurfaceFigure M C), T₀ = ⊥ →
      ∃ T : SurfaceDiagram U (e.points X) (e'.points Y), T.figure = T₀ ∧
        HEq (𝟙 (SkeinCat.obj k θ (SurfaceBoundary.empty U C))) (SkeinCat.homMk k θ T) := by
    rintro e e' X Y _ rfl
    rw [points_zero, points_zero]
    refine ⟨.verticals _, (SurfaceDiagram.isVertical_verticals _).trans ?_,
      heq_of_eq (SkeinCat.homMk_eq_id k θ (SurfaceDiagram.isVertical_verticals _)).symm⟩
    refine Prod.ext ?_ rfl
    refine eq_empty_of_forall_notMem ?_
    rintro z ⟨a, ha, -⟩
    exact ha
  refine ⟨fun e X => congrArg (SkeinCat.obj k θ) (points_zero e X).symm,
    fun e X Y f => key e e X Y _ (iSup_of_empty _), fun γ σ _ _ X => key _ _ X X _ ?_⟩
  refine Prod.ext ?_ rfl
  refine eq_empty_of_forall_notMem ?_
  rintro z ⟨i, -⟩
  exact i.elim0

omit [BraidedCategory C] [Preadditive C] in
/-- A smooth isotopy of families traces a ribbon diagram between the points in the discs. -/
theorem exists_figure_strands {e e' : DiscFamily r U} (γ : Path e e') {σ : ℝ → Fin r → ℝ × ℝ → M}
    (hσ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun z : ℝ × (ℝ × ℝ) => σ z.1 i z.2) (hγ : ∀ t : unitInterval, (γ t).map = σ t)
    (X : Fin r → C) :
    ∃ T : SurfaceDiagram U (e.points X) (e'.points X), T.figure = strands σ X := by
  have hf : ∀ i, IsEmbeddingIsotopy (fun t => σ t i) ⊤ U := fun i => by
    refine ⟨hσ i, fun t ht p _ => ?_, fun t ht p _ q _ h => ?_, fun t ht p _ => ?_⟩
    · exact congrFun (congrFun (hγ ⟨t, ht⟩) i) p ▸ (γ ⟨t, ht⟩).mem i p
    · exact ((γ ⟨t, ht⟩).injective i i p q (by rw [hγ]; exact h)).2
    · exact congrFun (hγ ⟨t, ht⟩) i ▸ (γ ⟨t, ht⟩).det_pos i p
  have hp : ∀ (t : unitInterval) (e : DiscFamily r U), γ t = e → (e.points X).pts =
      ⋃ i, ((hf i).image t.2 (centre (X i))).pts := fun t e he => by
    refine (iUnion_singleton_eq_range _).symm.trans (iUnion_congr fun i => ?_)
    show _ = _ '' (centre (X i)).pts
    rw [centre_pts, image_singleton, ← he, hγ]
  have hs : ∀ i, ((SurfaceDiagram.verticals (centre (X i))).mapLevel (hf i)
      isLevelChange_time).support ⊆ strand σ i '' Icc 0 1 := fun i => by
    rw [SurfaceDiagram.support_eq_figure, figure_mapLevel_verticals]
    refine union_subset ?_ (iUnion₂_subset fun w hw => absurd hw (notMem_empty w))
    rintro _ ⟨_, ⟨_, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨s, hs, rfl⟩
  have hd : Pairwise fun i j => Disjoint ((SurfaceDiagram.verticals (centre (X i))).mapLevel (hf i)
      isLevelChange_time).support ((SurfaceDiagram.verticals (centre (X j))).mapLevel (hf j)
        isLevelChange_time).support := fun i j hij => by
    refine disjoint_left.2 fun x hi hj => ?_
    obtain ⟨s, _, rfl⟩ := hs i hi
    obtain ⟨s', _, h⟩ := hs j hj
    obtain rfl : s' = s := congrArg Prod.snd h
    have h' := congrArg Prod.fst h
    let t : unitInterval := ⟨_, SkeinCat.traced.time_mem_Icc s'⟩
    exact hij ((γ t).injective j i (1 / 2, 1 / 2) (1 / 2, 1 / 2) (by rw [hγ]; exact h')).1.symm
  obtain ⟨D, hD⟩ := exists_figure_iSup _ hd (hp 0 e γ.source) (hp 1 e' γ.target)
  refine ⟨D, hD.trans ?_⟩
  simp only [figure_mapLevel_verticals]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_iSup, iSup_eq_iUnion]
    ext z
    rw [mem_iUnion]
    exact exists_congr fun i => ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
  · rw [Prod.snd_iSup]
    exact iSup_eq_bot.2 fun i => rfl

/-- Failing example. A constant functor is not the value on one disc. -/
theorem not_isDiscValue_const (e : DiscFamily 1 U) : ¬ IsDiscValue k θ (r := 1) (U := U)
    ((Functor.const _).obj
      ((Functor.const _).obj (SkeinCat.obj k θ (SurfaceBoundary.empty U C)))) := fun h =>
  (range_nonempty _).ne_empty (congrArg SurfaceBoundary.pts ((SkeinCat.obj_bijective k θ).1
    (h.obj_obj e fun _ => 𝟙_ C)).symm)

variable {θ}

/-- For every family of discs there is a functor with the values on objects and coupons. -/
theorem exists_functor [T2Space M] (hθ : TensorCat.IsRibbon θ) (e : DiscFamily r U) :
    ∃ F : (Fin r → C) ⥤ SkeinCat k θ U, (∀ X, F.obj X = SkeinCat.obj k θ (e.points X)) ∧
      ∀ (X Y : Fin r → C) (f : X ⟶ Y), ∃ T : SurfaceDiagram U (e.points X) (e.points Y),
        T.figure = e.coupons f ∧ HEq (F.map f) (SkeinCat.homMk k θ T) := by
  let V : Fin r → Opens M := fun i =>
    ⟨range (e.map i), isOpen_range_embedding (e.contMDiff i) (e.det_pos i)⟩
  have hV : ∀ i, ∀ p ∈ (⊤ : Opens (ℝ × ℝ)), e.map i p ∈ V i := fun i p _ => mem_range_self p
  have hi : ∀ i, Function.Injective (e.map i) := fun i p q h => (e.injective i i p q h).2
  have hle : ∀ i, V i ≤ U := fun i => by
    rintro _ ⟨p, rfl⟩
    exact e.mem i p
  have hdisj : Pairwise fun i j => Disjoint (V i : Set M) (V j) := fun i j hij =>
    disjoint_left.2 (by
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact hij (e.injective j i q p hq).1.symm)
  have hp : ∀ X : Fin r → C, SurfaceBoundary.juxtaposeFamily hle hdisj (fun i => (centre (X i)).map
      (e.map i) (V i) (hV i) (hi i).injOn fun p _ => injective_of_det_pos (e.det_pos i p)) =
        e.points X := fun X => by
    refine SurfaceBoundary.ext_pts ((iUnion_congr fun i => ?_).trans (iUnion_singleton_eq_range _))
    show _ '' (centre (X i)).pts = _
    rw [centre_pts, image_singleton]
  have ho := fun (X : Fin r → C) i => SkeinCat.induced_obj k θ (e.map i) (e.contMDiff i) (hi i)
    (e.det_pos i) (hV i) (centre (X i))
  refine ⟨Functor.pi (fun i => SkeinCat.couponFunctorAux k θ hθ (subset_univ _) le_top ⋙
    SkeinCat.induced k θ (e.map i) (hV i) (hi i).injOn fun p _ => e.det_pos i p) ⋙
      SkeinCat.juxtaposeFamily k θ hle hdisj, fun X => ?_, fun X Y f => ?_⟩
  · exact (congrArg (SkeinCat.juxtaposeFamily k θ hle hdisj).obj (funext (ho X))).trans
      (congrArg (SkeinCat.obj k θ) (hp X))
  · let T := fun i => ((SkeinCat.couponDiagram (f i)).toSurface.inclusion le_top).map (e.map i)
      (V i) (e.contMDiff i) (hV i) (hi i).injOn fun p _ => e.det_pos i p
    obtain ⟨D, hD⟩ := SurfaceDiagram.exists_figure_iSup hle hdisj T
    have hm : HEq ((SkeinCat.juxtaposeFamily k θ hle hdisj).map fun i =>
        (SkeinCat.induced k θ (e.map i) (hV i) (hi i).injOn fun p _ => e.det_pos i p).map
          (SkeinCat.homMk k θ ((SkeinCat.couponDiagram (f i)).toSurface.inclusion le_top)))
        (SkeinCat.homMk k θ D) :=
      (heq_map_pi _ _ (fun i => SkeinCat.homMk k θ (T i)) (ho X) (ho Y) fun i =>
        SkeinCat.induced_map_homMk k θ (e.map i) (e.contMDiff i) (hi i) (e.det_pos i) (hV i)
          _).trans (heq_of_eq (SkeinCat.juxtaposeFamily_map_homMk k θ hle hdisj T hD))
    rw [← hp X, ← hp Y]
    exact ⟨D, hD.trans (iSup_congr fun i => (SurfaceDiagram.figure_map _ _ _ _ _ _ _).trans
      (congrArg (SurfaceFigure.map (e.map i)) ((Diagram.figure_toSurface _).trans
        (congrArg Figure.toSurface (SkeinCat.couponDiagram_figure (f i)))))), hm⟩

/-- Example. Over the zero ring, where all parallel morphisms are equal, there is a value on the
families of `r` discs: the points, coupons and strands fit together.  For all coefficients, see
`Links5.SkeinDiscs.exists_isDiscValue`. -/
theorem exists_isDiscValue_of_subsingleton [T2Space M] [Subsingleton k]
    (hθ : TensorCat.IsRibbon θ) :
    ∃ Φ : FundamentalGroupoid (DiscFamily r U) ⥤ ((Fin r → C) ⥤ SkeinCat k θ U),
      IsDiscValue k θ Φ := by
  have hs : ∀ A B : SkeinCat k θ U, Subsingleton (A ⟶ B) := fun A B => Module.subsingleton k _
  have hh : ∀ {A B A' B' : SkeinCat k θ U} (f : A ⟶ B) (g : A' ⟶ B'), A = A' → B = B' →
      HEq f g := by
    rintro A B _ _ f g rfl rfl
    exact heq_of_eq ((hs A B).elim f g)
  choose F hF hF' using exists_functor (r := r) (U := U) k hθ
  exact ⟨{ obj := fun e => F e.as
           map := fun _ => { app := fun X => 0, naturality := fun _ _ _ => (hs _ _).elim _ _ }
           map_id := fun _ => NatTrans.ext (funext fun _ => (hs _ _).elim _ _)
           map_comp := fun _ _ => NatTrans.ext (funext fun _ => (hs _ _).elim _ _) },
    fun e X => hF e X, fun e X Y f => hF' e X Y f, fun {e e'} γ σ hσ hγ X =>
      let ⟨T, hT⟩ := exists_figure_strands γ hσ hγ X
      ⟨T, hT, hh _ _ (hF e X) (hF e' X)⟩⟩

variable {k} {Φ : FundamentalGroupoid (DiscFamily r U) ⥤ ((Fin r → C) ⥤ SkeinCat k θ U)}
  (h : IsDiscValue k θ Φ)

include h

/-- The colours can be read off from the value. -/
theorem obj_obj_injective (e : DiscFamily r U) : Function.Injective (Φ.obj ⟨e⟩).obj := by
  intro X Y hXY
  have hp : e.points X = e.points Y :=
    (SkeinCat.obj_bijective k θ).1 ((h.obj_obj e X).symm.trans (hXY.trans (h.obj_obj e Y)))
  funext i
  obtain ⟨j, hj⟩ := (congrArg SurfaceBoundary.pts hp).subset ⟨i, rfl⟩
  obtain rfl := (e.injective j i (1 / 2, 1 / 2) (1 / 2, 1 / 2) (congrArg (fun a => a.1.proj) hj)).1
  exact (congrArg (fun a => a.2.1) hj).symm

variable [T2Space M]

/-- Two functors with these values agree on objects and coupons, so on every family of discs. -/
theorem obj_eq_obj {Φ' : FundamentalGroupoid (DiscFamily r U) ⥤ ((Fin r → C) ⥤ SkeinCat k θ U)}
    (h' : IsDiscValue k θ Φ') (e : DiscFamily r U) : Φ.obj ⟨e⟩ = Φ'.obj ⟨e⟩ := by
  refine Functor.hext (fun X => (h.obj_obj e X).trans (h'.obj_obj e X).symm) fun X Y f => ?_
  obtain ⟨T, hT, hf⟩ := h.obj_map e f
  obtain ⟨T', hT', hf'⟩ := h'.obj_map e f
  rw [SkeinCat.homMk_eq_of_figure_eq k θ (hT'.trans hT.symm)] at hf
  exact hf.trans hf'.symm

/-- They agree on smooth isotopies. -/
theorem map_app_heq {Φ' : FundamentalGroupoid (DiscFamily r U) ⥤ ((Fin r → C) ⥤ SkeinCat k θ U)}
    (h' : IsDiscValue k θ Φ') {e e' : DiscFamily r U} (γ : Path e e')
    {σ : ℝ → Fin r → ℝ × ℝ → M} (hσ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun z : ℝ × (ℝ × ℝ) => σ z.1 i z.2) (hγ : ∀ t : unitInterval, (γ t).map = σ t)
    (X : Fin r → C) : HEq ((Φ.map (FundamentalGroupoid.fromPath (.mk γ))).app X)
      ((Φ'.map (FundamentalGroupoid.fromPath (.mk γ))).app X) := by
  obtain ⟨T, hT, hf⟩ := h.map_app γ σ hσ hγ X
  obtain ⟨T', hT', hf'⟩ := h'.map_app γ σ hσ hγ X
  rw [SkeinCat.homMk_eq_of_figure_eq k θ (hT'.trans hT.symm)] at hf
  exact hf.trans hf'.symm

/-- There is at most one value: every path of families is made of smooth isotopies and their
inverses, up to homotopy. -/
theorem functor_unique
    {Φ' : FundamentalGroupoid (DiscFamily r U) ⥤ ((Fin r → C) ⥤ SkeinCat k θ U)}
    (h' : IsDiscValue k θ Φ') : Φ = Φ' := by
  refine functor_ext (fun e => obj_eq_obj h h' e.as) fun {e e'} γ ⟨σ, hσ, hγ⟩ => ?_
  have key : ∀ {F G F' G' : (Fin r → C) ⥤ SkeinCat k θ U} (a : F ⟶ G) (b : F' ⟶ G'), F = F' →
      G = G' → (∀ X, HEq (a.app X) (b.app X)) → HEq a b := by
    rintro F G _ _ a b rfl rfl hab
    exact heq_of_eq (NatTrans.ext (funext fun X => eq_of_heq (hab X)))
  exact key _ _ (obj_eq_obj h h' e) (obj_eq_obj h h' e') (map_app_heq h h' γ hσ hγ)

/-- An isotopy of the surface acts on the families by the tangle that it traces on the points. -/
theorem map_app_eq_traced {σ : ℝ → M → M}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => σ z.1 z.2))
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, σ t p ∈ U) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) U)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t) p))
    {e e' : DiscFamily r U} (γ : Path e e')
    (hγ : ∀ (t : unitInterval) i, (γ t).map i = σ t ∘ e.map i) (X : Fin r → C) :
    Arrow.mk ((Φ.map (FundamentalGroupoid.fromPath (.mk γ))).app X) =
      Arrow.mk (SkeinCat.traced k θ σ hσ hU hinj hd (e.points X)) := by
  have hs : ∀ t, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (σ t) := fun t =>
    hσ.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨T, hT, hm⟩ := h.map_app γ (fun t i => σ t ∘ e.map i)
    (fun i => hσ.comp (contMDiff_fst.prodMk ((e.contMDiff i).comp contMDiff_snd)))
    (fun t => funext (hγ t)) X
  refine (SkeinCat.arrow_mk_eq_of_heq (h.obj_obj e X) (h.obj_obj e' X) hm).trans
    (SkeinCat.arrow_mk_homMk_eq_of_figure_eq k θ (map_points (hs 0) (fun i => ?_) X _ _ _).symm
      (map_points (hs 1) (fun i => ?_) X _ _ _).symm
      ((SurfaceDiagram.figure_trace σ hσ hU hinj hd _).trans
        ((strands_comp hs e X).symm.trans hT.symm)))
  · exact (congrArg (fun e : DiscFamily r U => e.map i) γ.source).symm.trans (hγ 0 i)
  · exact (congrArg (fun e : DiscFamily r U => e.map i) γ.target).symm.trans (hγ 1 i)

omit h in
/-- A full turn of a disc acts by the twist of the coefficients. -/
theorem map_app_eq_twist (hθ : TensorCat.IsRibbon θ)
    {Φ : FundamentalGroupoid (DiscFamily 1 U) ⥤ ((Fin 1 → C) ⥤ SkeinCat k θ U)}
    (h : IsDiscValue k θ Φ) {e : DiscFamily 1 U} (γ : Path e e)
    (hγ : ∀ (t : unitInterval) (p : ℝ × ℝ),
      (γ t).map 0 p = e.map 0 ((Block.spin 1 (2 * Real.pi * t)).app p)) (X : Fin 1 → C) :
    (Φ.map (FundamentalGroupoid.fromPath (.mk γ))).app X =
      (Φ.obj ⟨e⟩).map fun i => θ.hom.app (X i) := by
  have hf := isEmbeddingIsotopy_turn e
  have hU : ∀ p ∈ (⊤ : Opens (ℝ × ℝ)), e.map 0 p ∈ U := fun p _ => e.mem 0 p
  have hi : Function.Injective (e.map 0) := fun p q h => (e.injective 0 0 p q h).2
  have h0 := map_turn_eq_map e (.inl rfl)
  have h1 := map_turn_eq_map e (.inr rfl)
  have hX : X = fun _ => X 0 := funext fun i => congrArg X (Subsingleton.elim _ _)
  have hm : ∀ E : Diagram (RibbonDiagramB.point (X 0, true)) (RibbonDiagramB.point (X 0, true)),
      ((E.toSurface.inclusion le_top).map (e.map 0) U (e.contMDiff 0) hU hi.injOn
        fun p _ => e.det_pos 0 p).figure = E.figure.toSurface.image (e.map 0) := fun E =>
    (SurfaceDiagram.figure_map _ _ _ _ _ _ _).trans
      (congrArg (SurfaceFigure.map (e.map 0)) E.figure_toSurface)
  -- the turn traces a ribbon that is isotopic to the image of the twist
  obtain ⟨T, hT, hTm⟩ := h.map_app γ (fun t _ => (turn e t).map 0) (fun _ => hf.contMDiff)
    (fun t => funext fun i => by rw [Subsingleton.elim i 0]; exact funext (hγ t)) X
  obtain ⟨E, hE⟩ : ∃ E : Diagram (RibbonDiagramB.point (X 0, true))
      (RibbonDiagramB.point (X 0, true)), E.figure = RibbonDiagramB.figure
        (RibbonDiagramB.twist (FreeMonoidalCategory.of (X 0, true))) :=
    RibbonDiagramB.isDrawn (RibbonDiagramB.twist (FreeMonoidalCategory.of (X 0, true)))
  have a1 := SkeinCat.arrow_mk_homMk_eq_of_figure_eq k θ (map_centre e X h0 _ _ _).symm
    (map_centre e X h1 _ _ _).symm (T := T)
    (T' := (SurfaceDiagram.verticals (centre (X 0))).mapLevel hf isLevelChange_time)
    ((figure_mapLevel_verticals hf (X 0)).trans
      ((congrArg (strands fun t _ => (turn e t).map 0) hX.symm).trans hT.symm))
  have a2 := congrArg Arrow.mk (SkeinCat.homMk_mapLevel_eq k θ
    (SurfaceDiagram.verticals (centre (X 0))) hf isLevelChange_time isLevelChange_smoothStep
    (Filter.EventuallyEq.refl _ _) (Filter.EventuallyEq.refl _ _))
  have a3 := SkeinCat.arrow_mk_homMk_eq_of_figure_eq k θ
    ((map_centre e X h0 _ _ _).trans (map_centre e X rfl _ _ _).symm)
    ((map_centre e X h1 _ _ _).trans (map_centre e X rfl _ _ _).symm)
    (T := (SurfaceDiagram.verticals (centre (X 0))).mapLevel hf isLevelChange_smoothStep)
    (T' := (E.toSurface.inclusion le_top).map (e.map 0) U (e.contMDiff 0) hU hi.injOn
      fun p _ => e.det_pos 0 p) ((hm E).trans (hE ▸ (figure_mapLevel_turn (X 0) e).symm))
  -- the coupon of the twist has the same value
  obtain ⟨T', hT', hTm'⟩ := h.obj_map e (X := X) (Y := X) fun i => θ.hom.app (X i)
  have a4 := fun S : SurfaceDiagram ⊤ (centre (X 0)) (centre (X 0)) =>
    SkeinCat.arrow_mk_induced_map_homMk k θ (e.map 0) (e.contMDiff 0) hi (e.det_pos 0) hU S
  have a5 := SkeinCat.homMk_toSurface_eq_of_eval_eq k θ hθ (subset_univ _) le_top
    (SkeinCat.couponDiagram_figure (θ.hom.app (X 0))) hE rfl
  have a6 := SkeinCat.arrow_mk_homMk_eq_of_figure_eq k θ (map_centre e X rfl _ _ _)
    (map_centre e X rfl _ _ _) (T' := T')
    (T := ((SkeinCat.couponDiagram (θ.hom.app (X 0))).toSurface.inclusion le_top).map (e.map 0) U
      (e.contMDiff 0) hU hi.injOn fun p _ => e.det_pos 0 p)
    ((hT'.trans (iSup_unique _)).trans
      ((hm _).trans (congrArg (fun F : Figure C => F.toSurface.image (e.map 0))
        (SkeinCat.couponDiagram_figure _))).symm)
  refine Arrow.mk_injective _ _ ?_
  refine (SkeinCat.arrow_mk_eq_of_heq (h.obj_obj e X) (h.obj_obj e X) hTm).trans ?_
  refine (a1.trans (a2.trans (a3.trans ?_))).trans
    (SkeinCat.arrow_mk_eq_of_heq (h.obj_obj e X) (h.obj_obj e X) hTm').symm
  refine Eq.trans ?_ a6
  exact ((a4 _).symm.trans (congrArg (fun g => Arrow.mk (CategoryTheory.Functor.map _ g))
    a5.symm)).trans (a4 _)

end Values

end Published5.SkeinDiscs.Test
