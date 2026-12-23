import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBall

/-!
# The ends of the graph of the round pants

Each free end lies at a marked point of one of the three spheres with the colour, sign and field
of that point, and the graph meets the boundary nowhere else; the pants are connected.
-/

noncomputable section

open CategoryTheory Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open SphereCurves (sphere₂)
open DecoratedSurface (gradingSphere gradingPoint coe_gradingPoint)

theorem val_inFace_inl (y : UnitSphere 2) :
    domain.val (bordism.inFace (Sum.inl y)) = leftCentre + (y : EuclideanSpace ℝ (Fin 3)) := by
  refine (val_collar_left (y, 0)).trans ?_
  rw [RadialCollar.halfCollar, show Prod.map id halfLineCoord
    ((y, 0) : UnitSphere 2 × EuclideanHalfSpace 1) = (y, (0 : ℝ)) from rfl,
    RadialCollar.collarMap_zero, one_smul]

theorem val_inFace_inr (y : UnitSphere 2) :
    domain.val (bordism.inFace (Sum.inr y)) = rightCentre + (y : EuclideanSpace ℝ (Fin 3)) := by
  refine (val_collar_right (y, 0)).trans ?_
  rw [RadialCollar.halfCollar, show Prod.map id halfLineCoord
    ((y, 0) : UnitSphere 2 × EuclideanHalfSpace 1) = (y, (0 : ℝ)) from rfl,
    RadialCollar.collarMap_zero, one_smul]

theorem val_outFace (y : UnitSphere 2) :
    domain.val (bordism.outFace y) = (4 : ℝ) • (y : EuclideanSpace ℝ (Fin 3)) := by
  refine (val_collar_out (y, 0)).trans ?_
  rw [RadialCollar.halfCollar, show Prod.map id halfLineCoord
    ((y, 0) : UnitSphere 2 × EuclideanHalfSpace 1) = (y, (0 : ℝ)) from rfl,
    RadialCollar.collarMap_zero, zero_add]

/-- A translated and scaled parametrisation of a sphere has the scaled differential of the
sphere. -/
theorem differential_val_comp {f : UnitSphere 2 → domain.Space}
    (hf : MDifferentiable (𝓡 2) (collarModel 2) f) {c : EuclideanSpace ℝ (Fin 3)} {k : ℝ}
    (h : ∀ y, domain.val (f y) = c + k • (y : EuclideanSpace ℝ (Fin 3))) (y : UnitSphere 2)
    (v : EuclideanSpace ℝ (Fin 2)) :
    differential (collarModel 2) (𝓡 3) domain.val (f y)
      (differential (𝓡 2) (collarModel 2) f y v) = k • sphereIncl y v := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 := mfderiv_comp y ((domain.contMDiff_val (f y)).mdifferentiableAt (by simp)) (hf y)
  rw [show domain.val ∘ f =
    (fun x ↦ c + k • x) ∘ (Subtype.val : UnitSphere 2 → EuclideanSpace ℝ (Fin 3)) from
      funext h] at h1
  have hA : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ c + k • x)
      (k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (y : EuclideanSpace ℝ (Fin 3)) :=
    ((hasFDerivAt_id _).const_smul k).const_add c
  have e := (hA.hasMFDerivAt.comp y
    (f := (Subtype.val : UnitSphere 2 → EuclideanSpace ℝ (Fin 3)))
    ((contMDiff_coe_sphere (m := ∞) (E := EuclideanSpace ℝ (Fin 3)) (n := 2) y).mdifferentiableAt
      (by simp)).hasMFDerivAt).mfderiv
  exact DFunLike.congr_fun (h1.symm.trans e) v

theorem mdifferentiable_inFace :
    MDifferentiable (𝓡 2) (collarModel 2) (bordism.inFace : UnitSphere 2 ⊕ UnitSphere 2 → _) :=
  (isLocalDiffeomorph_inCollar.contMDiff.comp
    (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)

theorem mdifferentiable_outFace :
    MDifferentiable (𝓡 2) (collarModel 2) (bordism.outFace : UnitSphere 2 → _) :=
  (isLocalDiffeomorph_outCollar.contMDiff.comp
    (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)

theorem differential_val_inFace_inl (y : UnitSphere 2) (v : EuclideanSpace ℝ (Fin 2)) :
    differential (collarModel 2) (𝓡 3) domain.val (bordism.inFace (Sum.inl y))
      (differential (𝓡 2) (collarModel 2) bordism.inFace (Sum.inl y) v) = sphereIncl y v := by
  have hs := mdifferentiable_inFace (Sum.inl y)
  have hc := mfderiv_comp y hs (mdifferentiableAt_inl (I := 𝓡 2) (M' := UnitSphere 2) y)
  rw [mfderiv_sumInl (q := y) (p := Sum.inl y)] at hc
  have h := differential_val_comp (f := bordism.inFace ∘ Sum.inl)
    (fun x ↦ (mdifferentiable_inFace (Sum.inl x)).comp x
      (mdifferentiableAt_inl x))
    (k := 1) (fun x ↦ (val_inFace_inl x).trans (by rw [one_smul])) y v
  rw [one_smul] at h
  refine Eq.trans ?_ h
  exact congrArg _ (DFunLike.congr_fun hc v).symm

theorem differential_val_inFace_inr (y : UnitSphere 2) (v : EuclideanSpace ℝ (Fin 2)) :
    differential (collarModel 2) (𝓡 3) domain.val (bordism.inFace (Sum.inr y))
      (differential (𝓡 2) (collarModel 2) bordism.inFace (Sum.inr y) v) = sphereIncl y v := by
  have hs := mdifferentiable_inFace (Sum.inr y)
  have hc := mfderiv_comp y hs (mdifferentiableAt_inr (I := 𝓡 2) (M := UnitSphere 2) y)
  rw [mfderiv_sumInr (q' := y)] at hc
  have h := differential_val_comp (f := bordism.inFace ∘ Sum.inr)
    (fun x ↦ (mdifferentiable_inFace (Sum.inr x)).comp x
      (mdifferentiableAt_inr x))
    (k := 1) (fun x ↦ (val_inFace_inr x).trans (by rw [one_smul])) y v
  rw [one_smul] at h
  refine Eq.trans ?_ h
  exact congrArg _ (DFunLike.congr_fun hc v).symm

theorem differential_val_outFace (y : UnitSphere 2) (v : EuclideanSpace ℝ (Fin 2)) :
    differential (collarModel 2) (𝓡 3) domain.val (bordism.outFace y)
      (differential (𝓡 2) (collarModel 2) bordism.outFace y v) = (4 : ℝ) • sphereIncl y v :=
  differential_val_comp mdifferentiable_outFace
    (fun x ↦ (val_outFace x).trans (zero_add _).symm) y v

variable (k l : ℤ) (r : ℕ) [r.AtLeastTwo]


/-- The abscissa, the height and the vector of a marked point of a sphere. -/
theorem gradingPoint_plane (j : Fin 3) :
    ((gradingPoint j).proj : EuclideanSpace ℝ (Fin 3)) =
        planePoint (![-4 / 5, 0, 4 / 5] j) (![3 / 5, 1, 3 / 5] j) ∧
      sphereIncl (gradingPoint j).proj (gradingPoint j).2 =
        planePoint (![24 / 25, 2, 24 / 25] j) (![32 / 25, 0, -32 / 25] j) := by
  rw [coe_gradingPoint, BallArc.sphereIncl_gradingPoint]
  fin_cases j <;> exact ⟨rfl, rfl⟩

/-- An end that meets a sphere at right angles in a framed point is a marked end. -/
theorem isMarkedEnd_of_core {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {face : X → domain.Space}
    {p : TangentBundle (𝓡 2) X} (j : Fin 3) {cx ρ : ℝ}
    (hface : domain.val (face p.proj) =
      planePoint cx 0 + ρ • ((gradingPoint j).proj : EuclideanSpace ℝ (Fin 3)))
    (hd : ∀ v : EuclideanSpace ℝ (Fin 2), differential (collarModel 2) (𝓡 3) domain.val
      (face p.proj) (differential (𝓡 2) (collarModel 2) face p.proj v) =
        ρ • sphereIncl (gradingPoint j).proj v)
    (hp2 : (p.2 : EuclideanSpace ℝ (Fin 2)) = (gradingPoint j).2)
    {i : Fin (slots k l).length} {b : Fin 2} {t : ℝ} (hbt : ((b : ℕ) : ℝ) = t) {pos : Bool}
    {col : UnrolledWeightModule r} (hcol : colour k l r (slot k l i) = col) (hρ : 0 < ρ)
    (hx : coreX (offset k l) (slot k l i) t = cx + ρ * ![-4 / 5, 0, 4 / 5] j)
    (hz : coreZ (slot k l i) t = ρ * ![3 / 5, 1, 3 / 5] j)
    (hnx : -(bandScale (slot k l i) t * speedZ (slot k l i) t) =
      ρ * (if pos then (1 : ℝ) else -1) * ![24 / 25, 2, 24 / 25] j)
    (hnz : bandScale (slot k l i) t * speedX (offset k l) (slot k l i) t =
      ρ * (if pos then (1 : ℝ) else -1) * ![32 / 25, 0, -32 / 25] j)
    (hdot : ![-4 / 5, 0, 4 / 5] j * speedX (offset k l) (slot k l i) t +
      ![3 / 5, 1, 3 / 5] j * speedZ (slot k l i) t ≠ 0) :
    IsMarkedEnd (graph k l r) face p pos col i b := by
  obtain ⟨hy, hu⟩ := gradingPoint_plane j
  have hpt : core (offset k l) (slot k l i) t =
      planePoint cx 0 + ρ • ((gradingPoint j).proj : EuclideanSpace ℝ (Fin 3)) := by
    rw [hy, core, hx, hz]; ext m; fin_cases m <;> simp [planePoint]
  have hn : field (offset k l) (slot k l i) t =
      (1 : ℝ) • ρ • (if pos then (1 : ℝ) else -1) • sphereIncl (gradingPoint j).proj p.2 := by
    rw [one_smul, show (p.2 : EuclideanSpace ℝ (Fin 2)) = (gradingPoint j).2 from hp2, hu, field,
      speed, planeFraming_planePoint, smul_planePoint, smul_planePoint, smul_planePoint,
      planePoint_inj]
    exact ⟨by rw [mul_neg, hnx]; ring, by rw [hnz]; ring⟩
  have hcross : inner ℝ ((gradingPoint j).proj : EuclideanSpace ℝ (Fin 3))
      (speed (offset k l) (slot k l i) t) ≠ 0 := by
    rw [hy]
    refine fun h ↦ hdot ?_
    generalize slot k l i = m at h ⊢
    simp [PiLp.inner_apply, Fin.sum_univ_three, speed, planePoint] at h
    linarith
  subst hbt
  have ht : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
  have hp : (band (offset k l) (slot k l i) ((b : ℕ) : ℝ)).proj = face p.proj :=
    domain.val_injective ((val_band (offset_mem k l) ht).trans (hpt.trans hface.symm))
  refine ⟨hcol, hp, ?_, 1, one_pos, ?_⟩
  · rintro ⟨v, hv⟩
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have h1 : speed (offset k l) (slot k l i) ((b : ℕ) : ℝ) =
        ρ • sphereIncl (gradingPoint j).proj v := by
      refine (differential_val_velocity (offset_mem k l) ht).symm.trans ?_
      rw [← hd v]
      exact (congrArg (fun z ↦ differential (collarModel 2) (𝓡 3) domain.val z _) hp).trans
        (congrArg _ hv.symm)
    have hm : ρ • sphereIncl (gradingPoint j).proj v ∈
        (ℝ ∙ ((gradingPoint j).proj : EuclideanSpace ℝ (Fin 3)))ᗮ :=
      Submodule.smul_mem _ _
        ((range_mvfderiv_subtypeVal (n := 2) (gradingPoint j).proj).le
          (LinearMap.mem_range_self _ v))
    rw [← h1, Submodule.mem_orthogonal_singleton_iff_inner_right] at hm
    exact hcross hm
  · refine (domain.bijective_differential_val (face p.proj)).1 ?_
    refine ((congrArg (fun z ↦ differential (collarModel 2) (𝓡 3) domain.val z _) hp).symm.trans
      ((differential_val_band (offset_mem k l) ht).trans hn)).trans ?_
    erw [map_smul, hd, map_smul]

theorem hspeed : 0 < 3 / 2 - squareHalf := by linarith [squareHalf_le]

/-- The end of an arc at a place of a sphere meets it in the framed point of that place. -/
theorem isMarkedEnd_sphere {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {face : X → domain.Space}
    {p : TangentBundle (𝓡 2) X} {s j : Fin 3} {i : Fin (slots k l).length} {b : Fin 2}
    (h : sphereEnd (s, j) = (slot k l i, b)) {pos : Bool} (hpos : pos = ![true, true, false] j)
    {col : UnrolledWeightModule r}
    (hcol : col = DecoratedSurface.gradingColour r (![k, l, k + l] s) j)
    (hface : domain.val (face p.proj) = planePoint (![-2, 2, 0] s) 0 +
      (![1, 1, 4] s : ℝ) • ((gradingPoint j).proj : EuclideanSpace ℝ (Fin 3)))
    (hd : ∀ v : EuclideanSpace ℝ (Fin 2), differential (collarModel 2) (𝓡 3) domain.val
      (face p.proj) (differential (𝓡 2) (collarModel 2) face p.proj v) =
        (![1, 1, 4] s : ℝ) • sphereIncl (gradingPoint j).proj v)
    (hp2 : (p.2 : EuclideanSpace ℝ (Fin 2)) = (gradingPoint j).2) :
    IsMarkedEnd (graph k l r) face p pos col i b ∧ decide (b = ![1, 1, 0] s) = pos := by
  subst hpos
  obtain ⟨hi, rfl⟩ := Prod.ext_iff.1 h
  dsimp only at hi
  have := hspeed
  have hq : 3 / 2 - squareHalf ≠ 0 := this.ne'
  have hinv := inv_mul_cancel₀ hq
  have fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  refine ⟨isMarkedEnd_of_core k l r j hface hd hp2 (t := (((sphereEnd (s, j)).2 : ℕ) : ℝ)) rfl
    ?_
    ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · rw [← hi, hcol]
    obtain rfl | rfl | rfl := fin3 s <;> obtain rfl | rfl | rfl := fin3 j <;> rfl
  all_goals
    try rw [← hi]
    obtain rfl | rfl | rfl := fin3 s <;> obtain rfl | rfl | rfl := fin3 j
  all_goals first
    | rfl
    | (simp [sphereEnd, coreX, coreZ, speedX, speedZ, bandScale, bend] <;>
        first | linarith | linear_combination 2 * hinv |
          linear_combination 8 * hinv)

theorem isMarkedEnd_endEquiv (i : Fin (slots k l).length) (b : Fin 2)
    (e : Fin ((source k l r).numPoints + (target k l r).numPoints))
    (h : endpoint k l r (i, b) = Sum.inr e) :
    Sum.elim
      (fun p ↦ IsMarkedEnd (X := (source k l r).surface.carrier) (graph k l r) bordism.inFace
        ((source k l r).point p) ((source k l r).sign p) ((source k l r).colour p) i b ∧
          decide (b = 1) = (source k l r).sign p)
      (fun p ↦ IsMarkedEnd (X := (target k l r).surface.carrier) (graph k l r) bordism.outFace
        ((target k l r).point p) ((target k l r).sign p) ((target k l r).colour p) i b ∧
          decide (b = 0) = (target k l r).sign p)
      (endEquiv k l r e) := by
  replace h := (endpoint_eq_iff k l r).1 h
  change sphereEnd (pointSite k l r (endEquiv k l r e)) = (slot k l i, b) at h
  rcases hz : endEquiv k l r e with z | q <;> rw [hz] at h
  · obtain ⟨q | q, rfl⟩ := finSumFinEquiv.surjective z <;> rw [pointSite_inl] at h
    · have key : ∀ (p : TangentBundle (𝓡 2) (source k l r).surface.carrier) (pos : Bool)
          (col : UnrolledWeightModule r),
          p = (⟨Sum.inl ((gradingSphere r k).point q).proj,
            ((gradingSphere r k).point q).2⟩ :
              TangentBundle (𝓡 2) (UnitSphere 2 ⊕ UnitSphere 2)) →
          pos = (gradingSphere r k).sign q →
          col = (gradingSphere r k).colour q →
            IsMarkedEnd (X := (source k l r).surface.carrier) (graph k l r) bordism.inFace p pos
              col i b ∧ decide (b = 1) = pos := by
        rintro _ _ _ rfl rfl rfl
        exact isMarkedEnd_sphere k l r (X := (source k l r).surface.carrier) h rfl rfl
          ((val_inFace_inl _).trans (congrArg₂ (· + ·)
            (show _ = planePoint (-2) 0 by rfl) (one_smul ℝ _).symm))
          (fun v ↦ (differential_val_inFace_inl _ v).trans (one_smul ℝ _).symm) rfl
      exact key _ _ _ (DecoratedSurface.disjointUnion_point_inl q)
        (DecoratedSurface.disjointUnion_sign (Sum.inl q))
        (DecoratedSurface.disjointUnion_colour (Sum.inl q))
    · have key : ∀ (p : TangentBundle (𝓡 2) (source k l r).surface.carrier) (pos : Bool)
          (col : UnrolledWeightModule r),
          p = (⟨Sum.inr ((gradingSphere r l).point q).proj,
            ((gradingSphere r l).point q).2⟩ :
              TangentBundle (𝓡 2) (UnitSphere 2 ⊕ UnitSphere 2)) →
          pos = (gradingSphere r l).sign q →
          col = (gradingSphere r l).colour q →
            IsMarkedEnd (X := (source k l r).surface.carrier) (graph k l r) bordism.inFace p pos
              col i b ∧ decide (b = 1) = pos := by
        rintro _ _ _ rfl rfl rfl
        exact isMarkedEnd_sphere k l r (X := (source k l r).surface.carrier) h rfl rfl
          ((val_inFace_inr _).trans (congrArg₂ (· + ·)
            (show _ = planePoint 2 0 by rfl) (one_smul ℝ _).symm))
          (fun v ↦ (differential_val_inFace_inr _ v).trans (one_smul ℝ _).symm) rfl
      exact key _ _ _ (DecoratedSurface.disjointUnion_point_inr q)
        (DecoratedSurface.disjointUnion_sign (Sum.inr q))
        (DecoratedSurface.disjointUnion_colour (Sum.inr q))
  · exact isMarkedEnd_sphere k l r (X := (target k l r).surface.carrier) h rfl rfl
      ((val_outFace _).trans ((zero_add _).symm.trans (congrArg (· + _)
        (show (0 : EuclideanSpace ℝ (Fin 3)) = planePoint 0 0 by
          ext m; fin_cases m <;> simp [planePoint]))))
      (differential_val_outFace _) rfl

theorem mem_image {z : domain.Space} :
    z ∈ (graph k l r).image ↔
      (∃ i ∈ slots k l, ∃ t ∈ Icc (0 : ℝ) 1, core (offset k l) i t = domain.val z) ∨
        ∃ q ∈ Icc (0 : ℝ × ℝ) 1, couponPoint q = domain.val z := by
  constructor
  · rintro (h | h)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
      rcases e with e | e
      · exact e.elim0
      · exact Or.inl ⟨_, slot_mem k l e, t, ht, (val_band (offset_mem k l) ht).symm⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
      exact Or.inr ⟨q, hq, (val_coupon q).symm⟩
  · rintro (⟨i, hi, t, ht, h⟩ | ⟨q, hq, h⟩)
    · obtain ⟨n, rfl⟩ := List.mem_iff_get.1 hi
      exact Or.inl (mem_iUnion.2 ⟨Sum.inr n, t, ht,
        domain.val_injective ((val_band (offset_mem k l) ht).trans h)⟩)
    · exact Or.inr (mem_iUnion.2 ⟨0, q, hq, domain.val_injective ((val_coupon q).trans h)⟩)

/-- The graph lies in the upper half of the plane. -/
theorem val_image {z : domain.Space} (hz : z ∈ (graph k l r).image) :
    domain.val z 1 = 0 ∧ 0 < domain.val z 2 := by
  rcases (mem_image k l r).1 hz with ⟨i, -, t, ht, h⟩ | ⟨q, hq, h⟩ <;> rw [← h]
  · obtain ⟨⟨-, a, -⟩, ⟨-, b, -⟩, ⟨-, c, -⟩, -, d, -⟩ := core_bounds (offset k l) ht
    obtain ⟨-, -, f, ⟨e, -⟩, -⟩ := leg_bounds (offset_mem k l) ht
    have := squareHalf_pos
    refine ⟨rfl, show (0 : ℝ) < coreZ i t from ?_⟩
    obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i <;> linarith
  · obtain ⟨-, h2, -⟩ := couponPoint_bounds hq
    exact ⟨rfl, by linarith [squareHalf_le]⟩

theorem norm_val_of_mem_boundary {z : domain.Space}
    (hz : z ∈ (collarModel 2).boundary domain.Space) :
    ‖domain.val z‖ = 4 ∨ ‖domain.val z - leftCentre‖ = 1 ∨
      ‖domain.val z - rightCentre‖ = 1 := by
  rw [domain.boundary_eq] at hz
  obtain ⟨⟨y, a⟩, ha, rfl⟩ := hz
  obtain rfl : a = 0 := ha
  rcases y with (y | y) | y
  · refine Or.inr (Or.inl ?_)
    rw [show domain.val (domain.collar (Sum.inl (Sum.inl y), 0)) = leftCentre + y from
      val_inFace_inl y, add_sub_cancel_left, norm_eq_of_mem_sphere]
  · refine Or.inr (Or.inr ?_)
    rw [show domain.val (domain.collar (Sum.inl (Sum.inr y), 0)) = rightCentre + y from
      val_inFace_inr y, add_sub_cancel_left, norm_eq_of_mem_sphere]
  · refine Or.inl ?_
    rw [show domain.val (domain.collar (Sum.inr y, 0)) = (4 : ℝ) • (y : EuclideanSpace ℝ (Fin 3))
      from val_outFace y, norm_smul, norm_eq_of_mem_sphere]
    norm_num

theorem free_end_mem (i : Fin (slots k l).length) (b : Fin 2)
    (e : Fin ((source k l r).numPoints + (target k l r).numPoints))
    (h : endpoint k l r (i, b) = Sum.inr e) :
    (band (offset k l) (slot k l i) ((b : ℕ) : ℝ)).proj ∈
      bordism.inFace '' (source k l r).points ∪ bordism.outFace '' (target k l r).points := by
  have hm := isMarkedEnd_endEquiv k l r i b e h
  cases hq : endEquiv k l r e with
  | inl q => rw [hq] at hm; exact Or.inl ⟨_, ⟨q, rfl⟩, hm.1.2.1.symm⟩
  | inr q => rw [hq] at hm; exact Or.inr ⟨_, ⟨q, rfl⟩, hm.1.2.1.symm⟩

/-- The graph meets the boundary in the marked points alone. -/
theorem image_inter_boundary :
    (graph k l r).image ∩ (collarModel 2).boundary domain.Space =
      bordism.inFace '' (source k l r).points ∪ bordism.outFace '' (target k l r).points := by
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    rcases hz with h | h
    · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 h
      rcases k with k | i
      · exact k.elim0
      have hn := norm_val_of_mem_boundary hb
      rw [show domain.val ((graph k l r).curve (Sum.inr i) t) = core (offset k l) (slot k l i) t
        from val_band (offset_mem k l) ht] at hn
      have key : ∀ b : Fin 2, ((b : ℕ) : ℝ) = t → (slot k l i = 3 → b ≠ 1) →
          (slot k l i = 4 ∨ slot k l i = 5 → b ≠ 0) →
          (graph k l r).curve (Sum.inr i) t ∈
            bordism.inFace '' (source k l r).points ∪ bordism.outFace '' (target k l r).points := by
        rintro b rfl h3 h4
        cases he : endpoint k l r (i, b) with
        | inl c =>
          rcases endpoint_eq_inl k l r he with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
          · exact absurd rfl (h3 hi)
          · exact absurd rfl (h4 hi)
        | inr e => exact free_end_mem k l r i b e he
      rcases endpoint_of_mem_sphere (offset_mem k l) _ ht hn with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
      · exact key 0 (by simp) (fun _ ↦ by decide) fun h ↦ (h.elim hi.1 hi.2).elim
      · exact key 1 (by simp) (fun h ↦ absurd h hi) fun _ ↦ by decide
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
      exfalso
      have hn := norm_val_of_mem_boundary hb
      rw [show domain.val ((graph k l r).coupon c q) = couponPoint q from val_coupon q] at hn
      obtain ⟨⟨q1, q2⟩, q3, q4⟩ := couponPoint_bounds hq
      have e0 : ‖couponPoint q‖ ^ 2 = _ := norm_sq_planePoint _ _
      have e1 := norm_sq_sub_leftCentre (couponPoint q)
      have e2 := norm_sq_sub_rightCentre (couponPoint q)
      have := squareHalf_le
      have := squareHalf_pos
      have hy : couponPoint q 1 = 0 := rfl
      rcases hn with hn | hn | hn
      · rw [hn] at e0
        change (4 : ℝ) ^ 2 = couponPoint q 0 ^ 2 + couponPoint q 2 ^ 2 at e0
        nlinarith
      · rw [hn, hy] at e1; nlinarith
      · rw [hn, hy] at e2; nlinarith
  · intro hz
    obtain ⟨i, b, hib, -⟩ : ∃ (i : Fin (slots k l).length) (b : Fin 2),
        (band (offset k l) (slot k l i) ((b : ℕ) : ℝ)).proj = z ∧
        ∃ e, endpoint k l r (i, b) = Sum.inr e := by
      have key : ∀ e, ∃ (i : Fin (slots k l).length) (b : Fin 2),
        endpoint k l r (i, b) = Sum.inr e :=
        fun e ↦
        ⟨_, _, (endpoint k l r).apply_symm_apply (Sum.inr e)⟩
      rcases hz with ⟨x, ⟨q, rfl⟩, rfl⟩ | ⟨x, ⟨q, rfl⟩, rfl⟩
      · obtain ⟨i, b, h⟩ := key ((endEquiv k l r).symm (Sum.inl q))
        have hm := isMarkedEnd_endEquiv k l r i b _ h
        rw [Equiv.apply_symm_apply] at hm
        exact ⟨i, b, hm.1.2.1, _, h⟩
      · obtain ⟨i, b, h⟩ := key ((endEquiv k l r).symm (Sum.inr q))
        have hm := isMarkedEnd_endEquiv k l r i b _ h
        rw [Equiv.apply_symm_apply] at hm
        exact ⟨i, b, hm.1.2.1, _, h⟩
    subst hib
    refine ⟨Or.inl (mem_iUnion.2 ⟨Sum.inr i, _, ⟨by positivity, ?_⟩, rfl⟩), ?_⟩
    · exact_mod_cast Nat.le_of_lt_succ b.isLt
    · rcases hz with ⟨x, -, hx⟩ | ⟨x, -, hx⟩ <;> rw [← hx]
      · exact bordism.inFace_mem_boundary x
      · exact bordism.outFace_mem_boundary x

end Canon.RoundPants
