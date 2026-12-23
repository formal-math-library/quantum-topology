import Canon.Manifold.Models.ClosedBallArcs
import Canon.Surface.Basic.Sanity
import Canon.TopologicalFour.Tower.FramedPiece

/-!
# Tests for framed pieces

The standard handle in the 4-ball is a framed piece; its block, core and attaching region are
computed.  Genus zero pieces have no curves, the two curves of a pair are different, and a piece
attached to another one has its boundary on the boundary of the block.
-/

noncomputable section

namespace TopologicalFour.FramedPieceSanity

open scoped Manifold ContDiff
open Set Metric
open Manifold (ClosedBall)

/-- The plane as the first two coordinates of `ℝ⁴`. -/
def firstPair : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, v 1, 0, 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

/-- The plane as the last two coordinates of `ℝ⁴`. -/
def lastPair : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[0, 0, v 0, v 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

/-- The shrinking of the last two coordinates into the unit disc. -/
def shrinkMap (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (Real.sqrt (1 + (y 2 ^ 2 + y 3 ^ 2)))⁻¹ • y

/-- The inverse stretching. -/
def stretchMap (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (Real.sqrt (1 - (y 2 ^ 2 + y 3 ^ 2)))⁻¹ • y

theorem contDiff_shrinkMap : ContDiff ℝ ∞ shrinkMap := by
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => 1 + (y 2 ^ 2 + y 3 ^ 2) := by fun_prop
  exact ((h.sqrt fun y => by positivity).inv fun y => by positivity).smul contDiff_id

theorem one_sub_shrinkMap (y : EuclideanSpace ℝ (Fin 4)) :
    1 - (shrinkMap y 2 ^ 2 + shrinkMap y 3 ^ 2) = (1 + (y 2 ^ 2 + y 3 ^ 2))⁻¹ := by
  simp only [shrinkMap, PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow]
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem stretchMap_shrinkMap (y : EuclideanSpace ℝ (Fin 4)) : stretchMap (shrinkMap y) = y := by
  rw [stretchMap, one_sub_shrinkMap, Real.sqrt_inv, inv_inv, shrinkMap, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

theorem injective_fderiv_shrinkMap (y : EuclideanSpace ℝ (Fin 4)) :
    Function.Injective (fderiv ℝ shrinkMap y) := by
  have hs : DifferentiableAt ℝ shrinkMap y :=
    (contDiff_shrinkMap.differentiable (by simp)).differentiableAt
  have hg : DifferentiableAt ℝ stretchMap (shrinkMap y) := by
    have h : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 4) => 1 - (z 2 ^ 2 + z 3 ^ 2))
        (shrinkMap y) := by fun_prop
    have hne : (fun z : EuclideanSpace ℝ (Fin 4) => 1 - (z 2 ^ 2 + z 3 ^ 2)) (shrinkMap y) ≠ 0 := by
      simp only [one_sub_shrinkMap]; positivity
    exact ((h.sqrt hne).inv (by simp only [one_sub_shrinkMap]; positivity)).smul differentiableAt_id
  have h := fderiv_comp y hg hs
  rw [show stretchMap ∘ shrinkMap = id from funext stretchMap_shrinkMap, fderiv_id] at h
  intro u v huv
  have hu := DFunLike.congr_fun h u
  have hv := DFunLike.congr_fun h v
  simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.comp_apply] at hu hv
  rw [hu, hv, huv]

/-- The coordinates in `ℝ⁴` of a point of the disc times the plane. -/
def coords (p : ClosedBall 2 × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  firstPair p.1.val + lastPair p.2

theorem contMDiff_coords : ContMDiff ((𝓡∂ 2).prod (𝓡 2)) (𝓡 4) ∞ coords :=
  (firstPair.contMDiff.comp (ClosedBall.contMDiff_val.comp contMDiff_fst)).add
    (lastPair.contMDiff.comp contMDiff_snd)

theorem injective_mfderiv_coords (p : ClosedBall 2 × EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (mfderiv ((𝓡∂ 2).prod (𝓡 2)) (𝓡 4) coords p) := by
  have hval : HasMFDerivAt (𝓡∂ 2) (𝓡 2) (ClosedBall.val : ClosedBall 2 → _) p.1
      (mfderiv (𝓡∂ 2) (𝓡 2) ClosedBall.val p.1) :=
    (ClosedBall.contMDiff_val p.1).mdifferentiableAt (by simp) |>.hasMFDerivAt
  have h1 := (firstPair.hasMFDerivAt (x := p.1.val)).comp p
    (hval.comp p (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓡 2) (x := p)))
  have h2 := (lastPair.hasMFDerivAt (x := p.2)).comp p
    (hasMFDerivAt_snd (I := 𝓡∂ 2) (I' := 𝓡 2) (x := p))
  have h := h1.add h2
  rw [show coords = (firstPair ∘ ClosedBall.val ∘ Prod.fst) + (lastPair ∘ Prod.snd) from rfl,
    h.mfderiv]
  intro u v huv
  have e : ∀ i : Fin 4, (firstPair (mfderiv (𝓡∂ 2) (𝓡 2) ClosedBall.val p.1 u.1) +
      lastPair u.2) i = (firstPair (mfderiv (𝓡∂ 2) (𝓡 2) ClosedBall.val p.1 v.1) +
      lastPair v.2) i := fun i => congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w i) huv
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp [firstPair, lastPair] at e0 e1 e2 e3
  refine Prod.ext ((ClosedBall.bijective_mfderiv_val p.1).1 ?_) ?_ <;>
    refine PiLp.ext (p := 2) fun i => ?_ <;> fin_cases i <;> assumption

theorem norm_sq_fin_four (y : EuclideanSpace ℝ (Fin 4)) :
    ‖y‖ ^ 2 = (y 0 ^ 2 + y 1 ^ 2) + (y 2 ^ 2 + y 3 ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [sq_abs, add_assoc]

theorem norm_sq_fin_two (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq_abs]

theorem norm_sq_shrinkMap_coords (p : ClosedBall 2 × EuclideanSpace ℝ (Fin 2)) :
    ‖shrinkMap (coords p)‖ ^ 2 =
      (‖p.1.val‖ ^ 2 + ‖p.2‖ ^ 2) / (1 + ‖p.2‖ ^ 2) := by
  have h0 : coords p 2 ^ 2 + coords p 3 ^ 2 = ‖p.2‖ ^ 2 := by
    rw [norm_sq_fin_two]; simp [coords, firstPair, lastPair]
  rw [shrinkMap, h0, norm_smul, mul_pow, norm_sq_fin_four, h0, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity), norm_sq_fin_two p.1.val]
  simp [coords, firstPair, lastPair]
  ring

theorem norm_shrinkMap_coords_le (p : ClosedBall 2 × EuclideanSpace ℝ (Fin 2)) :
    ‖shrinkMap (coords p)‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_shrinkMap_coords, div_le_one (by positivity)]
  have := ClosedBall.norm_val_le p.1
  nlinarith [norm_nonneg p.1.val]

theorem injective_mfderiv_shrinkMap_coords (p : ClosedBall 2 × EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (mfderiv ((𝓡∂ 2).prod (𝓡 2)) (𝓡 4) (fun q => shrinkMap (coords q)) p) := by
  rw [show (fun q => shrinkMap (coords q)) = shrinkMap ∘ coords from rfl,
    mfderiv_comp p
      ((contDiff_shrinkMap.differentiable (by simp)).differentiableAt.mdifferentiableAt)
      (contMDiff_coords.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact (injective_fderiv_shrinkMap _).comp (injective_mfderiv_coords p)

theorem injective_roundCircle_one :
    Function.Injective (ClosedBall.roundCircle 1 (by simp)) := fun z w h => by
  have h' := congrArg ClosedBall.val h
  simp only [ClosedBall.val_roundCircle, one_smul] at h'
  exact Subtype.ext (ClosedBall.planeEquiv.injective h')

/-- Example: the standard handle in the 4-ball, a disc with its tube. -/
def standardHandle : FramedPiece (ClosedBall 4) where
  carrier := ClosedBall 2
  genus := 0
  surface := ⟨ClosedBall.orientation 2, Surface.BasicSanity.isOfType_closedDisc⟩
  bound := ClosedBall.roundCircle 1 (by simp)
  contMDiff_bound := ClosedBall.contMDiff_roundCircle 1 _
  injective_bound := injective_roundCircle_one
  injective_mfderiv_bound := ClosedBall.injective_mfderiv_roundCircle _ one_ne_zero
  range_bound := by
    rw [ClosedBall.boundary_eq]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      simp [ClosedBall.norm_val_roundCircle]
    · intro hx
      obtain ⟨z, hz⟩ := ClosedBall.exists_roundCircle_one_eq x hx
      exact ⟨z, hz⟩
  tube p := ClosedBall.mk (shrinkMap (coords p)) (norm_shrinkMap_coords_le p)
  contMDiff_tube := ClosedBall.contMDiff_mk (m := ⊤)
    (contDiff_shrinkMap.contMDiff.comp contMDiff_coords) _
  injective_mfderiv_tube p := ClosedBall.injective_mfderiv_mk
    (contDiff_shrinkMap.contMDiff.comp contMDiff_coords) _ p
    (injective_mfderiv_shrinkMap_coords p)
  curve k := k.1.elim0
  contMDiff_curve k := k.1.elim0
  injective_curve k := k.1.elim0
  injective_mfderiv_curve k := k.1.elim0
  curve_mem_interior k := k.1.elim0
  crossOnce_curve i := i.elim0
  transverse_curve i := i.elim0
  disjoint_curve k := k.1.elim0

/-- The handle meets the sphere exactly along its attaching part. -/
theorem standardHandle_preimage_boundary :
    standardHandle.tube ⁻¹' (𝓡∂ 4).boundary (ClosedBall 4) =
      (𝓡∂ 2).boundary standardHandle.carrier ×ˢ univ := by
  refine Set.ext fun (p : ClosedBall 2 × EuclideanSpace ℝ (Fin 2)) => ?_
  change ClosedBall.mk (shrinkMap (coords p)) (norm_shrinkMap_coords_le p) ∈
      (𝓡∂ 4).boundary (ClosedBall 4) ↔ p ∈ (𝓡∂ 2).boundary (ClosedBall 2) ×ˢ univ
  rw [ClosedBall.boundary_eq, ClosedBall.boundary_eq, mem_ofPred_eq, ClosedBall.val_mk,
    mem_prod, mem_ofPred_eq, and_iff_left (mem_univ _),
    ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_shrinkMap_coords, one_pow,
    div_eq_one_iff_eq (by positivity), add_left_inj, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- The handle is embedded. -/
theorem standardHandle_injective : Function.Injective standardHandle.tube := by
  intro p q h
  have h' := congrArg stretchMap (congrArg ClosedBall.val h)
  simp only [standardHandle, ClosedBall.val_mk, stretchMap_shrinkMap] at h'
  have e : ∀ i : Fin 4, coords p i = coords q i := fun i =>
    congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w i) h'
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp [coords, firstPair, lastPair] at e0 e1 e2 e3
  refine Prod.ext (ClosedBall.ext ?_) ?_
  · ext i; fin_cases i <;> assumption
  · ext i; fin_cases i <;> assumption

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {P C : FramedPiece M}

/-- A piece of genus zero has no curves. -/
theorem isEmpty_curves (h : P.genus = 0) : IsEmpty (Fin P.genus × Bool) := by
  rw [h]; infer_instance

/-- The two curves of a pair are different. -/
theorem range_curve_ne (i : Fin P.genus) :
    range (P.curve (i, false)) ≠ range (P.curve (i, true)) := fun h => by
  obtain ⟨φ, hφ, hab, hfa, hfb⟩ := P.crossOnce_curve i
  have : ((1 : ℝ), (0 : ℝ)) ∈ φ ⁻¹' range (P.curve (i, false)) := by rw [hfa]; simp
  rw [h, hfb] at this
  simp at this

/-- The two sides of a pair are opposite. -/
theorem side_true (i : Fin P.genus) : P.side (i, true) = -1 ∧ P.side (i, false) = 1 := by
  simp [FramedPiece.side]

/-- The attaching circle of an attached piece lies on the boundary of the block below it, at
`+e` or `-e` over the curve. -/
theorem core_bound_eq {k : Fin P.genus × Bool} (h : C.IsAttachedAlong P k) (θ : Circle) :
    C.core (C.bound θ) = P.tube (P.curve k θ, P.side k • !₂[1, 0]) := by
  obtain ⟨c, e, ε, -, -, -, -, hc, hε, -, he, hw⟩ := h.exists_annulus
  simpa [FramedPiece.core, hc, he] using hw θ 0 ⟨le_rfl, hε⟩ 0 (by simp)

/-- A framing turned by a right angle is not the untwisted one: at the centre of the fibre the
normal of the curve in the surface is matched with the first coordinate. -/
theorem tube_bound_eq {k : Fin P.genus × Bool} (h : C.IsAttachedAlong P k) (θ : Circle)
    (t : ℝ) (ht : |t| ≤ 1) :
    ∃ s : P.carrier, C.tube (C.bound θ, !₂[t, 0]) = P.tube (s, P.side k • !₂[1, 0]) := by
  obtain ⟨c, e, ε, -, -, -, -, -, hε, -, he, hw⟩ := h.exists_annulus
  refine ⟨c (θ, t), ?_⟩
  simpa [he] using hw θ 0 ⟨le_rfl, hε⟩ !₂[t, 0]
    (by simpa [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using ht)

/-- The attaching circle of a piece is immersed in `M`. -/
theorem injective_mfderiv_attachingCircle (θ : Circle) :
    Function.Injective (mfderiv (𝓡 1) (𝓡∂ 4) (fun z => P.tube (P.bound z, 0)) θ) := by
  have hb : MDifferentiableAt (𝓡 1) (𝓡∂ 2) P.bound θ :=
    (P.contMDiff_bound θ).mdifferentiableAt (by simp)
  rw [show (fun z => P.tube (P.bound z, 0)) = P.tube ∘ fun z => (P.bound z, 0) from rfl,
    mfderiv_comp θ (P.contMDiff_tube.mdifferentiableAt (by simp))
      (hb.prodMk mdifferentiableAt_const)]
  refine (P.injective_mfderiv_tube _).comp fun u v h => P.injective_mfderiv_bound θ ?_
  rw [(hb.hasMFDerivAt.prodMk (hasMFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) θ)).mfderiv] at h
  exact congrArg Prod.fst h

/-- An attached piece leaves the block below it straight outwards. -/
theorem exists_core_outside {k : Fin P.genus × Bool} (h : C.IsAttachedAlong P k) (θ : Circle) :
    ∃ (s : C.carrier) (ρ : ℝ), 0 < ρ ∧
      C.core s = P.tube (P.curve k θ, (P.side k * (1 + ρ)) • !₂[1, 0]) := by
  obtain ⟨c, e, ε, -, -, -, -, hc, hε, -, -, hw⟩ := h.exists_annulus
  exact ⟨e (θ, ε / 2), ε / 2, by positivity, by
    simpa [FramedPiece.core, hc] using
      hw θ (ε / 2) ⟨by positivity, by linarith⟩ 0 (by simp)⟩

/-- A family without plumbings is embedded and disjoint on the blocks. -/
theorem eq_of_count_eq_zero {ι : Type*} {D : ι → FramedPiece M}
    (P : Plumbing fun i => (D i).tube)
    (h : P.count = 0) {x y : Σ i, (D i).carrier × EuclideanSpace ℝ (Fin 2)}
    (hx : x.2.2 ∈ closedBall 0 1) (hy : y.2.2 ∈ closedBall 0 1)
    (he : (D x.1).tube x.2 = (D y.1).tube y.2) : x = y := by
  rcases P.eq_or_plumbed x y hx hy he with h' | ⟨k, -⟩
  · exact h'
  · exact (h ▸ k : Fin 0).elim0

/-- Non-example: the handle twice is not a family without plumbings. -/
theorem count_ne_zero_twice (P : Plumbing fun _ : Bool => standardHandle.tube) : P.count ≠ 0 := by
  intro h
  let s : standardHandle.carrier := standardHandle.bound 1
  have hs : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 1 := by simp
  simpa using congrArg Sigma.fst
    (eq_of_count_eq_zero (D := fun _ : Bool => standardHandle) P h (x := ⟨false, s, 0⟩) (y := ⟨true, s, 0⟩) hs hs rfl)

/-- The smooth radial contraction of the plane onto the open unit disc. -/
def squeeze (a : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  OpenPartialHomeomorph.univUnitBall a

theorem norm_squeeze_lt (a : EuclideanSpace ℝ (Fin 2)) : ‖squeeze a‖ < 1 :=
  mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ a))

theorem injective_squeeze : Function.Injective squeeze := fun _ _ h =>
  OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _) h

theorem injective_fderiv_squeeze (a : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (fderiv ℝ squeeze a) := by
  have hs : DifferentiableAt ℝ squeeze a :=
    (OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable one_ne_zero |>.differentiableAt
  have hg : DifferentiableAt ℝ OpenPartialHomeomorph.univUnitBall.symm (squeeze a) :=
    ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (norm_squeeze_lt a)))).differentiableAt one_ne_zero
  have h := fderiv_comp a hg hs
  rw [show OpenPartialHomeomorph.univUnitBall.symm ∘ squeeze = id from
    funext fun x => OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ x), fderiv_id] at h
  intro u v huv
  have hu := DFunLike.congr_fun h u
  have hv := DFunLike.congr_fun h v
  simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.comp_apply] at hu hv
  rw [hu, hv, huv]

/-- The plumbed disc. -/
def squareChart (a : EuclideanSpace ℝ (Fin 2)) : ClosedBall 2 :=
  ClosedBall.mk (squeeze a) (norm_squeeze_lt a).le

theorem isOpenEmbedding_squareChart : Topology.IsOpenEmbedding squareChart := by
  have hv : Topology.IsOpenEmbedding squeeze :=
    OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl
  have hc : Continuous squareChart :=
    ClosedBall.isEmbedding_val.continuous_iff.2 hv.continuous
  refine ⟨Topology.IsEmbedding.of_comp hc ClosedBall.continuous_val hv.isEmbedding, ?_⟩
  rw [show range squareChart = ClosedBall.val ⁻¹' range squeeze from ext fun x =>
    ⟨fun ⟨a, ha⟩ => ⟨a, ha ▸ rfl⟩, fun ⟨a, ha⟩ => ⟨a, ClosedBall.ext ha⟩⟩]
  exact hv.isOpen_range.preimage ClosedBall.continuous_val

theorem contMDiff_squareChart : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ squareChart :=
  ClosedBall.contMDiff_mk (m := ⊤)
    (OpenPartialHomeomorph.contDiff_univUnitBall (n := ⊤)).contMDiff _

theorem injective_mfderiv_squareChart (a : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) squareChart a) :=
  ClosedBall.injective_mfderiv_mk
    (OpenPartialHomeomorph.contDiff_univUnitBall (n := ⊤)).contMDiff _ a
    (by rw [mfderiv_eq_fderiv]; exact injective_fderiv_squeeze a)

/-- The tubes of the two coordinate discs of the plane times the plane. -/
def squareTube : Bool → ClosedBall 2 × EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | false, p => (p.1.val, squeeze p.2)
  | true, p => (squeeze p.2, p.1.val)

/-- Example: the plumbing of two coordinate discs in four-space, with one plumbed square. -/
def squarePlumbing : Plumbing squareTube where
  count := 1
  sheet _ b := b
  chart _ _ := squareChart
  isOpenEmbedding_chart _ _ := isOpenEmbedding_squareChart
  contMDiff_chart _ _ := contMDiff_squareChart
  injective_mfderiv_chart _ _ := injective_mfderiv_squareChart
  disjoint_chart p q hpq := by
    have hb : p.2 ≠ q.2 := fun h => hpq (Prod.ext (Subsingleton.elim _ _) h)
    refine disjoint_left.2 ?_
    rintro _ ⟨a, -, rfl⟩ ⟨a', -, h⟩
    exact hb (congrArg Sigma.fst h).symm
  tube_eq _ _ _ _ _ := rfl
  eq_or_plumbed := by
    rintro ⟨b, s, a⟩ ⟨b', s', a'⟩ ha ha' h
    cases b <;> cases b' <;> obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h <;>
      simp only [squareTube] at h1 h2
    · exact Or.inl (by rw [ClosedBall.ext h1, injective_squeeze h2])
    · exact Or.inr ⟨0, false, a', ha', a, ha,
        by rw [show s = squareChart a' from ClosedBall.ext h1],
        by rw [show s' = squareChart a from ClosedBall.ext h2.symm]; rfl⟩
    · exact Or.inr ⟨0, true, a', ha', a, ha,
        by rw [show s = squareChart a' from ClosedBall.ext h2],
        by rw [show s' = squareChart a from ClosedBall.ext h1.symm]; rfl⟩
    · exact Or.inl (by rw [ClosedBall.ext h2, injective_squeeze h1])

end TopologicalFour.FramedPieceSanity

end
