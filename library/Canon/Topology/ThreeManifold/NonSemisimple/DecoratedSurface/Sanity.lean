import Canon.Topology.ThreeManifold.NonSemisimple.DecoratedSurface
import Canon.Lemmas.Manifold.TangentOrientationHalfLine
import Canon.Lemmas.Manifold.TangentOrientationHalfPlane

/-!
# Tests for the boundary orientation convention and the signs of the ends of an edge
-/

noncomputable section

open Module Manifold
open scoped Manifold ContDiff

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

private theorem orientation_reindex_of_sign {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : Basis (Fin k) ℝ V) (τ : Equiv.Perm (Fin k)) :
    ((c.reindex τ).orientation = c.orientation ↔ 0 < ((Equiv.Perm.sign τ : ℤ) : ℝ)) := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.coe_reindex, c.det.map_perm,
    Basis.det_self, Equiv.Perm.sign_symm, Units.smul_def, zsmul_eq_mul, mul_one]

private theorem orientation_eq_neg_iff {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis (Fin k) ℝ V) (x : Orientation ℝ V (Fin k)) :
    b.orientation = -x ↔ b.orientation ≠ x := by
  have := Module.Finite.of_basis b
  exact ⟨fun h1 h2 => Module.Ray.ne_neg_self x (h2.symm.trans h1),
    (Orientation.eq_or_eq_neg _ _ (Module.finrank_eq_card_basis b).symm).resolve_left⟩

/-- The boundary line of the half-plane is immersed in the boundary. -/
theorem TangentOrientation.HalfPlane.isImmersedBoundary_incl (y : HalfPlane.Line) :
    (𝓑 1).IsBoundaryPoint (HalfPlane.incl y) ∧
      MDifferentiableAt (𝓡 1) (𝓑 1) HalfPlane.incl y ∧
      Function.Injective (mfderiv (𝓡 1) (𝓑 1) HalfPlane.incl y) := by
  refine ⟨?_, mdifferentiableAt_id.prodMk mdifferentiableAt_const, ?_⟩
  · show HalfPlane.incl y ∈ (𝓑 1).boundary HalfPlane.Plane
    rw [ModelWithCorners.boundary_of_boundaryless_left]
    refine ⟨Set.mem_univ _, ?_⟩
    rw [ModelWithCorners.boundary, Set.mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
      frontier_range_modelWithCornersEuclideanHalfSpace]
    exact rfl
  · intro v w h
    have h' := (HalfPlane.mfderiv_incl y v).symm.trans (h.trans (HalfPlane.mfderiv_incl y w))
    exact congrArg Prod.fst h'

/-- The vertex of the half-line is immersed in the boundary. -/
theorem TangentOrientation.HalfLine.isImmersedBoundary_incl (y : HalfLine.Point) :
    (𝓑 0).IsBoundaryPoint (HalfLine.incl y) ∧
      MDifferentiableAt (𝓡 0) (𝓑 0) HalfLine.incl y ∧
      Function.Injective (mfderiv (𝓡 0) (𝓑 0) HalfLine.incl y) := by
  refine ⟨?_, mdifferentiableAt_id.prodMk mdifferentiableAt_const, ?_⟩
  · show HalfLine.incl y ∈ (𝓑 0).boundary HalfLine.Ray
    rw [ModelWithCorners.boundary_of_boundaryless_left]
    refine ⟨Set.mem_univ _, ?_⟩
    rw [ModelWithCorners.boundary, Set.mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
      frontier_range_modelWithCornersEuclideanHalfSpace]
    exact rfl
  · have : Subsingleton (TangentSpace (𝓡 0) y) :=
      inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
    exact Function.injective_of_subsingleton _

/-- The differential of a map into the boundary takes values in the vectors of height `0`. -/
private theorem height_mfderiv_eq_zero {n : ℕ} {W Y : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] {ι : Y → W} {y : Y}
    (hd : MDifferentiableAt (𝓡 n) (𝓑 n) ι y) (hb : (𝓑 n).IsBoundaryPoint (ι y))
    (v : TangentSpace (𝓡 n) y) :
    WithLp.ofLp (Prod.snd (show EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) from
      mfderiv (𝓡 n) (𝓑 n) ι y v)) 0 = 0 := by
  set u := extChartAt (𝓡 n) y y
  set F := writtenInExtChartAt (𝓡 n) (𝓑 n) y ι with hF
  have hu : Set.range (𝓡 n) ∈ nhds u := by rw [(𝓡 n).range_eq_univ]; exact Filter.univ_mem
  have hdF : DifferentiableAt ℝ F u :=
    ((mdifferentiableAt_iff _ _).1 hd).2.differentiableAt hu
  let ℓ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)
  have hr : ∀ z, 0 ≤ ℓ (F z) := fun z => by
    have : F z ∈ Set.range (𝓑 n) := by
      simp only [hF, writtenInExtChartAt, Function.comp_apply, extChartAt,
        OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
        ModelWithCorners.toPartialEquiv_coe, OpenPartialHomeomorph.toFun_eq_coe]
      exact Set.mem_range_self _
    rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace] at this
    exact this.2
  have h0 : ℓ (F u) = 0 := by
    have hv : F u = extChartAt (𝓑 n) (ι y) (ι y) := by
      simp only [hF, writtenInExtChartAt, Function.comp_apply, u, extChartAt_to_inv]
    rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.range_prod, frontier_prod_eq,
      (𝓡 n).range_eq_univ, frontier_univ, Set.empty_prod, Set.union_empty,
      frontier_range_modelWithCornersEuclideanHalfSpace] at hb
    rw [hv]
    exact hb.2.symm
  have hmin : IsLocalMin (fun z => ℓ (F z)) u :=
    Filter.Eventually.of_forall fun z => h0.le.trans (hr z)
  have h1 := hmin.fderiv_eq_zero
  rw [fderiv_fun_comp _ ℓ.differentiableAt hdF, ContinuousLinearMap.fderiv] at h1
  rw [hd.mfderiv, fderivWithin_of_mem_nhds hu]
  exact DFunLike.congr_fun h1 v

/-- In a 3-manifold the rule with the outward vector first agrees with the rule with the
outward vector last (`(ν, e₁, e₂)` and `(e₁, e₂, ν)` differ by a 3-cycle). -/
theorem TangentOrientation.isBoundaryOrientationOutwardFirst_iff_three {W Y : Type*}
    [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (𝓑 2) 1 W] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    (o : TangentOrientation (𝓑 2) W (2 + 1)) (ι : Y → W)
    (s : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 2) y) (Fin 2)) :
    o.IsBoundaryOrientationOutwardFirst ι s ↔
      (∀ y, (𝓑 2).IsBoundaryPoint (ι y) ∧ MDifferentiableAt (𝓡 2) (𝓑 2) ι y ∧
        Function.Injective (mfderiv (𝓡 2) (𝓑 2) ι y)) ∧ o.IsBoundaryOrientation ι s := by
  have hs : 0 < ((Equiv.Perm.sign (finRotate (2 + 1)) : ℤ) : ℝ) := by
    rw [sign_finRotate]; norm_num
  have hs' : 0 < ((Equiv.Perm.sign (finRotate (2 + 1)).symm : ℤ) : ℝ) := by
    rw [Equiv.Perm.sign_symm]; exact hs
  refine and_congr_right fun _ => ?_
  constructor
  · intro h y c e hc hn
    have key := h y (c.reindex (finRotate (2 + 1))) e
      (fun i => by rw [Basis.reindex_apply, ← hc]; congr 1; fin_cases i <;> decide)
      (by rwa [Basis.reindex_apply, show (finRotate (2 + 1)).symm 0 = Fin.last 2 by decide])
    rwa [(orientation_reindex_of_sign c _).2 hs] at key
  · intro h y c e hc hn
    have key := h y (c.reindex (finRotate (2 + 1)).symm) e
      (fun i => by rw [Basis.reindex_apply, ← hc]; congr 1; fin_cases i <;> decide)
      (by rwa [Basis.reindex_apply, show (finRotate (2 + 1)).symm.symm (Fin.last 2) = 0 by decide])
    rwa [(orientation_reindex_of_sign c _).2 hs'] at key

/-- For surfaces, whose boundary has dimension 1, the rule with the outward vector first gives
the opposite of the rule with the outward vector last (`(ν, e)` and `(e, ν)` differ by a
transposition). -/
theorem TangentOrientation.isBoundaryOrientationOutwardFirst_iff_two {W Y : Type*}
    [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) W]
    [IsManifold (𝓑 1) 1 W] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y]
    (o : TangentOrientation (𝓑 1) W (1 + 1)) (ι : Y → W)
    (s : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 1) y) (Fin 1)) :
    o.IsBoundaryOrientationOutwardFirst ι s ↔
      (∀ y, (𝓑 1).IsBoundaryPoint (ι y) ∧ MDifferentiableAt (𝓡 1) (𝓑 1) ι y ∧
        Function.Injective (mfderiv (𝓡 1) (𝓑 1) ι y)) ∧
        o.IsBoundaryOrientation ι fun y => -s y := by
  have hne : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (c : Basis (Fin (1 + 1)) ℝ V)
      (τ : Equiv.Perm (Fin (1 + 1))), Equiv.Perm.sign τ = -1 →
      ∀ x, ((c.reindex τ).orientation = x ↔ c.orientation ≠ x) := fun c τ hτ x => by
    have h4 : (c.reindex τ).orientation ≠ c.orientation := fun h => by
      have := (orientation_reindex_of_sign c τ).1 h
      rw [hτ] at this; norm_num at this
    have h1 := orientation_eq_neg_iff c x
    have h1' := orientation_eq_neg_iff (c.reindex τ) x
    exact ⟨fun hB hA => h4 (hB.trans hA.symm),
      fun hA => by_contra fun hB => h4 ((h1'.2 hB).trans (h1.2 hA).symm)⟩
  have hs : Equiv.Perm.sign (finRotate (1 + 1)) = -1 := by rw [sign_finRotate]; rfl
  refine and_congr_right fun _ => ?_
  constructor
  · intro h y c e hc hn
    have key := h y (c.reindex (finRotate (1 + 1))) e
      (fun i => by rw [Basis.reindex_apply, ← hc]; congr 1; fin_cases i; decide)
      (by rwa [Basis.reindex_apply, show (finRotate (1 + 1)).symm 0 = Fin.last 1 by decide])
    rw [hne c _ hs] at key
    have h2 := orientation_eq_neg_iff e (s y)
    show _ ↔ e.orientation = -s y
    tauto
  · intro h y c e hc hn
    have key := h y (c.reindex (finRotate (1 + 1)).symm) e
      (fun i => by rw [Basis.reindex_apply, ← hc]; congr 1; fin_cases i; decide)
      (by rwa [Basis.reindex_apply, show (finRotate (1 + 1)).symm.symm (Fin.last 1) = 0 by decide])
    rw [hne c _ (by rw [Equiv.Perm.sign_symm, hs])] at key
    beta_reduce at key
    have h2 := orientation_eq_neg_iff e (s y)
    tauto

/-- The vertex at the start of an edge (edge outgoing) is positive. -/
theorem ColoredRibbonGraph.endSign_false : ColoredRibbonGraph.endSign false = 1 := by
  rfl

/-- Reversing the direction of an edge swaps the signs of its ends. -/
theorem ColoredRibbonGraph.endSign_not (b : Bool) :
    ColoredRibbonGraph.endSign (!b) = -ColoredRibbonGraph.endSign b := by
  cases b <;> simp [ColoredRibbonGraph.endSign]

/-- The boundary line of the closed half-plane `ℝ × [0, ∞)`, oriented by `(∂/∂x, ∂/∂t)`, gets
the orientation `∂/∂x` when the outward vector comes first: `(-∂/∂t, ∂/∂x)` is a positive
frame, and the half-plane lies to the left of its boundary. -/
theorem TangentOrientation.HalfPlane.isBoundaryOrientationOutwardFirst_incl :
    HalfPlane.orientation.IsBoundaryOrientationOutwardFirst HalfPlane.incl
      fun _ => HalfPlane.lineOrientation :=
  ⟨isImmersedBoundary_incl, fun y c e hc hn =>
    HalfPlane.orientation_eq_iff_of_outward_first y c e hc hn⟩

/-- The orientation `-∂/∂x` of the boundary line of the half-plane is not the one which the
outward vector first gives. -/
theorem TangentOrientation.HalfPlane.not_isBoundaryOrientationOutwardFirst_neg :
    ¬HalfPlane.orientation.IsBoundaryOrientationOutwardFirst HalfPlane.incl
      fun _ => -HalfPlane.lineOrientation := by
  intro h
  obtain ⟨c, e, hc, hn, he⟩ := HalfPlane.exists_outward_first 0
  have h1 := (HalfPlane.orientation_eq_iff_of_outward_first 0 c e hc hn).2 he
  exact HalfPlane.lineOrientation_ne_neg (he.symm.trans ((h.2 0 c e hc hn).1 h1))

/-- On the half-plane the rule with the outward vector last gives the orientation `-∂/∂x` of
the boundary line, the opposite of the one given by the outward vector first. -/
theorem TangentOrientation.HalfPlane.isBoundaryOrientation_neg :
    HalfPlane.orientation.IsBoundaryOrientation HalfPlane.incl
      fun _ => -HalfPlane.lineOrientation :=
  ((TangentOrientation.isBoundaryOrientationOutwardFirst_iff_two _ _ _).1
    TangentOrientation.HalfPlane.isBoundaryOrientationOutwardFirst_incl).2

/-- The boundary orientation is determined wherever a frame with the outward vector first
exists: two families of orientations which both satisfy the rule agree at such a point. -/
theorem TangentOrientation.IsBoundaryOrientationOutwardFirst.eq_of_frame {n : ℕ} {W Y : Type*}
    [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [IsManifold (𝓑 n) 1 W] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    {o : TangentOrientation (𝓑 n) W (n + 1)} {ι : Y → W}
    {s s' : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)}
    (h : o.IsBoundaryOrientationOutwardFirst ι s) (h' : o.IsBoundaryOrientationOutwardFirst ι s')
    (y : Y) (c : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) (ι y)))
    (e : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y))
    (hc : ∀ i, c i.succ = mfderiv (𝓡 n) (𝓑 n) ι y (e i))
    (hn : WithLp.ofLp (Prod.snd (c 0)) 0 < 0) : s y = s' y := by
  have h1 := h.2 y c e hc hn
  have h2 := h'.2 y c e hc hn
  have h3 := orientation_eq_neg_iff e (s y)
  have h4 := orientation_eq_neg_iff e (s' y)
  by_cases he : e.orientation = s y
  · exact he.symm.trans (h2.1 (h1.2 he))
  · have he' : e.orientation ≠ s' y := fun h5 => he (h1.1 (h2.2 h5))
    exact neg_injective ((h3.2 he).symm.trans (h4.2 he'))

/-- Reversing the orientation of `W` reverses the boundary orientation. -/
theorem TangentOrientation.isBoundaryOrientationOutwardFirst_neg_iff {n : ℕ} {W Y : Type*}
    [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [IsManifold (𝓑 n) 1 W] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    (o : TangentOrientation (𝓑 n) W (n + 1)) (ι : Y → W)
    (s : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)) :
    o.neg.IsBoundaryOrientationOutwardFirst ι s ↔
      o.IsBoundaryOrientationOutwardFirst ι fun y => -s y := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h y c e hc hn
    have h1 := h y c e hc hn
    have h3 := orientation_eq_neg_iff c (o.toFun (ι y))
    have h4 := orientation_eq_neg_iff e (s y)
    have h5 : c.orientation = -o.toFun (ι y) ↔ e.orientation = s y := h1
    tauto
  · intro h y c e hc hn
    have h1 := h y c e hc hn
    have h3 := orientation_eq_neg_iff c (o.toFun (ι y))
    have h4 := orientation_eq_neg_iff e (s y)
    show c.orientation = -o.toFun (ι y) ↔ e.orientation = s y
    have h5 : c.orientation = o.toFun (ι y) ↔ e.orientation = -s y := h1
    tauto

/-- The vertex at the end of an edge (edge incoming) is negative. -/
theorem ColoredRibbonGraph.endSign_true : ColoredRibbonGraph.endSign true = -1 := by
  rfl

/-- The signs of the two ends of an edge add up to zero. -/
theorem ColoredRibbonGraph.sum_endSign :
    ∑ b : Bool, ((ColoredRibbonGraph.endSign b : ℤˣ) : ℤ) = 0 := by
  rfl

/-- The sign of an end in terms of the direction of the edge.  The edge is directed by the
increasing parameter `t ∈ [0, 1]`, and its end `b` is at the parameter `0` for `b = false` and
`1` for `b = true`.  Moving from the end by `s ∈ [0, 1]` in the direction of the edge
multiplied by `endSign b` one stays on the edge: the sign is `+` exactly at the end where the
direction of the edge points away from the vertex, into the edge. -/
theorem ColoredRibbonGraph.endSign_mul_mem_Icc (b : Bool) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (if b then (1 : ℝ) else 0) + ((ColoredRibbonGraph.endSign b : ℤˣ) : ℤ) * s ∈
      Set.Icc (0 : ℝ) 1 := by
  cases b
  · simpa [ColoredRibbonGraph.endSign] using And.intro h0 h1
  · simp only [ColoredRibbonGraph.endSign, if_true, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul, Set.mem_Icc]
    constructor <;> linarith

/-- With the opposite sign one leaves the edge at once: at the start of the edge the direction
opposite to the edge does not point into it. -/
theorem ColoredRibbonGraph.neg_endSign_mul_notMem_Icc :
    (if false then (1 : ℝ) else 0) - ((ColoredRibbonGraph.endSign false : ℤˣ) : ℤ) * 1 ∉
      Set.Icc (0 : ℝ) 1 := by
  simp [ColoredRibbonGraph.endSign]

/-- The two halves of the convention compared on the half-line `[0, ∞)`, a directed edge with
the vertex `0`.  For `b = false` the vertex is the start of the edge, which is directed away
from it; for `b = true` the vertex is the end of the edge, which is directed towards it.  By the
rule of the outward vector first the vertex is a positive point exactly when the edge arrives
at it; `endSign b` is the opposite sign. -/
theorem ColoredRibbonGraph.endSign_opposite_outwardFirst (b : Bool) :
    (TangentOrientation.HalfLine.orientation b).IsBoundaryOrientationOutwardFirst
      TangentOrientation.HalfLine.incl
      fun _ => if ColoredRibbonGraph.endSign b = 1 then -positiveOrientation
        else positiveOrientation := by
  refine ⟨TangentOrientation.HalfLine.isImmersedBoundary_incl, fun y c e _ hn => ?_⟩
  have h1 := TangentOrientation.HalfLine.orientation_eq_iff_of_outward b y c hn
  have h2 : e.orientation = positiveOrientation := Basis.orientation_isEmpty e
  rw [h1, h2]
  cases b
  · exact iff_of_false (by simp) (Module.Ray.ne_neg_self _)
  · exact iff_of_true rfl rfl


/-- At every point some frame of `W` consists of an outward vector and the image of a given
frame of `Y`. -/
theorem TangentOrientation.IsBoundaryOrientationOutwardFirst.exists_frame {n : ℕ} {W Y : Type*}
    [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [IsManifold (𝓑 n) 1 W] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    {o : TangentOrientation (𝓑 n) W (n + 1)} {ι : Y → W}
    {s : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)}
    (h : o.IsBoundaryOrientationOutwardFirst ι s) (y : Y)
    (e : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y)) :
    ∃ c : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓑 n) (ι y)),
      (∀ i, c i.succ = mfderiv (𝓡 n) (𝓑 n) ι y (e i)) ∧
        WithLp.ofLp (Prod.snd (c 0)) 0 < 0 := by
  obtain ⟨hb, hd, hinj⟩ := h.1 y
  let E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)
  let D : Fin n → E := fun i => mfderiv (𝓡 n) (𝓑 n) ι y (e i)
  let ν : E := (0, EuclideanSpace.single 0 (-1))
  let L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := LinearMap.snd ℝ _ _
  have hli : LinearIndependent ℝ (Fin.cons ν D : Fin (n + 1) → E) := by
    refine linearIndependent_finCons.2 ⟨e.linearIndependent.map'
      (mfderiv (𝓡 n) (𝓑 n) ι y).toLinearMap (LinearMap.ker_eq_bot.2 hinj), fun hmem => ?_⟩
    have h0 : ∀ x ∈ Submodule.span ℝ (Set.range D), (L x).ofLp 0 = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact height_mfderiv_eq_zero hd hb (e i)
      | zero => rfl
      | add a b _ _ ha hb => rw [map_add, WithLp.ofLp_add, Pi.add_apply, ha, hb, add_zero]
      | smul r a _ ha => rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, ha, smul_zero]
    have := h0 ν hmem
    change (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) 0 = 0 at this
    simp at this
  let c := basisOfLinearIndependentOfCardEqFinrank hli (by
    simp [E, Module.finrank_prod])
  refine ⟨c, fun i => ?_, ?_⟩
  · show (c : Basis (Fin (n + 1)) ℝ E) i.succ = D i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact Fin.cons_succ ..
  · show WithLp.ofLp (Prod.snd ((c : Basis (Fin (n + 1)) ℝ E) 0)) 0 < 0
    simp [c, ν]

/-- Along an immersion in the boundary the boundary orientation is unique. -/
theorem TangentOrientation.IsBoundaryOrientationOutwardFirst.unique {n : ℕ} {W Y : Type*}
    [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [IsManifold (𝓑 n) 1 W] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    {o : TangentOrientation (𝓑 n) W (n + 1)} {ι : Y → W}
    {s s' : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)}
    (h : o.IsBoundaryOrientationOutwardFirst ι s) (h' : o.IsBoundaryOrientationOutwardFirst ι s') :
    s = s' := by
  funext y
  let e : Basis (Fin n) ℝ (TangentSpace (𝓡 n) y) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  obtain ⟨c, hc, hn⟩ := h.exists_frame y e
  exact h.eq_of_frame h' y c e hc hn

/-- A constant map of a line into the half-plane, even to a point of the boundary, does not
immerse it in the boundary, so it carries no boundary orientation. -/
theorem TangentOrientation.HalfPlane.not_isBoundaryOrientationOutwardFirst_const
    (p : HalfPlane.Plane) (s : ∀ y : HalfPlane.Line, Orientation ℝ (TangentSpace (𝓡 1) y) (Fin 1)) :
    ¬HalfPlane.orientation.IsBoundaryOrientationOutwardFirst (fun _ : HalfPlane.Line => p) s := by
  intro h
  have hinj := (h.1 0).2.2
  rw [mfderiv_const] at hinj
  have h01 := hinj (a₁ := (EuclideanSpace.single 0 1 : HalfPlane.Line)) (a₂ := (0 : HalfPlane.Line))
    rfl
  simpa using congrArg (fun v : HalfPlane.Line => v 0) h01

end
