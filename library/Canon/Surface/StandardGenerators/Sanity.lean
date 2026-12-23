/-
Tests for standard generators of surface groups.
-/
import Canon.Surface.StandardGenerators
import Canon.Surface.StandardGenerators.Witnesses.UnitCircle
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Goldman.Parabolic.FundamentalCycle
import Canon.Lemmas.Goldman.Parabolic.TorusCycle
import Canon.Manifold.Models.ClosedBallFrame
import Canon.Manifold.Models.ClosedBallOutward
import Canon.Manifold.Models.ClosedBallRoundCircle
import Canon.Manifold.Models.ClosedBallSignature
import Canon.Lemmas.Manifold.FundamentalCycleRigid
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.OutwardMinimum
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.PuncturedComplement
import Canon.Lemmas.Surface.StandardGenerators.BoundedSigns
import Canon.Lemmas.Surface.StandardGenerators.TorusCircles
import Canon.SU2Rep.SymplecticVolume
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Canon.Lemmas.Manifold.OrientedBoundary

/-!
# Tests for standard generators

The anticlockwise unit circle is a positive boundary circle of the disc and the clockwise one is
not; in every plane domain inside the disc, a positive boundary circle on the unit circle runs
anticlockwise. The direction is that of the oriented boundary, and the circle is run through once.
With the anticlockwise circle the disc has the standard system of genus `0` with one boundary loop,
which goes out along a radius; it has none without boundary loops and none with a handle.

The relation of a standard system is the only one; for a closed surface the generators are standard
generators of a surface group. The generators of a handle are simple closed curves that meet in a
single point. A closed surface with a system is compact, through its fundamental cycle. The
coordinate circles of the torus are a standard system of genus `1`; on any closed surface of
positive genus a system is none for the opposite orientation, nor with the `aᵢ` and `bᵢ` exchanged.
Surfaces of every genus with boundary have systems, in which a single boundary loop is the inverse
of the product of the commutators and not that product.
-/

namespace Surface.StandardGeneratorsSanity

open Manifold Module
open scoped Manifold ContDiff commutatorElement RealInnerProductSpace

noncomputable section

/-- The anticlockwise unit circle is a positive boundary circle of the disc. -/
theorem isPositiveBoundaryCircle_unitCircle :
    IsPositiveBoundaryCircle (ClosedBall.orientation 2) unitCircle :=
  unitCircle_spec

/-- The boundary of the disc is run through anticlockwise: the curve with the coordinates
`(cos 2πt, sin 2πt)` is a positive boundary circle. -/
theorem exists_isPositiveBoundaryCircle_disc :
    ∃ γ : ℝ → Manifold.ClosedBall 2,
      (∀ t, (γ t).val 0 = Real.cos (2 * Real.pi * t) ∧ (γ t).val 1 = Real.sin (2 * Real.pi * t)) ∧
        IsPositiveBoundaryCircle (ClosedBall.orientation 2) γ :=
  ⟨unitCircle, circlePoint_apply, isPositiveBoundaryCircle_unitCircle⟩

/-- The clockwise unit circle is not a positive boundary circle of the disc. -/
theorem not_isPositiveBoundaryCircle_neg :
    ¬ IsPositiveBoundaryCircle (ClosedBall.orientation 2) (fun t => unitCircle (-t)) := by
  rintro ⟨-, -, -, -, -, h⟩
  obtain ⟨e, h0, h1, he⟩ := h 0
  rw [ClosedBall.orientation_eq_iff_det_pos, det_two] at he
  have hp : unitCircle (-0) = unitCircle 0 := by rw [neg_zero]
  have hn : ‖(unitCircle (-0 : ℝ)).val‖ = 1 := norm_circlePoint _
  rw [ClosedBall.isOutwardPointing_iff_inner_pos hn] at h0
  have hv : mvfderiv (𝓡∂ 2) (ClosedBall.val : Manifold.ClosedBall 2 → EuclideanSpace ℝ (Fin 2))
      (unitCircle (-0 : ℝ)) (mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun t => unitCircle (-t)) 0 (1 : ℝ)) =
        -(WithLp.toLp 2 ![(0 : ℝ), 2 * Real.pi]) := by
    have hneg : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => -s) 0 (1 : ℝ) = (-1 : ℝ) := by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (fun s : ℝ => -s) 0 (1 : ℝ) = -1
      simp
    have hc := mfderiv_comp_apply (I'' := 𝓡∂ 2) (0 : ℝ) (g := unitCircle) (f := fun s : ℝ => -s)
      ((contMDiff_unitCircle _).mdifferentiableAt (by simp))
      ((contDiff_neg.contMDiff (n := ∞) _).mdifferentiableAt (by simp)) (1 : ℝ)
    rw [show (fun t => unitCircle (-t)) = unitCircle ∘ fun s : ℝ => -s from rfl, hc, hneg]
    erw [map_neg (mfderiv 𝓘(ℝ) (𝓡∂ 2) unitCircle (-0 : ℝ)) (1 : ℝ)]
    rw [map_neg]
    erw [mvfderiv_velocity]
    simp
  have e0 : (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) 0 = ⟨0, by simp⟩ :=
    rfl
  have e1 : (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) 1 = ⟨1, by simp⟩ :=
    rfl
  rw [e0, e1, h1, hv] at he
  simp [PiLp.inner_apply, Fin.sum_univ_two, unitCircle, (circlePoint_apply _).1,
    (circlePoint_apply _).2] at h0 he
  nlinarith [Real.pi_pos]

/-- The positive bases of a plane domain are those whose images in the plane have positive
determinant. -/
theorem orientation_eq_iff_det_pos {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {ι : S → EuclideanSpace ℝ (Fin 2)} {x : S}
    (h : o.PreservesAt (Orientation.euclidean 2) ι x)
    (e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) x)) :
    e.orientation = o.toFun x ↔
      0 < mvfderiv (𝓡∂ 2) ι x (e ⟨0, by simp⟩) 0 * mvfderiv (𝓡∂ 2) ι x (e ⟨1, by simp⟩) 1 -
        mvfderiv (𝓡∂ 2) ι x (e ⟨1, by simp⟩) 0 * mvfderiv (𝓡∂ 2) ι x (e ⟨0, by simp⟩) 1 := by
  obtain ⟨A, hA, ho⟩ := h
  let A' : TangentSpace (𝓡∂ 2) x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have hAo : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A' (o.toFun x) =
      (Orientation.euclidean 2).toFun (ι x) :=
    (Orientation.reindex_finCongr_self _ _).symm.trans ho
  have hA' : ∀ v, A' v = mvfderiv (𝓡∂ 2) ι x v := hA
  have h := orientation_eq_euclidean_iff (e.map A') (ι x)
  rw [Basis.orientation_map, ← hAo,
    (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A').injective.eq_iff] at h
  rw [h, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Basis.map_apply, hA']
  rfl

/-- In a plane domain inside the unit disc, a positive boundary circle that lies on the unit circle
runs anticlockwise. -/
theorem angular_velocity_pos {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (ι : S → EuclideanSpace ℝ (Fin 2))
    (hι : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ ι) (ho : o.Preserves (Orientation.euclidean 2) ι)
    (h1 : ∀ x, ‖ι x‖ ≤ 1) (γ : ℝ → S) (hγ : IsPositiveBoundaryCircle o γ)
    (hn : ∀ t, ‖ι (γ t)‖ = 1) (t : ℝ) :
    0 < ι (γ t) 0 * deriv (fun s => ι (γ s)) t 1 - ι (γ t) 1 * deriv (fun s => ι (γ s)) t 0 := by
  obtain ⟨e, he0, he1, he⟩ := hγ.2.2.2.2.2 t
  rw [orientation_eq_iff_det_pos (ho _), he1] at he
  have hd : MDifferentiableAt (𝓡∂ 2) (𝓡 2) ι (γ t) := (hι _).mdifferentiableAt (by simp)
  have hv : mvfderiv (𝓡∂ 2) ι (γ t) (mfderiv 𝓘(ℝ) (𝓡∂ 2) γ t (1 : ℝ)) =
      deriv (fun s => ι (γ s)) t := by
    have hc := mfderiv_comp_apply (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) t hd
      ((hγ.1 t).mdifferentiableAt (by simp)) (1 : ℝ)
    refine Eq.trans (hc.symm : _) ?_
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := fun s => ι (γ s)) (x := t)
  rw [hv] at he
  have hnorm : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := fun u => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  -- the first vector of the basis does not point inside
  have ha : 0 ≤ ι (γ t) 0 * mvfderiv (𝓡∂ 2) ι (γ t) (e ⟨0, by simp⟩) 0 +
      ι (γ t) 1 * mvfderiv (𝓡∂ 2) ι (γ t) (e ⟨0, by simp⟩) 1 := by
    have hq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => -‖u‖ ^ 2)
        (-(2 • innerSL ℝ (ι (γ t)))) (ι (γ t)) := (hasStrictFDerivAt_norm_sq _).hasFDerivAt.neg
    have h := he0.mfderiv_nonpos (f := fun x => -‖ι x‖ ^ 2)
      (hq.differentiableAt.mdifferentiableAt.comp _ hd) fun x => by
        simp only [hn t]
        nlinarith [h1 x, norm_nonneg (ι x)]
    have hc := mfderiv_comp_apply (γ t) hq.differentiableAt.mdifferentiableAt hd (e ⟨0, by simp⟩)
    have h' : -(2 * ⟪ι (γ t), mvfderiv (𝓡∂ 2) ι (γ t) (e ⟨0, by simp⟩)⟫) ≤ 0 := by
      have hw : ∀ w : EuclideanSpace ℝ (Fin 2),
          fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) => -‖u‖ ^ 2) (ι (γ t)) w =
            -(2 * ⟪ι (γ t), w⟫) := fun w => by
        rw [hq.fderiv]
        simp
      rw [mfderiv_eq_fderiv] at hc
      exact le_of_eq_of_le ((hw _).symm.trans hc.symm) h
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at h'
    linarith
  -- the velocity is tangent to the circle
  have hb : ι (γ t) 0 * deriv (fun s => ι (γ s)) t 0 + ι (γ t) 1 * deriv (fun s => ι (γ s)) t 1 =
      0 := by
    have hf : HasDerivAt (fun s => ι (γ s)) (deriv (fun s => ι (γ s)) t) t :=
      ((((hι.comp hγ.1).contDiff).differentiable (by simp)) t).hasDerivAt
    have h := hf.norm_sq
    simp only [hn, one_pow] at h
    have h0 := h.unique (hasDerivAt_const t (1 : ℝ))
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at h0
    linarith
  have hc : ι (γ t) 0 ^ 2 + ι (γ t) 1 ^ 2 = 1 := by rw [← hnorm, hn, one_pow]
  by_contra hneg
  refine absurd he (not_lt.2 ?_)
  have key := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) ha
  refine le_of_eq_of_le ?_ key
  linear_combination
    (-(mvfderiv (𝓡∂ 2) ι (γ t) (e ⟨0, by simp⟩) 0 * deriv (fun s => ι (γ s)) t 1 -
      deriv (fun s => ι (γ s)) t 0 * mvfderiv (𝓡∂ 2) ι (γ t) (e ⟨0, by simp⟩) 1)) * hc -
    (ι (γ t) 0 * mvfderiv (𝓡∂ 2) ι (γ t) (e ⟨0, by simp⟩) 1 -
      ι (γ t) 1 * mvfderiv (𝓡∂ 2) ι (γ t) (e ⟨0, by simp⟩) 0) * hb

/-- A positive boundary circle runs once round its circle: the curve run twice as fast is none. -/
theorem not_isPositiveBoundaryCircle_twice {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (γ : ℝ → S) (h : IsPositiveBoundaryCircle o γ) :
    ¬ IsPositiveBoundaryCircle o fun t => γ (2 * t) := fun h' => by
  have h2 := h'.2.2.1 (x₁ := 0) ⟨le_rfl, one_pos⟩ (x₂ := 1 / 2) ⟨by norm_num, by norm_num⟩
    (by simpa using (h.2.1 0).symm)
  norm_num at h2

/-- If a circle is the oriented boundary of a surface, then a curve that runs once round it in its
direction is a positive boundary circle. -/
theorem isPositiveBoundaryCircle_of_isBoundary {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {Γ : Type} [TopologicalSpace Γ]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Γ] [IsManifold (𝓡 1) 1 Γ]
    {oΓ : Manifold.Orientation (𝓡 1) Γ} {j : Γ → S} {c : ℝ → Γ} (h : oΓ.IsBoundary j o)
    (hj : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ j) (hc : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ c)
    (hp : Function.Periodic c 1) (hi : Set.InjOn c (Set.Ico 0 1)) (hs : Function.Surjective c)
    (ho : ∀ t, ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
        (TangentSpace (𝓡 1) (c t)),
      b ⟨0, by simp⟩ = mfderiv 𝓘(ℝ) (𝓡 1) c t (1 : ℝ) ∧ b.orientation = oΓ.toFun (c t)) :
    IsPositiveBoundaryCircle o (j ∘ c) := by
  obtain ⟨-, hemb, hrange, hinj, hdim, hor⟩ := h
  have hr : Set.range (j ∘ c) = (𝓡∂ 2).boundary S := by rw [hs.range_comp, hrange]
  refine ⟨hj.comp hc, fun t => congrArg j (hp t), fun s hs t ht e => hi hs ht (hemb.injective e),
    hr ▸ Set.mem_range_self 0, ?_, fun t => ?_⟩
  · rw [← hr]
    exact ((isPreconnected_range (hj.comp hc).continuous).connectedComponentIn
      (Set.mem_range_self 0)).symm
  · obtain ⟨b, hb, hbo⟩ := ho t
    have hbd : (𝓡∂ 2).IsBoundaryPoint (j (c t)) := (hr ▸ Set.mem_range_self t :)
    obtain ⟨e, he, hei⟩ := exists_basis_isOutwardPointing (hj.mdifferentiableAt (by simp))
      BoundarylessManifold.isInteriorPoint hbd (hinj _) hdim b
    refine ⟨e, he, (hei ⟨0, by simp⟩).trans ?_, (hor _ b e he hei).1 hbo⟩
    rw [hb]
    exact (mfderiv_comp_apply t (hj.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
      (1 : ℝ)).symm

/-- A positive boundary circle is compact, so a boundary line carries none. -/
theorem isCompact_range_of_isPositiveBoundaryCircle :
    ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (γ : ℝ → S),
      IsPositiveBoundaryCircle o γ → IsCompact (Set.range γ) := by
  intro S _ _ _ o γ h
  rw [← h.2.1.image_Icc one_pos 0]
  exact isCompact_Icc.image h.1.continuous

/-- The disc has the standard system of genus `0` with one boundary loop, which goes out along a
radius. -/
theorem exists_isStandardGeneratorSystem_disc :
    ∃ (a b : Fin 0 → FundamentalGroup.Concat (Manifold.ClosedBall 2) (unitCircle 0))
      (c : Fin 1 → FundamentalGroup.Concat (Manifold.ClosedBall 2) (unitCircle 0)),
      IsStandardGeneratorSystem (ClosedBall.orientation 2) (unitCircle 0) a b c := by
  have := ClosedBall.contractibleSpace 2
  have : SimplyConnectedSpace (Manifold.ClosedBall 2) := inferInstance
  have hsub : Subsingleton (FundamentalGroup.Concat (Manifold.ClosedBall 2) (unitCircle 0)) :=
    inferInstance
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun _ => 1,
    ⟨isOfType_closedBall_euclidean, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    ⟨fun _ => unitCircle, fun _ => isPositiveBoundaryCircle_unitCircle,
      fun i j hij => absurd (Subsingleton.elim i j) hij, ?_, discCentre,
      PathConnectedSpace.somePath _ _, fun i => i.elim0, fun i => i.elim0, fun _ => discRadius,
      ⟨?_, ?_⟩, fun i => i.elim0, fun _ => ⟨unitLoop, fun _ => rfl, Subsingleton.elim _ _⟩⟩,
    fun h => absurd h one_ne_zero⟩
  · rw [Set.iUnion_const, range_unitCircle]
  · rintro (k | i) (l | j) s t h
    · exact isEmptyElim k
    · exact isEmptyElim k
    · exact isEmptyElim l
    refine .inl ⟨congrArg Sum.inr (Subsingleton.elim i j), Subtype.ext ?_⟩
    rw [← norm_discRadius s, ← norm_discRadius t]
    exact congrArg (fun p => ‖ClosedBall.val p‖) h
  · rintro (k | i) s h
    · exact isEmptyElim k
    rw [ClosedBall.boundary_eq] at h
    exact ⟨rfl, Subtype.ext ((norm_discRadius s).symm.trans h)⟩

/-- The disc has no standard system without boundary loops. -/
theorem not_isStandardGeneratorSystem_disc
    (a b : Fin 0 → FundamentalGroup.Concat (Manifold.ClosedBall 2) (unitCircle 0))
    (c : Fin 0 → FundamentalGroup.Concat (Manifold.ClosedBall 2) (unitCircle 0)) :
    ¬ IsStandardGeneratorSystem (ClosedBall.orientation 2) (unitCircle 0) a b c := by
  rintro ⟨-, ⟨γ, -, -, hu, -⟩, -⟩
  have h0 : unitCircle 0 ∈ (𝓡∂ 2).boundary (Manifold.ClosedBall 2) :=
    range_unitCircle ▸ Set.mem_range_self 0
  rw [← hu] at h0
  simp at h0

/-- The disc has no standard system with a handle. -/
theorem not_isStandardGeneratorSystem_handle
    (a b c : Fin 1 → FundamentalGroup.Concat (Manifold.ClosedBall 2) (unitCircle 0)) :
    ¬ IsStandardGeneratorSystem (ClosedBall.orientation 2) (unitCircle 0) a b c := fun h =>
  zero_ne_one (isOfType_closedBall_euclidean.genus_unique h.1.1)

/-- A surface with a system without boundary loops carries a fundamental cycle, so it is
compact. -/
theorem compactSpace_of_isStandardGeneratorSystem :
    ∀ {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) (g : ℕ)
      (a b : Fin g → FundamentalGroup.Concat S x) (c : Fin 0 → FundamentalGroup.Concat S x),
      IsStandardGeneratorSystem o x a b c → CompactSpace S := by
  intro S _ _ _ _ o x g a b c h
  obtain ⟨z, q, hz, -⟩ := h.2.2 rfl
  exact hz.compactSpace (d := 1)

/-- Without boundary loops the presentation is the one by standard generators. -/
theorem isPresentedBySurfaceRelation_iff {π : Type*} [Group π] {g : ℕ} (a b : Fin g → π) :
    IsPresentedBySurfaceRelation a b (fun j : Fin 0 => j.elim0) ↔
      SU2Rep.IsStandardGenerators a b := by
  let e : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin 0) ≃* FreeGroup (Fin g ⊕ Fin g) :=
    FreeGroup.freeGroupCongr (Equiv.sumEmpty _ _)
  have hl : (FreeGroup.lift (Sum.elim a b)).comp e.toMonoidHom =
      FreeGroup.lift (Sum.elim (Sum.elim a b) fun j : Fin 0 => j.elim0) :=
    FreeGroup.ext_hom _ _ fun x => by rcases x with x | x <;> simp [e]; exact x.elim0
  refine and_congr ?_ ?_
  · rw [← hl, MonoidHom.coe_comp]
    exact e.surjective.of_comp_iff _
  · rw [← (Subgroup.map_injective (f := e.toMonoidHom) e.injective).eq_iff, ← hl,
      ← MonoidHom.comap_ker,
      Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective,
      Subgroup.map_normalClosure _ e.toMonoidHom e.surjective, Set.image_singleton]
    simp [SU2Rep.commutatorProd, e, map_list_prod, List.map_ofFn, Function.comp_def,
      commutatorElement_def, List.take_of_length_le]

/-- The relation of a standard system is the only one. -/
theorem isPresentedBySurfaceRelation_of_isStandardGeneratorSystem {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {g r : ℕ}
    (a b : Fin g → FundamentalGroup.Concat S x) (c : Fin r → FundamentalGroup.Concat S x)
    (h : IsStandardGeneratorSystem o x a b c) : IsPresentedBySurfaceRelation a b c :=
  h.isPresentedBySurfaceRelation

/-- The loops of a system without boundary loops are standard generators of a surface group. -/
theorem isStandardGenerators_of_isStandardGeneratorSystem {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {g : ℕ}
    (a b : Fin g → FundamentalGroup.Concat S x) (c : Fin 0 → FundamentalGroup.Concat S x)
    (h : IsStandardGeneratorSystem o x a b c) : SU2Rep.IsStandardGenerators a b :=
  (isPresentedBySurfaceRelation_iff a b).1
    (Subsingleton.elim c (fun j : Fin 0 => j.elim0) ▸ h.isPresentedBySurfaceRelation)

/-- A group isomorphic to `ℤ × ℤ` has the presentation of genus one by two generators. -/
theorem isPresentedBySurfaceRelation_int_prod {π : Type} [Group π]
    (e : π ≃* Multiplicative ℤ × Multiplicative ℤ) :
    IsPresentedBySurfaceRelation (fun _ : Fin 1 => e.symm (Multiplicative.ofAdd 1, 1))
      (fun _ : Fin 1 => e.symm (1, Multiplicative.ofAdd 1)) (fun j : Fin 0 => j.elim0) := by
  set φ := FreeGroup.lift (Sum.elim (Sum.elim (fun _ : Fin 1 => e.symm (Multiplicative.ofAdd 1, 1))
    (fun _ : Fin 1 => e.symm (1, Multiplicative.ofAdd 1))) (fun j : Fin 0 => j.elim0)) with hφ
  set N := Subgroup.normalClosure ({(List.ofFn fun i : Fin 1 =>
      ⁅(FreeGroup.of (Sum.inl (Sum.inl i)) : FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 0)),
        FreeGroup.of (Sum.inl (Sum.inr i))⁆).prod *
      (List.ofFn fun j : Fin 0 => FreeGroup.of (Sum.inr j)).prod} :
        Set (FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 0))) with hN
  let q := QuotientGroup.mk' N
  let A := q (FreeGroup.of (Sum.inl (Sum.inl 0)))
  let B := q (FreeGroup.of (Sum.inl (Sum.inr 0)))
  have hAB : Commute A B := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (by simp))
  let ψ : Multiplicative ℤ × Multiplicative ℤ →* FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 0) ⧸ N :=
    MonoidHom.noncommCoprod (zpowersHom _ A) (zpowersHom _ B) fun m n => hAB.zpow_zpow _ _
  have hψ : ∀ p, ψ p = A ^ p.1.toAdd * B ^ p.2.toAdd := fun _ => rfl
  have h : ψ.comp (e.toMonoidHom.comp φ) = q := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    rcases x with (i | i) | j
    · simp [hφ, hψ, A, Subsingleton.elim i 0]
    · simp [hφ, hψ, B, Subsingleton.elim i 0]
    · exact j.elim0
  refine ⟨fun y => ?_, le_antisymm (fun w hw => ?_) ?_⟩
  · refine ⟨FreeGroup.of (Sum.inl (Sum.inl 0)) ^ (e y).1.toAdd *
      FreeGroup.of (Sum.inl (Sum.inr 0)) ^ (e y).2.toAdd, e.injective ?_⟩
    ext <;> simp
  · refine (QuotientGroup.eq_one_iff w).1 ?_
    show q w = 1
    rw [← h, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hw]
    simp
  · refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    refine e.injective ?_
    simp [commutatorElement_def, mul_comm, mul_assoc]

/-- The coordinate circles of the torus, that of the first factor first, are a standard system. -/
theorem isStandardGeneratorSystem_torus_circles :
    ∃ (x : TorusOverHalfSpace) (α β : Path x x),
      (∀ t : unitInterval, α t = TorusOverHalfSpace.mk (Circle.exp (2 * Real.pi * t)) 1 ∧
        β t = TorusOverHalfSpace.mk 1 (Circle.exp (2 * Real.pi * t))) ∧
      IsStandardGeneratorSystem TorusOverHalfSpace.orientation x
        (fun _ : Fin 1 => FundamentalGroup.Concat.mk α) (fun _ => FundamentalGroup.Concat.mk β)
        fun j : Fin 0 => j.elim0 := by
  obtain ⟨x, α, β, h, ⟨hα, hβ, hαβ⟩, hcl, hrel⟩ := TorusOverHalfSpace.exists_circles
  have hq : ∀ δ : Path x x, FundamentalGroup.Concat.mk δ =
      FundamentalGroup.Concat.mk ((Path.refl x).trans (δ.trans (Path.refl x).symm)) := fun δ => by
    rw [← FundamentalGroup.Concat.mk_mul_mk, ← FundamentalGroup.Concat.mk_mul_mk, Path.refl_symm,
      ← FundamentalGroup.Concat.one_eq_mk_refl, one_mul, mul_one]
  refine ⟨x, α, β, h, ⟨isOfType_torusOverHalfSpace,
    top_unique (hcl.ge.trans (Subgroup.closure_mono ?_)), by simpa using hrel⟩,
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      by simp [TorusOverHalfSpace.boundary_eq_empty], x, Path.refl x, fun _ => α, fun _ => β,
      fun j => j.elim0, ⟨?_, ?_⟩, fun _ => ⟨hq α, hq β⟩, fun j => j.elim0⟩,
    fun _ => TorusOverHalfSpace.isFundamentalGroupCycle_circles h _⟩
  · rintro _ (rfl | rfl)
    exacts [.inl (.inl ⟨0, rfl⟩), .inl (.inr ⟨0, rfl⟩)]
  · rintro ((k | k) | k) ((l | l) | l) s t e
    · exact (hα s t e).imp_left fun h => ⟨by rw [Subsingleton.elim k l], h⟩
    · exact .inr (hαβ s t e)
    · exact l.elim0
    · exact .inr (hαβ t s e.symm).symm
    · exact (hβ s t e).imp_left fun h => ⟨by rw [Subsingleton.elim k l], h⟩
    · exact l.elim0
    all_goals exact k.elim0
  · intro k s hs
    rw [TorusOverHalfSpace.boundary_eq_empty] at hs
    exact hs.elim

/-- The torus has a standard system of genus one. -/
theorem exists_isStandardGeneratorSystem_torus :
    ∃ (x : TorusOverHalfSpace) (a b : Fin 1 → FundamentalGroup.Concat TorusOverHalfSpace x)
      (c : Fin 0 → FundamentalGroup.Concat TorusOverHalfSpace x),
      IsStandardGeneratorSystem TorusOverHalfSpace.orientation x a b c :=
  have ⟨x, _, _, _, h⟩ := isStandardGeneratorSystem_torus_circles
  ⟨x, _, _, _, h⟩

/-- The class of a simple loop moved along a path is represented by an embedded circle. -/
theorem exists_injective_representsLoop {X : Type} [TopologicalSpace X] {x y : X} (q : Path x y)
    (α : Path y y) (h : ∀ s t, α s = α t → s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) :
    ∃ f : C(Circle, X), (∀ t : unitInterval, f (Circle.exp (2 * Real.pi * t)) = α t) ∧
      Function.Injective f ∧
      FundamentalGroup.RepresentsLoop
        (MulOpposite.unop (FundamentalGroup.Concat.mk (q.trans (α.trans q.symm)))) f := by
  obtain ⟨f, hf⟩ := FundamentalGroup.exists_circleMap α
  refine ⟨f, hf, fun z w hzw => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq w
    rw [hf, hf] at hzw
    rcases h s t hzw with rfl | ⟨rfl | rfl, rfl | rfl⟩ <;> simp
  · have h1 : f 1 = y := by simpa using hf 0
    subst h1
    obtain rfl : FundamentalGroup.circleLoop f = α := Path.ext (funext hf)
    exact FundamentalGroup.representsLoop_symm_circleClass q

/-- The generators of a handle are simple closed curves that meet in a single point. -/
theorem exists_embedded_circles {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {g r : ℕ}
    (a b : Fin g → FundamentalGroup.Concat S x) (c : Fin r → FundamentalGroup.Concat S x)
    (h : IsStandardGeneratorSystem o x a b c) (i : Fin g) :
    ∃ f f' : C(Circle, S), Function.Injective f ∧ Function.Injective f' ∧
      (∃ y, Set.range f ∩ Set.range f' = {y}) ∧
      FundamentalGroup.RepresentsLoop (MulOpposite.unop (a i)) f ∧
        FundamentalGroup.RepresentsLoop (MulOpposite.unop (b i)) f' := by
  obtain ⟨-, ⟨γ, -, -, -, y, q, α, β, p, ⟨hσ, -⟩, hab, -⟩, -⟩ := h
  obtain ⟨f, hf, hfi, hfr⟩ := exists_injective_representsLoop q (α i) fun s t e =>
    (hσ (.inl (.inl i)) (.inl (.inl i)) s t e).imp_left And.right
  obtain ⟨f', hf', hfi', hfr'⟩ := exists_injective_representsLoop q (β i) fun s t e =>
    (hσ (.inl (.inr i)) (.inl (.inr i)) s t e).imp_left And.right
  refine ⟨f, f', hfi, hfi', ⟨y, Set.Subset.antisymm ?_ ?_⟩, (hab i).1 ▸ hfr, (hab i).2 ▸ hfr'⟩
  · rintro _ ⟨⟨z, rfl⟩, w, hw⟩
    obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq w
    rw [hf, hf'] at hw
    rcases hσ (.inl (.inl i)) (.inl (.inr i)) s t hw.symm with ⟨h, -⟩ | ⟨rfl | rfl, -⟩
    · simp at h
    · exact (hf 0).trans (α i).source
    · exact (hf 1).trans (α i).target
  · rintro _ rfl
    exact ⟨⟨_, (hf 0).trans (α i).source⟩, _, (hf' 0).trans (β i).source⟩

/-- On a closed surface of positive genus the relation runs in the sense of the orientation: a
system is none for the opposite orientation, and the `aᵢ` and `bᵢ` cannot be exchanged. -/
theorem isStandardGeneratorSystem_sign {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [BoundarylessManifold (𝓡∂ 2) S] (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {g : ℕ}
    (hg : 0 < g) {a b : Fin g → FundamentalGroup.Concat S x}
    {c : Fin 0 → FundamentalGroup.Concat S x} (h : IsStandardGeneratorSystem o x a b c) :
    ¬ IsStandardGeneratorSystem (-o) x a b c ∧ ¬ IsStandardGeneratorSystem o x b a c := by
  have : IsManifold (𝓡∂ 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  let i₀ : Fin g := ⟨0, hg⟩
  have hp := h.isPresentedBySurfaceRelation
  obtain ⟨A, hAa, hAb⟩ := hp.exists_monoidHom
    (fun i => Multiplicative.ofAdd (if i = i₀ then (1 : ℤ) else 0)) fun _ => 1
  obtain ⟨B, hBa, hBb⟩ := hp.exists_monoidHom (fun _ => (1 : Multiplicative ℤ))
    fun i => Multiplicative.ofAdd (if i = i₀ then (1 : ℤ) else 0)
  let f : FundamentalGroup.Concat S x → FundamentalGroup.Concat S x → ℤ := fun u v =>
    (A u).toAdd * (B v).toAdd
  have hf : ∀ u v w, f v w + f u (v * w) = f (u * v) w + f u v := fun u v w => by
    simp only [f, map_mul, toAdd_mul]
    ring
  have h1 : f 1 1 = 0 := mul_eq_zero.2 (.inl (congrArg Multiplicative.toAdd (map_one A)))
  have hab : Finsupp.linearCombination ℤ (fun uv => f uv.1 uv.2)
      (Goldman.relatorChain a b c) = 1 := by
    rw [Goldman.linearCombination_mul_relatorChain A B a b c]
    simp [hAa, hAb, hBa, hBb]
  have hba : Finsupp.linearCombination ℤ (fun uv => f uv.1 uv.2)
      (Goldman.relatorChain b a c) = -1 := by
    rw [Goldman.linearCombination_mul_relatorChain A B b a c]
    simp [hAa, hAb, hBa, hBb]
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · obtain ⟨z, q, hz, hcz⟩ := h.2.2 rfl
    have hn : Goldman.IsFundamentalGroupCycle (-o) x (-Goldman.relatorChain a b c) :=
      ⟨-z, q, hz.neg, by
        rw [← Finsupp.lmapDomain_apply ℤ ℤ, map_neg, Finsupp.lmapDomain_apply, sub_neg_eq_add,
          neg_add_eq_sub, ← neg_sub]
        exact neg_mem hcz⟩
    have e := (h'.2.2 rfl).linearCombination_congr hn hf h1
    rw [map_neg, hab] at e
    norm_num at e
  · have e := (h.2.2 rfl).linearCombination_congr (h'.2.2 rfl) hf h1
    rw [hab, hba] at e
    norm_num at e

/-- The free group on two letters is the group of one handle and one boundary loop, the loop
being the inverse of the commutator. -/
theorem isPresentedBySurfaceRelation_free :
    IsPresentedBySurfaceRelation (fun _ : Fin 1 => FreeGroup.of (0 : Fin 2))
      (fun _ : Fin 1 => FreeGroup.of 1)
      (fun _ : Fin 1 => ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆⁻¹) := by
  set L := FreeGroup.lift (Sum.elim (Sum.elim (fun _ : Fin 1 => FreeGroup.of (0 : Fin 2))
      fun _ : Fin 1 => FreeGroup.of 1)
    fun _ : Fin 1 => ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆⁻¹) with hL
  set R : Set (FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 1)) :=
    {(List.ofFn fun i : Fin 1 =>
        ⁅(FreeGroup.of (Sum.inl (Sum.inl i)) : FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 1)),
          FreeGroup.of (Sum.inl (Sum.inr i))⁆).prod *
      (List.ofFn fun j : Fin 1 => FreeGroup.of (Sum.inr j)).prod} with hR
  let A : FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := FreeGroup.of (Sum.inl (Sum.inl 0))
  let B : FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := FreeGroup.of (Sum.inl (Sum.inr 0))
  let C : FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := FreeGroup.of (Sum.inr 0)
  let s : FreeGroup (Fin 2) →* FreeGroup ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := FreeGroup.lift ![A, B]
  have hs : L.comp s = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun j => by fin_cases j <;> simp [s, A, B, hL]
  have hR' : R = {⁅A, B⁆ * C} := by
    simp [hR, A, B, C]
  refine ⟨fun z => ⟨s z, DFunLike.congr_fun hs z⟩, le_antisymm (fun w hw => ?_) ?_⟩
  · let q := QuotientGroup.mk' (Subgroup.normalClosure R)
    have hrel : q (⁅A, B⁆ * C) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (by simp [hR']))
    have h : (q.comp s).comp L = q := FreeGroup.ext_hom _ _ fun j => by
      rcases j with (j | j) | j <;> obtain rfl := Subsingleton.elim j 0
      · simp [s, A, hL]
      · simp [s, B, hL]
      · change q (s (L C)) = q C
        rw [map_mul] at hrel
        rw [eq_inv_of_mul_eq_one_right hrel]
        simp [s, A, B, C, hL, map_commutatorElement]
    refine (QuotientGroup.eq_one_iff w).1 ?_
    show q w = 1
    rw [← h, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hw, map_one]
  · refine Subgroup.normalClosure_le_normal ?_
    show R ⊆ (L.ker : Set _)
    rw [hR', Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker]
    rw [map_mul, map_commutatorElement, hL]
    simp only [A, B, C, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
    exact mul_inv_cancel _

/-- With one handle the boundary loop is not the commutator itself: the relation puts it on the
same side as the commutator. -/
theorem not_isPresentedBySurfaceRelation_free :
    ¬ IsPresentedBySurfaceRelation (fun _ : Fin 1 => FreeGroup.of (0 : Fin 2))
      (fun _ : Fin 1 => FreeGroup.of 1)
      (fun _ : Fin 1 => ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of 1⁆) := fun h => by
  have e := h.relation
  apply_fun FreeGroup.lift ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2] at e
  simp [List.ofFn_succ, map_commutatorElement] at e
  exact absurd e (by decide)

/-- Surfaces of every genus and every positive number of circles have systems. -/
theorem exists_bounded_system (g r : ℕ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S) (x : S)
      (a b : Fin g → FundamentalGroup.Concat S x)
      (c : Fin (r + 1) → FundamentalGroup.Concat S x),
      IsOfType S g (r + 1) 0 ∧ IsStandardGeneratorSystem o x a b c :=
  exists_isStandardGeneratorSystem_bounded g r

/-- With positive genus and one circle the boundary loop is the inverse of the product of the
commutators; it cannot be inverted, and the two generators of the handles cannot be exchanged. -/
theorem bounded_system_sign {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) {g : ℕ} (hg : 0 < g)
    {a b : Fin g → FundamentalGroup.Concat S x} {c : Fin 1 → FundamentalGroup.Concat S x}
    (h : IsStandardGeneratorSystem o x a b c) :
    c 0 = (Goldman.commutatorPrefix a b g)⁻¹ ∧
      ¬ IsStandardGeneratorSystem o x a b (fun j => (c j)⁻¹) ∧
      ¬ IsStandardGeneratorSystem o x b a c :=
  have t := isStandardGeneratorSystem_bounded_sign o x hg h
  ⟨t.1, t.2.2.1, t.2.2.2⟩

end

end Surface.StandardGeneratorsSanity
