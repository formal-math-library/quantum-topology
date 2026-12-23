import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Manifold.PlanarDiffeomorphism
import Canon.Other.Proofs.Lemmas.Manifold.RangeDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.TangentLift
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphRefl
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Maps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBallClass
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBallStraightening
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants

/-!
# The ball with one arc is unique

Every ball bounded by `Ŝ_0` with one arc in the plane is diffeomorphic to the ball with the
orthogonal arc: a diffeomorphism of space that fixes the sphere carries the one arc to the other,
both framings lie to the left in the plane, and the class is that of the sphere.

## Main results

* `Canon.DecoratedCobordism.IsUnitBall.isDiffeomorphic`
* `Canon.IsStatePairing.vector_eq_of_isUnitBall`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.DecoratedCobordism

open DecoratedSurface (gradingSphere gradingPoint)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]
  {B : DecoratedCobordism (DecoratedSurface.empty r) (gradingSphere r 0)}

/-- The points of `Ŝ_0` in space. -/
lemma coe_point_gradingSphere_zero (b : Fin 2) :
    (Subtype.val (((gradingSphere r 0).point (BallArc.pointIndex r b)).proj : UnitSphere 2) : V) =
      BallArc.point ((b : ℕ) : ℝ) := by
  refine (congrArg (fun q ↦ ((Bundle.TotalSpace.proj q : UnitSphere 2) : V))
    (BallArc.gradingSphere_pointIndex r b).1).trans ?_
  rw [DecoratedSurface.coe_gradingPoint]
  fin_cases b <;> simp [BallArc.point_zero, BallArc.point_one]

/-- The one arc of a ball with one arc, read in space, is a smooth planar arc across the ball with
the ends of the orthogonal arc, transversal to the sphere there, and it is the whole graph; each
of its ends has the sign, colour and vector of that point. -/
private lemma IsUnitBall.exists_arc (h : B.IsUnitBall) :
    ∃ (ι : B.Carrier → V) (i : Fin B.graph.numEdges) (γ : ℝ → V),
      B.IsPlanarIn (closedBall 0 1) ι ∧ (∀ y, ι (B.bordism.outFace y) = Subtype.val y) ∧
      (∀ x, Bijective (differential (collarModel 2) (𝓡 3) ι x)) ∧
      B.graph.image = B.graph.curve (Sum.inr i) '' Icc 0 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t = ι (B.graph.curve (Sum.inr i) t) ∧
        deriv γ t = differential (collarModel 2) (𝓡 3) ι (B.graph.curve (Sum.inr i) t)
          (B.graph.velocity (Sum.inr i) t)) ∧
      ContDiff ℝ ∞ γ ∧ (∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) ∧ InjOn γ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t 1 = 0 ∧ 0 < γ t 2) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, ‖γ t‖ < 1) ∧
      γ 0 = BallArc.point 0 ∧ γ 1 = BallArc.point 1 ∧
      ⟪γ 0, deriv γ 0⟫ ≠ 0 ∧ ⟪γ 1, deriv γ 1⟫ ≠ 0 ∧
      ∀ b : Fin 2, IsMarkedEnd B.graph B.bordism.outFace
        ((gradingSphere r 0).point (BallArc.pointIndex r b))
        ((gradingSphere r 0).sign (BallArc.pointIndex r b))
        ((gradingSphere r 0).colour (BallArc.pointIndex r b)) i b := by
  obtain ⟨-, -, hL, hC, hE, ι, hι, hout, i, hi0, hi1⟩ := h
  have hι' := hι
  obtain ⟨hιs, hιinj, hιd, -, hrange, hgraph, -, -⟩ := hι'
  have hbij : ∀ x, Bijective (differential (collarModel 2) (𝓡 3) ι x) := fun x ↦
    ⟨hιd x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (differential (collarModel 2) (𝓡 3) ι x).toLinearMap) (by simp)).1 (hιd x)⟩
  have : Subsingleton (Fin B.graph.numEdges) := by rw [hE]; infer_instance
  have : IsEmpty (Fin B.graph.numLoops) := by rw [hL]; infer_instance
  have : IsEmpty (Fin B.graph.numCoupons) := by rw [hC]; infer_instance
  have himage : B.graph.image = B.graph.curve (Sum.inr i) '' Icc 0 1 := by
    refine Subset.antisymm ?_ fun x hx ↦ Or.inl (mem_iUnion.2 ⟨_, hx⟩)
    rintro x (hx | hx)
    · obtain ⟨e | e, hx⟩ := mem_iUnion.1 hx
      · exact isEmptyElim e
      · rwa [Subsingleton.elim i e]
    · exact isEmptyElim (mem_iUnion.1 hx).choose
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hcurve : ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ (B.graph.curve (Sum.inr i)) (Icc 0 1) :=
    (Bundle.contMDiff_proj (IB := collarModel 2)
      (TangentSpace (collarModel 2) : B.Carrier → Type _)).comp_contMDiffOn
      (B.graph.smooth_edge i)
  obtain ⟨γ, hγ, hγeq⟩ := exists_contDiff_eqOn_Icc zero_lt_one
    (hιs.comp_contMDiffOn hcurve).contDiffOn
  have hγd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t =
      differential (collarModel 2) (𝓡 3) ι (B.graph.curve (Sum.inr i) t)
        (B.graph.velocity (Sum.inr i) t) := fun t ht ↦ by
    rw [← (hγ.differentiable (by simp) t).derivWithin (hI t ht), derivWithin_congr hγeq (hγeq ht)]
    have hc := mfderiv_comp_mfderivWithin t
      ((hιs (B.graph.curve (Sum.inr i) t)).mdifferentiableAt (by simp))
      ((hcurve t ht).mdifferentiableWithinAt (by simp)) (hI t ht).uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin] at hc
    rw [← fderivWithin_derivWithin]
    exact DFunLike.congr_fun hc (1 : ℝ)
  have hγ0 : γ 0 = BallArc.point 0 := by
    rw [hγeq (left_mem_Icc.2 zero_le_one), BallArc.point_zero]
    exact hi0
  have hγ1 : γ 1 = BallArc.point 1 := by
    rw [hγeq (right_mem_Icc.2 zero_le_one), BallArc.point_one]
    exact hi1
  have hcurmem : ∀ t ∈ Icc (0 : ℝ) 1, B.graph.curve (Sum.inr i) t ∈ B.graph.image :=
    fun t ht ↦ himage ▸ mem_image_of_mem _ ht
  have hinj : InjOn γ (Icc 0 1) := fun s hs t ht e ↦ by
    rw [hγeq hs, hγeq ht] at e
    exact congrArg Prod.snd (B.graph.injOn_edge (x₁ := (i, s)) hs (x₂ := (i, t)) ht (hιinj e))
  have hface : ∀ b : Fin 2, B.graph.curve (Sum.inr i) ((b : ℕ) : ℝ) =
      B.bordism.outFace ((gradingSphere r 0).point (BallArc.pointIndex r b)).proj := fun b ↦ by
    refine hιinj ?_
    rw [hout, coe_point_gradingSphere_zero, ← comp_apply (f := ι),
      ← hγeq (arcEnd_mem_Icc b)]
    fin_cases b <;> simp [hγ0, hγ1]
  have hmarked : ∀ b : Fin 2, IsMarkedEnd B.graph B.bordism.outFace
      ((gradingSphere r 0).point (BallArc.pointIndex r b))
      ((gradingSphere r 0).sign (BallArc.pointIndex r b))
      ((gradingSphere r 0).colour (BallArc.pointIndex r b)) i b := fun b ↦ by
    rcases hb : B.graph.endpoint (i, b) with c | e
    · exact isEmptyElim c.1
    have hm := B.isMarkedEnd i b e hb
    rcases he : B.endEquiv e with p | p <;> rw [he] at hm
    · exact p.elim0
    · have hp : p = BallArc.pointIndex r b := (gradingSphere r 0).injective_point
        (B.bordism.injective_outFace (hm.1.2.1.symm.trans (hface b)))
      subst hp
      exact hm.1
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, B.graph.velocity (Sum.inr i) t ≠ 0 := fun t ht ↦
    (B.graph.independent_edge i t ht).ne_zero 0
  have htrans : ∀ b : Fin 2, ⟪γ ((b : ℕ) : ℝ), deriv γ ((b : ℕ) : ℝ)⟫ ≠ 0 := fun b h0 ↦ by
    have : Fact (Module.finrank ℝ V = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    set y := ((gradingSphere r 0).point (BallArc.pointIndex r b)).proj with hy
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := arcEnd_mem_Icc b
    have hyv : γ ((b : ℕ) : ℝ) = Subtype.val y := by
      rw [hγeq hb, comp_apply, hface b, hout]
    have hmem : deriv γ ((b : ℕ) : ℝ) ∈ (ℝ ∙ (Subtype.val y : V))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hyv]
      exact h0
    obtain ⟨v, hv⟩ := (range_mvfderiv_subtypeVal (n := 2) y).ge hmem
    refine (hmarked b).2.2.1 ⟨v, (hbij (B.graph.curve (Sum.inr i) ((b : ℕ) : ℝ))).1 ?_⟩
    refine Eq.trans ?_ (hγd _ hb)
    have hc := mfderiv_comp y ((hιs _).mdifferentiableAt (by simp))
      ((B.bordism.contMDiff_outFace y).mdifferentiableAt (by simp))
    rw [show ι ∘ B.bordism.outFace = (Subtype.val : UnitSphere 2 → V) from funext hout] at hc
    rw [hface b, ← hv]
    exact (DFunLike.congr_fun hc v).symm
  refine ⟨ι, i, γ, hι, hout, hbij, himage, fun t ht ↦ ⟨hγeq ht, hγd t ht⟩, hγ, fun t ht e ↦ ?_,
    hinj, fun t ht ↦ ?_, fun t ht ↦ ?_, hγ0, hγ1, by simpa using htrans 0, by simpa using htrans 1,
    hmarked⟩
  · rw [hγd t ht] at e
    exact hvel t ht ((hbij _).1 (e.trans (map_zero _).symm))
  · rw [hγeq ht]
    exact hgraph _ (hcurmem t ht)
  · have htI := Ioo_subset_Icc_self ht
    have hle : ‖γ t‖ ≤ 1 := by
      rw [hγeq htI]
      exact mem_closedBall_zero_iff.1 (hrange ▸ mem_range_self _)
    refine hle.lt_of_ne fun e ↦ ?_
    have hout' : B.bordism.outFace ⟨γ t, mem_sphere_zero_iff_norm.2 e⟩ =
        B.graph.curve (Sum.inr i) t := hιinj ((hout _).trans (hγeq htI))
    have hmem : B.bordism.outFace ⟨γ t, mem_sphere_zero_iff_norm.2 e⟩ ∈
        B.graph.image ∩ (collarModel 2).boundary B.bordism.carrier :=
      ⟨hout' ▸ hcurmem t htI, B.bordism.outFace_mem_boundary _⟩
    rw [B.image_inter_boundary] at hmem
    rcases hmem with ⟨x, -, -⟩ | ⟨x, ⟨p, rfl⟩, hx⟩
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
    obtain ⟨b, rfl⟩ := (BallArc.pointIndex r).surjective p
    rw [hout', ← hface b] at hx
    have := congrArg Prod.snd (B.graph.injOn_edge (x₁ := (i, ((b : ℕ) : ℝ))) (arcEnd_mem_Icc b)
      (x₂ := (i, t)) htI hx)
    fin_cases b <;> simp at this <;> linarith [ht.1, ht.2]

/-- Every ball with one arc is diffeomorphic to the one with the orthogonal arc. -/
theorem IsUnitBall.isDiffeomorphic_ballArc (h : B.IsUnitBall) :
    (BallArc.cobordism r).IsDiffeomorphic B := by
  have hdata := h.exists_arc
  obtain ⟨ι, i, γ, ⟨hιs, hιinj, -, hιor, hrange, -, hband, -⟩, hout, hbij, himage, hγι, hγ, hγne,
    hγinj, hγy, hγin, hγ0, hγ1, htr0, htr1, hmarked⟩ := hdata
  obtain ⟨-, hw, hL, hC, hE, -⟩ := h
  have : Subsingleton (Fin B.graph.numEdges) := by rw [hE]; infer_instance
  have : IsEmpty (Fin B.graph.numLoops) := by rw [hL]; infer_instance
  have : IsEmpty (Fin B.graph.numCoupons) := by rw [hC]; infer_instance
  obtain ⟨Ψ, hfix, hball, hplane, hfar, himg⟩ := BallArc.exists_diffeomorph_planarArc hγ hγne
    hγinj (fun t ht ↦ (hγy t ht).1) hγin hγ0 hγ1 htr0 htr1
  let val := BallArc.domain.val
  have hvals : ContMDiff (collarModel 2) (𝓡 3) ∞ val := BallArc.domain.contMDiff_val
  have hjs : ContMDiff (collarModel 2) (𝓡 3) ∞ (Ψ ∘ val) := Ψ.contMDiff.comp hvals
  have hjd : ∀ x, differential (collarModel 2) (𝓡 3) (Ψ ∘ val) x =
      (fderiv ℝ Ψ (val x)).comp (differential (collarModel 2) (𝓡 3) val x) := fun x ↦ by
    have hc := mfderiv_comp x ((Ψ.contMDiff (val x)).mdifferentiableAt (by simp))
      ((hvals x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    exact hc
  have hΨbij : ∀ p, Bijective (fderiv ℝ Ψ p) := fun p ↦ by
    have hb : Bijective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) Ψ p) :=
      (Ψ.mfderivToContinuousLinearEquiv (by simp) p).bijective
    rwa [mfderiv_eq_fderiv] at hb
  have hjb : ∀ x, Bijective (mfderiv (collarModel 2) (𝓡 3) (Ψ ∘ val) x) := fun x ↦ by
    show Bijective (differential (collarModel 2) (𝓡 3) (Ψ ∘ val) x)
    rw [hjd]
    exact (hΨbij _).comp (BallArc.domain.bijective_differential_val x)
  have hjr : range (Ψ ∘ val) = range ι := by
    rw [range_comp, BallArc.domain.range_val, hrange]
    refine Subset.antisymm ?_ fun q hq ↦ ⟨Ψ.symm q, ?_, Ψ.apply_symm_apply q⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact mem_closedBall_zero_iff.2 ((hball p).1 (mem_closedBall_zero_iff.1 hp))
    · refine mem_closedBall_zero_iff.2 ((hball _).2 ?_)
      rw [Ψ.apply_symm_apply]
      exact mem_closedBall_zero_iff.1 hq
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_range_eq_of_bijective_mfderiv hjs
    (Ψ.injective.comp BallArc.domain.val_injective) hjb hιs hιinj hbij hjr
  have hφout : ∀ y, φ (BallArc.bordism.outFace y) = B.bordism.outFace y := fun y ↦
    hιinj ((hφ _).trans ((congrArg Ψ (BallArc.val_outFace y)).trans
      ((hfix _ (norm_eq_of_mem_sphere y)).trans (hout y).symm)))
  have hφd : ∀ x w, differential (collarModel 2) (𝓡 3) ι (φ x)
      (differential (collarModel 2) (collarModel 2) φ x w) =
        fderiv ℝ Ψ (val x) (differential (collarModel 2) (𝓡 3) val x w) := fun x w ↦ by
    have hc := mfderiv_comp x ((hιs (φ x)).mdifferentiableAt (by simp))
      ((φ.contMDiff x).mdifferentiableAt (by simp))
    rw [show ι ∘ φ = Ψ ∘ val from funext hφ] at hc
    have e : differential (collarModel 2) (𝓡 3) (Ψ ∘ val) x w = _ := DFunLike.congr_fun hc w
    rw [hjd] at e
    exact e.symm
  -- the parameter of the arc of the ball along the carried orthogonal arc
  have hΨs : ContDiff ℝ ∞ Ψ := Ψ.contMDiff.contDiff
  have hd0 : ∀ t, HasDerivAt (Ψ ∘ BallArc.point) (fderiv ℝ Ψ (BallArc.point t) (BallArc.tangent t))
      t := fun t ↦
    (hΨs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (BallArc.hasDerivAt_point t)
  have htan : ∀ t, BallArc.tangent t ≠ 0 := fun t ↦
    (BallArc.linearIndependent_tangent_normal t).ne_zero 0
  obtain ⟨rev, g, hg⟩ := exists_intervalReparam (hΨs.comp BallArc.contDiff_point) hγ
    (fun t _ ↦ by
      rw [(hd0 t).deriv]
      exact fun e ↦ htan t ((hΨbij _).1 (e.trans (map_zero _).symm)))
    hγne hγinj (by rw [image_comp, himg])
  have hgI : ∀ t ∈ Icc (0 : ℝ) 1, g.toFun t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    have hm := (strictMono_of_deriv_pos g.deriv_pos).monotone
    exact ⟨g.map_zero ▸ hm ht.1, g.map_one ▸ hm ht.2⟩
  obtain rfl : rev = false := by
    cases rev
    · rfl
    have h1 := hg 0 (left_mem_Icc.2 zero_le_one)
    simp only [↓reduceIte, sub_zero, comp_apply, g.map_zero, hγ0] at h1
    rw [hfix _ (by
      rw [BallArc.point_one, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])] at h1
    exact absurd (BallArc.injOn_point (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
      h1) one_ne_zero
  replace hg : ∀ t ∈ Icc (0 : ℝ) 1, Ψ (BallArc.point t) = γ (g.toFun t) := fun t ht ↦ by
    simpa using hg t ht
  have hgd : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ Ψ (BallArc.point t) (BallArc.tangent t) =
      deriv g.toFun t • deriv γ (g.toFun t) := fun t ht ↦ by
    have h2 : HasDerivAt (γ ∘ g.toFun) (deriv g.toFun t • deriv γ (g.toFun t)) t :=
      (hγ.differentiable (by simp) _).hasDerivAt.scomp t
        (g.smooth.differentiable (by simp) t).hasDerivAt
    have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht
    rw [← h2.hasDerivWithinAt.derivWithin hu, ← (hd0 t).hasDerivWithinAt.derivWithin hu]
    exact derivWithin_congr (fun s hs ↦ hg s hs) (hg t ht)
  -- the pushed field and the field of the ball
  let T := BallArc.graph r
  set c := B.graph.curve (Sum.inr i) with hcdef
  have hcur : ∀ t ∈ Icc (0 : ℝ) 1, φ (BallArc.band t).proj = c (g.toFun t) := fun t ht ↦ hιinj (by
    rw [hφ, comp_apply, ← (hγι _ (hgI t ht)).1, ← hg t ht]
    exact congrArg Ψ (BallArc.val_band ht))
  let X : ℝ → V := fun t ↦ fderiv ℝ Ψ (BallArc.point t) (BallArc.normal t)
  let Y : ℝ → V := fun t ↦
    differential (collarModel 2) (𝓡 3) ι (c t) (B.graph.band (Sum.inr i) t).2
  have hX : ∀ t ∈ Icc (0 : ℝ) 1, differential (collarModel 2) (𝓡 3) ι (c (g.toFun t))
      (differential (collarModel 2) (collarModel 2) φ (BallArc.band t).proj (BallArc.band t).2) =
        X t := fun t ht ↦ by
    rw [← hcur t ht]
    erw [hφd, BallArc.differential_val_band ht]
    rw [show val (BallArc.band t).proj = BallArc.point t from BallArc.val_band ht]
  have hpoint : ∀ t, BallArc.point t 1 = 0 := fun t ↦ by simp [BallArc.point]
  have hcrossX : ∀ t ∈ Icc (0 : ℝ) 1, 0 < verticalCross (deriv γ (g.toFun t)) (X t) := fun t ht ↦ by
    have h := verticalCross_differential_pos hplane hfar (hpoint t)
      (v := BallArc.tangent t) (w := BallArc.normal t) (by simp [BallArc.tangent])
      (by simp [BallArc.normal]) (by
        have h' := verticalCross_planeFraming_pos (v := BallArc.tangent t)
          (by simp [BallArc.tangent])
          (htan t)
        rw [BallArc.planeFraming_tangent] at h'
        have e : verticalCross (BallArc.tangent t) ((2 * BallArc.halfAngle) • BallArc.normal t) =
            (2 * BallArc.halfAngle) * verticalCross (BallArc.tangent t) (BallArc.normal t) := by
          simp [verticalCross]; ring
        rw [e] at h'
        exact (mul_pos_iff_of_pos_left (mul_pos two_pos BallArc.halfAngle_pos)).1 h')
    rw [hgd t ht] at h
    have e : verticalCross (deriv g.toFun t • deriv γ (g.toFun t)) (X t) =
        deriv g.toFun t * verticalCross (deriv γ (g.toFun t)) (X t) := by
      simp [verticalCross]; ring
    rw [e] at h
    exact (mul_pos_iff_of_pos_left (g.deriv_pos t)).1 h
  have hcrossY : ∀ t ∈ Icc (0 : ℝ) 1, 0 < verticalCross (deriv γ t) (Y t) := fun t ht ↦ by
    obtain ⟨a, ha, hae⟩ := hband (Sum.inr i) t ht
    have hv : differential (collarModel 2) (𝓡 3) ι (c t) (B.graph.velocity (Sum.inr i) t) =
        deriv γ t := (hγι t ht).2.symm
    have hY : Y t = a • planeFraming (deriv γ t) := hv ▸ hae
    have hdy : deriv γ t 1 = 0 := by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable (by simp) t).hasDerivAt
      have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht
      have h2 : HasDerivWithinAt (fun _ ↦ (0 : ℝ)) _ (Icc 0 1) t :=
        h1.hasDerivWithinAt.congr (fun s hs ↦ (hγy s hs).1.symm) (hγy t ht).1.symm
      exact (h2.derivWithin hu).symm.trans (by simp)
    rw [hY, show verticalCross (deriv γ t) (a • planeFraming (deriv γ t)) =
      a * verticalCross (deriv γ t) (planeFraming (deriv γ t)) by simp [verticalCross]; ring]
    exact mul_pos ha (verticalCross_planeFraming_pos hdy (hγne t ht))
  let pushed : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := fun t ↦
    differential (collarModel 2) (collarModel 2) φ (BallArc.band t).proj (BallArc.band t).2
  let field : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := fun t ↦
    (B.graph.band (Sum.inr i) (g.toFun t)).2
  let F : ℝ × ℝ → TangentBundle (collarModel 2) B.Carrier := fun q ↦
    ⟨(B.graph.band (Sum.inr i) (g.toFun q.2)).proj,
      (1 - q.1) • pushed q.2 + q.1 • field q.2⟩
  have hFι : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, differential (collarModel 2) (𝓡 3) ι (c (g.toFun t))
      (F (u, t)).2 = (1 - u) • X t + u • Y (g.toFun t) := fun u t ht ↦ by
    show differential (collarModel 2) (𝓡 3) ι (c (g.toFun t))
      ((1 - u) • pushed t + u • field t) = _
    rw [map_add, map_smul, map_smul]
    rw [hX t ht]
  have hFs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (collarModel 2).tangent ∞ F (Icc 0 1 ×ˢ Icc 0 1) := by
    have hg2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun q : ℝ × ℝ ↦ g.toFun q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      (g.smooth.comp contDiff_snd).contMDiff.contMDiffOn
    have hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (collarModel 2).tangent ∞
        (fun q : ℝ × ℝ ↦ B.graph.band (Sum.inr i) (g.toFun q.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
      (B.graph.smooth_edge i).comp hg2 fun q hq ↦ hgI q.2 hq.2
    have hbase : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (collarModel 2) ∞ (fun q : ℝ × ℝ ↦ (F q).proj)
        (Icc 0 1 ×ˢ Icc 0 1) :=
      ((Bundle.contMDiff_proj (IB := collarModel 2)
        (TangentSpace (collarModel 2) : B.Carrier → Type _)).comp_contMDiffOn hb :)
    refine contMDiffOn_tangent_of_tangentMap hιs hbij hbase ?_
    have hY : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ Y (g.toFun q.2)) (Icc 0 1 ×ˢ Icc 0 1) := by
      have h := (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ, V)).comp_contMDiffOn
        ((hιs.contMDiff_tangentMap (m := ∞) le_rfl).comp_contMDiffOn hb)
      exact h.contDiffOn
    have hXs : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ X q.2 :=
      ((((hΨs.fderiv_right (m := ∞) (by simp)).comp BallArc.contDiff_point).clm_apply
        BallArc.contDiff_normal)).comp contDiff_snd
    have hsum : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ (1 - q.1) • X q.2 + q.1 • Y (g.toFun q.2))
        (Icc 0 1 ×ˢ Icc 0 1) :=
      (((contDiff_const.sub contDiff_fst).contDiffOn).smul hXs.contDiffOn).add
        (contDiff_fst.contDiffOn.smul hY)
    have h2 := (hγ.comp (g.smooth.comp contDiff_snd)).contDiffOn.contMDiffOn.prodMk
      hsum.contMDiffOn
    rw [chartedSpaceSelf_prod] at h2
    refine (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp_contMDiffOn h2).congr
      fun q hq ↦ ?_
    refine Bundle.TotalSpace.ext ((hγι _ (hgI q.2 hq.2)).1.symm) (heq_of_eq ?_)
    exact hFι q.1 q.2 hq.2
  have hedge : ∀ j : Fin (BallArc.cobordism r).graph.numEdges, ∃ (h : IntervalReparam)
      (F : ℝ × ℝ → TangentBundle (collarModel 2) B.Carrier),
      EmbeddedRibbonGraph.CarriesStrand φ T B.graph (Sum.inr j) (Sum.inr i) h.toFun {0, 1} F := by
    intro j
    refine ⟨g, F, fun t ht ↦ hcur t ht, hFs, fun u hu t ht ↦ ⟨rfl, ?_⟩, fun t ht ↦ ⟨?_, ?_⟩,
      fun u hu t ht ↦ ?_⟩
    · have hpos : 0 < verticalCross (deriv γ (g.toFun t)) ((1 - u) • X t + u • Y (g.toFun t)) := by
        have e : verticalCross (deriv γ (g.toFun t)) ((1 - u) • X t + u • Y (g.toFun t)) =
            (1 - u) * verticalCross (deriv γ (g.toFun t)) (X t) +
              u * verticalCross (deriv γ (g.toFun t)) (Y (g.toFun t)) := by
          simp [verticalCross]; ring
        rw [e]
        rcases hu.1.eq_or_lt with rfl | hu0
        · simpa using hcrossX t ht
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) (hcrossX t ht).le)
            (mul_pos hu0 (hcrossY _ (hgI t ht)))
      refine LinearIndependent.pair_iff.2 fun a b hab ↦
        LinearIndependent.pair_iff.1 (linearIndependent_of_verticalCross_ne_zero hpos.ne') a b ?_
      have h := congrArg (differential (collarModel 2) (𝓡 3) ι (c (g.toFun t))) hab
      erw [map_add, map_smul, map_smul, map_zero, hFι u t ht, ← (hγι _ (hgI t ht)).2] at h
      exact h
    · show ((1 - (0 : ℝ)) • pushed t + (0 : ℝ) • field t) =
        differential (collarModel 2) (collarModel 2) φ (BallArc.band t).proj (BallArc.band t).2
      rw [sub_zero, one_smul, zero_smul, add_zero]
    · show ((1 - (1 : ℝ)) • pushed t + (1 : ℝ) • field t) =
        (B.graph.band (Sum.inr i) (g.toFun t)).2
      rw [sub_self, zero_smul, zero_add, one_smul]
    · obtain ⟨b, rfl⟩ : ∃ b : Fin 2, ((b : ℕ) : ℝ) = t := by
        rcases ht with rfl | rfl
        exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
      have hgb : g.toFun ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
        fin_cases b <;> simp [g.map_zero, g.map_one]
      set p := (gradingSphere r 0).point (BallArc.pointIndex r b)
      set s : ℝ := if (gradingSphere r 0).sign (BallArc.pointIndex r b) then 1 else -1
      obtain ⟨-, -, -, a₁, ha₁, he₁⟩ := hmarked b
      obtain ⟨g1, g2, g3⟩ := BallArc.gradingSphere_pointIndex r b
      obtain ⟨-, hproj, -, a₀, ha₀, he₀⟩ := BallArc.isMarkedEnd_pointIndex r b g1 g2 g3
      have hchain : differential (collarModel 2) (collarModel 2) φ
          (BallArc.bordism.outFace p.proj)
            (differential (𝓡 2) (collarModel 2) BallArc.bordism.outFace p.proj (s • p.2)) =
          differential (𝓡 2) (collarModel 2) B.bordism.outFace p.proj (s • p.2) := by
        have hc := mfderiv_comp p.proj ((φ.contMDiff _).mdifferentiableAt (by simp))
          ((BallArc.bordism.contMDiff_outFace p.proj).mdifferentiableAt (by simp))
        have hcomp : ⇑φ ∘ BallArc.bordism.outFace = B.bordism.outFace := funext hφout
        erw [hcomp] at hc
        exact (DFunLike.congr_fun hc _).symm
      have hpush : (differential (collarModel 2) (collarModel 2) φ
          (BallArc.band ((b : ℕ) : ℝ)).proj (BallArc.band ((b : ℕ) : ℝ)).2 :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          (a₀ / a₁) • (B.graph.band (Sum.inr i) ((b : ℕ) : ℝ)).2 := by
        erw [he₀, hproj, map_smul, hchain, he₁, smul_smul, div_mul_cancel₀ _ ha₁.ne']
        rfl
      refine ⟨(1 - u) + u * (a₁ / a₀), ?_, ?_⟩
      · have := div_pos ha₁ ha₀
        rcases hu.1.eq_or_lt with rfl | hu0
        · norm_num
        · nlinarith [hu.2]
      have hp : pushed ((b : ℕ) : ℝ) = (a₀ / a₁) • field ((b : ℕ) : ℝ) := by
        simp only [field]
        rw [hgb]
        exact hpush
      show (1 - u) • pushed ((b : ℕ) : ℝ) + u • field ((b : ℕ) : ℝ) =
        ((1 - u) + u * (a₁ / a₀)) • ((1 - (0 : ℝ)) • pushed ((b : ℕ) : ℝ) +
          (0 : ℝ) • field ((b : ℕ) : ℝ))
      rw [hp, sub_zero, one_smul, zero_smul, add_zero, smul_smul, smul_smul, ← add_smul]
      congr 1
      field_simp
  have hcarried : EmbeddedRibbonGraph.IsCarriedBy φ T B.graph := by
    refine ⟨finCongr hL.symm, finCongr hE.symm, finCongr hC.symm, Fin.rec0, fun j ↦ ?_,
      Fin.rec0, Fin.rec0, Fin.rec0, fun j ↦ ?_⟩
    · rw [Subsingleton.elim (finCongr hE.symm j) i]
      exact (hmarked 0).1.trans (BallArc.gradingSphere_pointIndex r 0).2.2
    · rw [Subsingleton.elim (finCongr hE.symm j) i]
      exact hedge j
  have himgφ : ∀ x ∈ (BallArc.graph r).imageᶜ, φ x ∈ B.graph.imageᶜ := fun x hx h ↦ by
    obtain ⟨y, hy, e⟩ := hcarried.image_eq.symm.subset h
    exact hx (φ.injective e ▸ hy)
  let f : C((BallArc.cobordism r).Complement, B.Complement) :=
    ⟨fun z ↦ ⟨φ z.1, himgφ z.1 z.2⟩, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (Subtype.val ⁻¹' (BallArc.cobordism r).basePoints)
      (Subtype.val ⁻¹' B.basePoints) := by
    rintro z (⟨x, -, -⟩ | ⟨x, hx, e⟩)
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
    · exact Or.inr ⟨x, hx, (hφout x).symm.trans (congrArg φ e)⟩
  have hor : IsOrientationPreserving (BallArc.cobordism r).bordism.orientation B.bordism.orientation
      φ := fun x ↦ by
    have h1 : PreservesOrientationAt (BallArc.cobordism r).bordism.orientation
        (standardOrientation 3) (ι ∘ φ) x := by
      rw [show ι ∘ φ = Ψ ∘ val from funext hφ]
      exact PreservesOrientationAt.comp (g := Ψ) (f := val)
        (isOrientationPreserving_of_eventually_eq_id hfar (val x))
        (BallArc.domain.isOrientationPreserving_val x) (Ψ.mdifferentiable (by simp) _)
        ((hvals x).mdifferentiableAt (by simp))
    exact PreservesOrientationAt.of_comp_left (hιor (φ x)) h1
      ((hιs _).mdifferentiableAt (by simp)) (φ.mdifferentiable (by simp) x)
  refine ⟨hw.symm, φ, hor, fun x ↦ isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x,
    hφout, hcarried, f, hf, fun _ ↦ rfl, BallArc.eq_of_map_outPunctured_eq r ?_⟩
  rw [map_outPunctured_omega, RelativeCohomologyOne.map_map]
  exact B.omega_outFace _ _ fun y ↦ hφout y.1

/-- Two balls with one arc bounded by the same sphere are diffeomorphic. -/
theorem IsUnitBall.isDiffeomorphic {n : ℤ}
    {B B' : DecoratedCobordism (DecoratedSurface.empty r) (gradingSphere r n)}
    (h : B.IsUnitBall) (h' : B'.IsUnitBall) : B.IsDiffeomorphic B' := by
  obtain rfl : n = 0 := h.1
  exact h.isDiffeomorphic_ballArc.symm.trans h'.isDiffeomorphic_ballArc

end Canon.DecoratedCobordism

namespace Canon.IsStatePairing

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}

/-- Composites of balls with one arc with one cobordism have one vector. -/
theorem vector_eq_of_isUnitBall (hP : IsStatePairing P)
    (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
    {n : ℤ} {T : DecoratedSurface r} {B B' : DecoratedCobordism (empty r) (gradingSphere r n)}
    {C : DecoratedCobordism (gradingSphere r n) T} {X X'} (hB : B.IsUnitBall) (hB' : B'.IsUnitBall)
    (h : IsComposite B C X) (h' : IsComposite B' C X') :
    universalSpace.vector (P T) X = universalSpace.vector (P T) X' :=
  hP.vector_eq_of_isDiffeomorphic hZ ((h.of_isDiffeomorphic (hB.isDiffeomorphic hB')
    (isDiffeomorphic_refl C) (isDiffeomorphic_refl X)).isDiffeomorphic h')

end Canon.IsStatePairing

end
