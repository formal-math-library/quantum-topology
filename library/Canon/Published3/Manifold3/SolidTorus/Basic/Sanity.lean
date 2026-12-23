/-
Tests for the solid torus as a manifold.
-/
import Canon.Lemmas.Links2.Manifold.ClosedBallCollar
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.Published2.StandardSolidTorus.Sanity
import Canon.Published3.Manifold3.SolidTorus.Basic
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# Tests for the solid torus

The solid torus is the product of the circle and the disc, with the smooth structure of the product.
Its boundary is the torus of the points `(z, w)` with `|w| = 1`, and its interior is the open solid
torus `S¹ × ℝ²`.  The tube of constant thickness around a round circle in `ℝ³` is a solid torus; the
closed ball and the torus are not.  A closed curve in the solid torus is determined up to homotopy
by the number of its turns around the circle.
-/

namespace Published3

namespace SolidTorusManifoldSanity

open Set Manifold Topology
open scoped Manifold ContDiff

noncomputable section

/-- The identity, as a diffeomorphism from the product of the circle and the disc, with Mathlib's
smooth structure of a product, onto the solid torus. -/
def ofProd : (Circle × Published2.ClosedBall 2) ≃ₘ⟮(𝓡 1).prod (𝓡∂ 2), 𝓡∂ 3⟯ SolidTorus :=
  EuclideanProdOverHalfSpace.diffeomorph solidTorusCoordinates solidTorusCoordinates_inr_zero _ ∞

/-- The solid torus is diffeomorphic to the product of the circle and the disc. -/
theorem exists_diffeomorph_prod :
    ∃ e : (Circle × Published2.ClosedBall 2) ≃ₘ⟮(𝓡 1).prod (𝓡∂ 2), 𝓡∂ 3⟯ SolidTorus,
      ∀ z w, e (z, w) = SolidTorus.mk z w :=
  ⟨ofProd, fun _ _ => rfl⟩

/-- Every point of the solid torus is a pair of a point of the circle and a point of the disc. -/
theorem exists_eq_mk (x : SolidTorus) : ∃ z w, SolidTorus.mk z w = x :=
  ⟨(ofProd.symm x).1, (ofProd.symm x).2, rfl⟩

/-- The solid torus is compact. -/
theorem compactSpace : CompactSpace SolidTorus :=
  ofProd.toHomeomorph.compactSpace

/-- The boundary of the solid torus is the torus `S¹ × S¹`. -/
theorem mk_mem_boundary_iff (z : Circle) (w : Published2.ClosedBall 2) :
    SolidTorus.mk z w ∈ (𝓡∂ 3).boundary SolidTorus ↔ ‖w.val‖ = 1 := by
  rw [EuclideanProdOverHalfSpace.boundary_eq, ModelWithCorners.boundary_of_boundaryless_left,
    ← Published2.ClosedBall.isBoundaryPoint_iff]
  constructor
  · rintro ⟨p, hp, h⟩
    have h' : p = (z, w) := h
    exact (h' ▸ hp : (z, w) ∈ Set.prod univ ((𝓡∂ 2).boundary (Published2.ClosedBall 2))).2
  · exact fun h => ⟨(z, w), ⟨mem_univ _, h⟩, rfl⟩

/-- **The interior of the solid torus is the open solid torus** `S¹ × ℝ²`: there are smooth maps `f`
and `g` between the two, inverse to each other, that keep the circle factor. -/
theorem exists_diffeomorph_interior :
    ∃ (f : _root_.SolidTorus → SolidTorus) (g : SolidTorus → _root_.SolidTorus),
      ContMDiff _root_.SolidTorus.model (𝓡∂ 3) ∞ f ∧
      ContMDiffOn (𝓡∂ 3) _root_.SolidTorus.model ∞ g ((𝓡∂ 3).interior SolidTorus) ∧
      (∀ x, f x ∈ (𝓡∂ 3).interior SolidTorus ∧ g (f x) = x) ∧
      (∀ y ∈ (𝓡∂ 3).interior SolidTorus, f (g y) = y) ∧ ∀ z w, (g (SolidTorus.mk z w)).1 = z := by
  let b := OpenPartialHomeomorph.univUnitBall (E := EuclideanSpace ℝ (Fin 2))
  have hb : ∀ v, ‖b v‖ < 1 := fun v => mem_ball_zero_iff.1 (b.map_source (mem_univ v))
  let u (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![v.1, v.2]
  let u' (v : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (v 0, v 1)
  have hint : ∀ z w, SolidTorus.mk z w ∈ (𝓡∂ 3).interior SolidTorus ↔ ‖w.val‖ < 1 := by
    intro z w
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mk_mem_boundary_iff]
    exact ⟨fun h => (mem_closedBall_zero_iff.1 w.2).lt_of_ne h, fun h => h.ne⟩
  refine ⟨fun x => SolidTorus.mk x.1 (Published2.ClosedBall.mk (b (u x.2)) (hb _).le),
    fun y => ((ofProd.symm y).1, u' (b.symm (ofProd.symm y).2.val)), ?_, ?_, fun x => ⟨?_, ?_⟩,
    fun y hy => ?_, fun z w => rfl⟩
  · have hu : ContDiff ℝ ∞ u := (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.2 fun i => by
      fin_cases i
      · exact contDiff_fst
      · exact contDiff_snd)
    exact ofProd.contMDiff.comp (contMDiff_fst.prodMk
      (Published2.ClosedBall.isSmoothDomain.contMDiff_of_comp
        ((OpenPartialHomeomorph.contDiff_univUnitBall.comp hu).contMDiff.comp contMDiff_snd)))
  · have hu' : ContDiff ℝ ∞ u' := by fun_prop
    have hw : ContMDiff (𝓡∂ 3) (𝓡 2) ∞ fun y => (ofProd.symm y).2.val :=
      Published2.ClosedBall.isSmoothDomain.contMDiff.comp
        (contMDiff_snd.comp ofProd.symm.contMDiff)
    refine (contMDiff_fst.comp ofProd.symm.contMDiff).contMDiffOn.prodMk
      ((hu'.comp_contDiffOn OpenPartialHomeomorph.contDiffOn_univUnitBall_symm).contMDiffOn.comp
        hw.contMDiffOn fun y hy => ?_)
    exact mem_ball_zero_iff.2 ((hint (ofProd.symm y).1 (ofProd.symm y).2).1 hy)
  · exact (hint _ _).2 (hb _)
  · exact congrArg (fun v => (x.1, u' v)) (b.left_inv (mem_univ (u x.2)))
  · have huu' : ∀ v, u (u' v) = v := fun v => by
      ext i
      fin_cases i <;> rfl
    have h : b (u (u' (b.symm (ofProd.symm y).2.val))) = (ofProd.symm y).2.val := by
      rw [huu']
      exact b.right_inv (mem_ball_zero_iff.2 ((hint (ofProd.symm y).1 (ofProd.symm y).2).1 hy))
    exact congrArg (SolidTorus.mk (ofProd.symm y).1) (Subtype.ext h)

/-- The closed unit disc of the complex plane is that of `ℝ²`. -/
private def disc : Metric.closedBall (0 : ℂ) 1 ≃ₜ Published2.ClosedBall 2 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun w =>
    mem_closedBall_zero_iff.trans (Iff.trans
      (congrArg (· ≤ 1) (Complex.orthonormalBasisOneI.repr.norm_map w).symm).to_iff
      mem_closedBall_zero_iff.symm)

/-- **The tube** of radius `r` around a circle of radius `R > r` in `ℝ³` is a solid torus. -/
theorem nonempty_homeomorph_standardSolidTorus {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    Nonempty (SolidTorus ≃ₜ Published2.StandardSolidTorus.solidTorus R r) := by
  obtain ⟨ν, hν, hrange⟩ := Published2.StandardSolidTorusSanity.exists_isTube hr hR
  exact ⟨(ofProd.symm.toHomeomorph.trans ((Homeomorph.refl Circle).prodCongr disc.symm)).trans
    (hν.1.toHomeomorph.trans (Homeomorph.setCongr hrange))⟩

/-- The projection of the solid torus to the circle. -/
def toCircle : C(SolidTorus, Circle) := ⟨fun x => (ofProd.symm x).1, ofProd.symm.continuous.fst⟩

private theorem contractibleSpace_closedBall (n : ℕ) :
    ContractibleSpace (Published2.ClosedBall n) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace ⟨0, by simp⟩

/-- Two closed curves in the solid torus are homotopic exactly when they turn equally often around
the circle. -/
theorem homotopic_iff_degree_eq (f g : C(Circle, SolidTorus)) :
    f.Homotopic g ↔ Circle.degree (toCircle.comp f) = Circle.degree (toCircle.comp g) := by
  have := contractibleSpace_closedBall 2
  obtain ⟨y, hy⟩ := id_nullhomotopic (Published2.ClosedBall 2)
  let p₂ : C(SolidTorus, Published2.ClosedBall 2) :=
    ⟨fun x => (ofProd.symm x).2, ofProd.symm.continuous.snd⟩
  let mk : C(Circle × Published2.ClosedBall 2, SolidTorus) := ⟨ofProd, ofProd.continuous⟩
  refine ⟨fun h => Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp h),
    fun h => ?_⟩
  have h1 : (p₂.comp f).Homotopic (p₂.comp g) :=
    (hy.comp (.refl (p₂.comp f))).trans (hy.comp (.refl (p₂.comp g))).symm
  exact (ContinuousMap.Homotopic.refl mk).comp ((Circle.homotopic_of_degree_eq h).prodMk h1)

/-- The closed three-dimensional ball is not a solid torus. -/
theorem isEmpty_homeomorph_closedBall : IsEmpty (SolidTorus ≃ₜ Published2.ClosedBall 3) := by
  have : Nonempty (Published2.ClosedBall 2) := ⟨Published2.ClosedBall.mk 0 (by simp)⟩
  refine ⟨fun e => Circle.not_simplyConnectedSpace_prod (Published2.ClosedBall 2) ?_⟩
  have := contractibleSpace_closedBall 3
  have := ((Homeomorph.prodComm _ _).trans (ofProd.toHomeomorph.trans e)).contractibleSpace
  infer_instance

/-- The torus is not a solid torus: every closed curve in a solid torus is homotopic to a power of
one curve, and no curve on the torus has both factors among its powers. -/
theorem isEmpty_homeomorph_torus : IsEmpty (SolidTorus ≃ₜ Circle × Circle) := by
  refine ⟨fun e => ?_⟩
  let e₁ : C(SolidTorus, Circle × Circle) := e
  let e₂ : C(Circle × Circle, SolidTorus) := e.symm
  let core : C(Circle, SolidTorus) :=
    ⟨fun z => SolidTorus.mk z (Published2.ClosedBall.mk 0 (by simp)),
      ofProd.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have key (f : C(Circle, Circle × Circle)) : ∃ n : ℤ, ∀ q : C(Circle × Circle, Circle),
      Circle.degree (q.comp f) = Circle.degree (q.comp (e₁.comp core)) * n := by
    refine ⟨Circle.degree (toCircle.comp (e₂.comp f)), fun q => ?_⟩
    have h := (homotopic_iff_degree_eq (e₂.comp f)
      (core.comp ⟨fun z => z ^ Circle.degree (toCircle.comp (e₂.comp f)), continuous_zpow _⟩)).2
      (Circle.degree_zpow _).symm
    have h1 := Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl (q.comp e₁)).comp h)
    have h2 : (q.comp e₁).comp (e₂.comp f) = q.comp f :=
      ContinuousMap.ext fun z => congrArg q (e.apply_symm_apply (f z))
    have h3 := Circle.degree_comp (q.comp (e₁.comp core))
      ⟨fun z => z ^ Circle.degree (toCircle.comp (e₂.comp f)), continuous_zpow _⟩
    rw [Circle.degree_zpow] at h3
    rw [← h2, h1, ← h3]
    rfl
  obtain ⟨m, hm⟩ := key ((ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle 1))
  obtain ⟨n, hn⟩ := key ((ContinuousMap.const Circle 1).prodMk (ContinuousMap.id Circle))
  have h1 := Circle.degree_id.symm.trans (hm ContinuousMap.fst)
  have h2 := (Circle.degree_const 1).symm.trans (hm ContinuousMap.snd)
  have h3 := Circle.degree_id.symm.trans (hn ContinuousMap.snd)
  rcases mul_eq_zero.1 h2.symm with h | h
  · rw [h, zero_mul] at h3
    exact one_ne_zero h3
  · rw [h, mul_zero] at h1
    exact one_ne_zero h1

end

end SolidTorusManifoldSanity

end Published3
