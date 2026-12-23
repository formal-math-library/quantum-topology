/-
Tests for the core circle, the meridian discs and the orientation of the solid torus.
-/
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Published2.SolidTori.Core
import Canon.Published2.SolidTorus.Boundary
import Canon.Published3.Manifold3.SolidTorus
import Canon.Published3.Manifold3.SolidTorus.Basic.Sanity

/-!
# Tests for the core circle, the meridian discs and the orientation of the solid torus

The solid torus retracts onto its core circle, which is not null-homotopic.  The meridian discs are
disjoint and properly embedded; each of them meets the core in its centre, and its boundary is the
meridian `Published2.SolidTorus.meridian` of the boundary torus.  The orientation is the one that
the covering `(t, w) ↦ (exp (i t), w)` preserves.
-/

namespace Published3

namespace SolidTorusSanity

open Set Module Manifold SolidTorusManifoldSanity
open scoped Manifold ContDiff

noncomputable section

/-! ### The core circle and the meridian discs -/

/-- The core circle as a continuous map. -/
def coreMap : C(Circle, SolidTorus) :=
  ⟨SolidTorus.core, ofProd.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- The core circle lies in the interior of the solid torus. -/
theorem core_notMem_boundary (z : Circle) :
    SolidTorus.core z ∉ (𝓡∂ 3).boundary SolidTorus := by
  rw [SolidTorus.core, mk_mem_boundary_iff]
  simp [Published2.ClosedBall.val, Published2.ClosedBall.mk]

/-- The solid torus retracts onto its core circle by deformation: the projection to the circle,
followed by the core, is homotopic to the identity, and the core followed by the projection is the
identity. -/
theorem core_deformation_retract :
    toCircle.comp coreMap = ContinuousMap.id Circle ∧
      (coreMap.comp toCircle).Homotopic (ContinuousMap.id SolidTorus) := by
  refine ⟨rfl, ⟨⟨⟨fun p => SolidTorus.mk (toCircle p.2) (Published2.ClosedBall.mk
    ((p.1 : ℝ) • (ofProd.symm p.2).2.val) ?_), ?_⟩, fun x => ?_, fun x => ?_⟩⟩⟩
  · have h : ‖(ofProd.symm p.2).2.val‖ ≤ 1 := mem_closedBall_zero_iff.1 (ofProd.symm p.2).2.2
    rw [norm_smul, Real.norm_of_nonneg p.1.2.1]
    exact mul_le_one₀ p.1.2.2 (norm_nonneg _) h
  · refine ofProd.continuous.comp ((toCircle.continuous.comp continuous_snd).prodMk
      (Continuous.subtype_mk ?_ _))
    exact (continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp
      ((ofProd.symm.continuous.comp continuous_snd).snd))
  · show SolidTorus.mk _ _ = SolidTorus.mk _ _
    congr 1
    exact Subtype.ext (zero_smul ℝ _)
  · show SolidTorus.mk _ _ = SolidTorus.mk _ _
    congr 1
    exact Subtype.ext (one_smul ℝ _)

/-- The core circle is not null-homotopic, so the solid torus is not simply connected; it is not a
ball. -/
theorem not_nullhomotopic_core : ¬ coreMap.Nullhomotopic := fun ⟨y, h⟩ =>
  Circle.not_nullhomotopic_id ⟨toCircle y, (ContinuousMap.Homotopic.refl toCircle).comp h⟩

/-- The point of the solid torus with the coordinate `w` of the disc in the complex plane. -/
def ofComplex (p : Circle × Metric.closedBall (0 : ℂ) 1) : SolidTorus :=
  SolidTorus.mk p.1 (Published2.ClosedBall.mk (Complex.orthonormalBasisOneI.repr p.2)
    ((LinearIsometryEquiv.norm_map _ _).trans_le (mem_closedBall_zero_iff.1 p.2.2)))

/-- The core circle is the core of the solid torus as a tube around itself. -/
theorem range_core : range SolidTorus.core = Published2.SolidTori.core ofComplex := by
  refine congrArg range (funext fun z => congrArg (SolidTorus.mk z) (Subtype.ext ?_))
  exact (map_zero Complex.orthonormalBasisOneI.repr).symm

/-- The meridian disc over `z` consists of the points of the solid torus over `z`. -/
theorem range_meridianDisc (z : Circle) : range (SolidTorus.meridianDisc z) = toCircle ⁻¹' {z} := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    rfl
  · rintro rfl
    exact ⟨(ofProd.symm x).2, rfl⟩

/-- Meridian discs over different points of the circle are disjoint. -/
theorem disjoint_meridianDisc {z z' : Circle} (h : z ≠ z') :
    Disjoint (range (SolidTorus.meridianDisc z)) (range (SolidTorus.meridianDisc z')) := by
  rw [range_meridianDisc, range_meridianDisc]
  exact (disjoint_singleton.2 h).preimage _

/-- A meridian disc is embedded. -/
theorem isEmbedding_meridianDisc (z : Circle) :
    Topology.IsEmbedding (SolidTorus.meridianDisc z) :=
  ofProd.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkRight z)

/-- It is properly embedded: exactly the points of its boundary circle lie on the boundary of the
solid torus. -/
theorem meridianDisc_mem_boundary_iff (z : Circle) (w : Published2.ClosedBall 2) :
    SolidTorus.meridianDisc z w ∈ (𝓡∂ 3).boundary SolidTorus ↔ ‖w.val‖ = 1 :=
  mk_mem_boundary_iff z w

/-- A meridian disc meets the core circle in exactly one point, the centre of the disc. -/
theorem meridianDisc_eq_core_iff (z z' : Circle) (w : Published2.ClosedBall 2) :
    SolidTorus.meridianDisc z w = SolidTorus.core z' ↔ w.val = 0 ∧ z' = z := by
  constructor
  · intro h
    have h' : (z, w) = (z', Published2.ClosedBall.mk 0 (by simp)) := h
    exact ⟨congrArg (fun p : Circle × Published2.ClosedBall 2 => p.2.val) h',
      (congrArg Prod.fst h').symm⟩
  · rintro ⟨hw, rfl⟩
    show SolidTorus.mk _ _ = SolidTorus.mk _ _
    congr 1
    exact Subtype.ext hw

/-- The boundary of the meridian disc over `z` is the meridian over `z`. -/
theorem range_meridianDisc_inter_boundary (z : Circle) :
    range (SolidTorus.meridianDisc z) ∩ (𝓡∂ 3).boundary SolidTorus =
      range fun u => ofComplex (Published2.SolidTorus.boundaryMap
        (Published2.SolidTorus.meridian z u)) := by
  ext x
  constructor
  · rintro ⟨⟨w, rfl⟩, h⟩
    have h1 : ‖Complex.orthonormalBasisOneI.repr.symm w.val‖ = 1 :=
      (LinearIsometryEquiv.norm_map _ _).trans ((meridianDisc_mem_boundary_iff z w).1 h)
    exact ⟨⟨_, mem_sphere_zero_iff_norm.2 h1⟩, congrArg (SolidTorus.mk z)
      (Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply w.val))⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨_, rfl⟩, (meridianDisc_mem_boundary_iff z _).2
      ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe u))⟩

/-! ### The orientation -/

/-- The covering `(t, w) ↦ (exp (i t), w)` of the solid torus by `ℝ × D²`. -/
def cover (p : ℝ × Published2.ClosedBall 2) : SolidTorus := SolidTorus.mk (Circle.exp p.1) p.2

/-- The covering of the solid torus by `ℝ × D²` preserves orientation, the line being oriented by
increasing numbers. -/
theorem preserves_cover :
    ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).prod
        (Published2.ClosedBall.orientation 2)).Preserves
      SolidTorus.orientation cover := by
  refine (ModelChange.preserves_equiv_comp_iff _ _ fun p => ?_).2
    (Orientation.Preserves.prodMap Surface.preserves_circleExp
      (fun x => (Published2.ClosedBall.orientation 2).preservesAt_id x)
      (fun t => mdifferentiableAt_circleExp t) mdifferentiable_id)
  exact (mdifferentiableAt_circleExp _).prodMap mdifferentiableAt_id

/-- This determines the orientation of the solid torus. -/
theorem preserves_cover_iff (o : Manifold.Orientation (𝓡∂ 3) SolidTorus) :
    ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).prod
        (Published2.ClosedBall.orientation 2)).Preserves
      o cover ↔ o = SolidTorus.orientation := by
  refine ⟨fun h => Orientation.eq_of_preserves_of_surjective (fun x => ?_) h preserves_cover,
    fun h => h ▸ preserves_cover⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective (ofProd.symm x).1
  exact ⟨(t, (ofProd.symm x).2), congrArg (fun z => SolidTorus.mk z (ofProd.symm x).2) ht⟩

/-- Complex conjugation of the circle factor reverses the orientation of the solid torus. -/
theorem reverses_inv : SolidTorus.orientation.Reverses SolidTorus.orientation
    fun x => SolidTorus.mk (ofProd.symm x).1⁻¹ (ofProd.symm x).2 := by
  have hd : MDifferentiable ((𝓡 1).prod (𝓡∂ 2)) ((𝓡 1).prod (𝓡∂ 2))
      (Prod.map (fun z : Circle => z⁻¹) (id : Published2.ClosedBall 2 → _)) :=
    ((contMDiff_inv (𝓡 1) ∞).mdifferentiable (by simp)).prodMap mdifferentiable_id
  refine (ModelChange.reverses_equiv_comp_iff _ _ fun x =>
    (hd _).comp x (ofProd.symm.contMDiff.mdifferentiable (by simp) x)).2
      ((ModelChange.preserves_comp_equiv_symm_iff _ _ hd).2 ?_)
  rw [← Orientation.neg_prod]
  exact Orientation.Preserves.prodMap Surface.reverses_circleOrientation_inv
    (fun x => (Published2.ClosedBall.orientation 2).preservesAt_id x)
    ((contMDiff_inv (𝓡 1) ∞).mdifferentiable (by simp)) mdifferentiable_id

end

end SolidTorusSanity

end Published3
