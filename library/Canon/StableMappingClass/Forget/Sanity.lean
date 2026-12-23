/-
Tests for the homomorphism that forgets marked points.
-/
import Canon.StableMappingClass.Forget
import Canon.Lemmas.StableMappingClass.Forget.Kernel
import Canon.Lemmas.StableMappingClass.Forget.Surjective
import Canon.Lemmas.Surface.PointPush.Centre
import Canon.Lemmas.Surface.PointPush.CentreTrivial
import Canon.Lemmas.Surface.PointPush.Hom
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.TorusShear

/-!
# Tests for `StableMappingClass.forgetMarked`

* The class of a diffeomorphism goes to the class of the same diffeomorphism.
* Forgetting nothing is the identity.
* One point of a connected manifold without boundary can be forgotten onto `Mod(S)`.
* The classes forgotten are the point pushes. For a closed surface of genus at least two pushing
  is injective, so they form the fundamental group and some class other than the identity is
  forgotten; for the torus forgetting is injective.
* On the torus marked at the origin every linear class is reached, and the map is not trivial;
  nor is it with two marked points, which are forgotten together.
* On the annulus the turn that permutes marked points of the core is forgotten with them; the twist
  along the core is not, as the boundary stays fixed.
-/

namespace StableMappingClass.ForgetSanity

open scoped Manifold ContDiff
open Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The class of a diffeomorphism goes to the class of the same diffeomorphism. -/
theorem forgetMarked_mk (P : Set S) (f : Surface.diffeoGroup o P)
    (hf : (f : S ≃ₜ S) ∈ Surface.diffeoGroup o (∅ : Set S)) :
    forgetMarked o P (QuotientGroup.mk f) = QuotientGroup.mk ⟨f, hf⟩ :=
  rfl

/-- With no marked points nothing changes. -/
theorem forgetMarked_empty (φ : Surface.Mod o (∅ : Set S)) : forgetMarked o ∅ φ = φ :=
  QuotientGroup.induction_on φ fun _ => rfl

/-- Pushing the marked point around a loop is forgotten with the point. -/
theorem forgetMarked_pointPush [FiniteDimensional ℝ E] [T2Space S] (x : S)
    (hx : I.IsInteriorPoint x) (γ : FundamentalGroup S x) :
    forgetMarked o {x} (Surface.Mod.pointPush o x hx γ) = 1 := by
  obtain ⟨F, hF, hFs, hF0, h1, -, -, hφ, -⟩ := Surface.Mod.isPointPush_pointPush o x hx γ
  rw [← hφ]
  refine (QuotientGroup.eq_one_iff _).2 ⟨fun t => F (1 - t), fun t => hF _, ?_, ?_, ?_⟩
  · have h : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × S => 1 - p.1) :=
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
    exact hFs.comp (h.prodMk contMDiff_snd)
  · simp
  · simpa using hF0

/-- **Exactness.**  A class is forgotten with the point exactly when it is a push of the point. -/
theorem forgetMarked_eq_one_iff [FiniteDimensional ℝ E] [T2Space S] (x : S)
    (hx : I.IsInteriorPoint x) (φ : Surface.Mod o ({x} : Set S)) :
    forgetMarked o {x} φ = 1 ↔ ∃ γ, Surface.Mod.pointPush o x hx γ = φ := by
  refine ⟨fun h => ?_, fun ⟨γ, hγ⟩ => hγ ▸ forgetMarked_pointPush o x hx γ⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨G, hG, hGs, hG0, hG1⟩ : Surface.SmoothIsotopicThrough I
      (Surface.diffeoGroup o (∅ : Set S)) 1 (f : S ≃ₜ S) :=
    Surface.SmoothIsotopicThrough.symm ((QuotientGroup.eq_one_iff _).1 h)
  let q : Path x x :=
    { toFun := fun s => G s x
      continuous_toFun := hGs.continuous.comp (continuous_subtype_val.prodMk continuous_const)
      source' := by simp [hG0]
      target' := by simp [hG1, Surface.apply_eq_of_mem_diffeoGroup_singleton f.2] }
  have hpush : Surface.Mod.IsPointPush o x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) (QuotientGroup.mk f) :=
    ⟨G, hG, hGs, hG0, hG1 ▸ f.2, q, fun _ => rfl, congrArg QuotientGroup.mk (Subtype.ext hG1),
      rfl⟩
  exact ⟨_, (hpush.eq_pointPush hx).symm⟩

/-- On a connected manifold without boundary every class comes from one fixing the point. -/
theorem forgetMarked_surjective [FiniteDimensional ℝ E] [T2Space S] [BoundarylessManifold I S]
    [PathConnectedSpace S] (x : S) : Function.Surjective (forgetMarked o ({x} : Set S)) :=
  forgetMarked_singleton_surjective o x

end General

/-- Every linear mapping class of the torus is the image of a class fixing the origin. -/
theorem exists_forgetMarked_eq_modHom (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ φ : Surface.Mod Surface.torusOrientation ({(1, 1)} : Set (Circle × Circle)),
      forgetMarked Surface.torusOrientation {((1 : Circle), (1 : Circle))} φ =
        Torus.modHom Surface.torusOrientation A := by
  refine ⟨QuotientGroup.mk ⟨(Torus.slDiffeo Surface.torusOrientation A :
    Circle × Circle ≃ₜ Circle × Circle),
      (Torus.slDiffeo Surface.torusOrientation A).2.1, ?_⟩, rfl⟩
  change (Torus.slDiffeo Surface.torusOrientation A : Circle × Circle ≃ₜ Circle × Circle) ''
    {((1 : Circle), (1 : Circle))} = {((1 : Circle), (1 : Circle))}
  rw [image_singleton, Torus.slDiffeo_apply]
  simp

/-- Forgetting the origin of the torus is not the trivial homomorphism. -/
theorem forgetMarked_torus_ne_one :
    ∃ φ : Surface.Mod Surface.torusOrientation ({(1, 1)} : Set (Circle × Circle)),
      forgetMarked Surface.torusOrientation {((1 : Circle), (1 : Circle))} φ ≠ 1 := by
  obtain ⟨φ, hφ⟩ := exists_forgetMarked_eq_modHom Torus.twistMatrix
  refine ⟨φ, fun h => Torus.twistMatrix_pow_ne_one one_ne_zero ?_⟩
  rw [pow_one]
  exact Torus.modHom_injective Surface.torusOrientation (by rw [← hφ, h, map_one])

/-- Two points are forgotten together: on the torus marked at `(1, 1)` and `(-1, 1)` the map is
not the trivial homomorphism. -/
theorem forgetMarked_two_points_ne_one :
    ∃ φ : Surface.Mod Surface.torusOrientation
        ({(1, 1), (Circle.exp Real.pi, 1)} : Set (Circle × Circle)),
      forgetMarked Surface.torusOrientation {(1, 1), (Circle.exp Real.pi, 1)} φ ≠ 1 := by
  refine ⟨QuotientGroup.mk ⟨(Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix :
    Circle × Circle ≃ₜ Circle × Circle),
      (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix).2.1, ?_⟩,
    fun h => Torus.twistMatrix_pow_ne_one one_ne_zero ?_⟩
  · change (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix :
      Circle × Circle ≃ₜ Circle × Circle) '' {(1, 1), (Circle.exp Real.pi, 1)} =
        {(1, 1), (Circle.exp Real.pi, 1)}
    rw [image_insert_eq, image_singleton, Torus.slDiffeo_apply, Torus.slDiffeo_apply]
    simp [Torus.twistMatrix]
  · rw [pow_one]
    exact Torus.modHom_injective Surface.torusOrientation (by rw [map_one]; exact h)

section Annulus

open Surface.AnnulusSpin Surface.AnnulusTwist

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))

/-- On the annulus with `n` marked points on its core the turn by one `n`-th, which permutes them,
has infinite order.  It is forgotten with the points. -/
theorem forgetMarked_spin {n : ℕ} (hn : n ≠ 0) :
    ∃ φ : Surface.Mod o (marked n), ¬ IsOfFinOrder φ ∧ forgetMarked o (marked n) φ = 1 := by
  refine ⟨_, not_isOfFinOrder_mk_spin o hn, (QuotientGroup.eq_one_iff _).2
    ⟨fun r => spin ((1 - r) * (1 / n)), fun r => ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨⟨rotation_mem_orientationPreserving o (contDiff_const.mul contDiff_bump), fun _ hp =>
      rotation_apply_of_mem_boundary ?_ ?_ hp⟩, image_empty _⟩
    · change Circle.exp (2 * Real.pi * ((1 - r) * (1 / n)) * bump 0) = 1
      rw [bump_of_le (by norm_num), mul_zero, Circle.exp_zero]
    · change Circle.exp (2 * Real.pi * ((1 - r) * (1 / n)) * bump 1) = 1
      rw [bump_of_ge (by norm_num), mul_zero, Circle.exp_zero]
  · exact contMDiff_rotation_joint
      (Φ := fun r => ⟨fun t => 2 * Real.pi * ((1 - r) * (1 / n)) * bump t,
        continuous_const.mul contDiff_bump.continuous⟩) <|
          (contDiff_const.mul ((contDiff_const.sub contDiff_fst).mul contDiff_const)).mul
            (contDiff_bump.comp contDiff_snd)
  · simp
  · refine rotation_eq_one fun t => ?_
    simp

/-- The twist along the core keeps the points of the boundary. -/
theorem twist_mem_diffeoGroup_boundary :
    twist 1 ∈ Surface.diffeoGroup o {((1 : Circle), (⊥ : Icc (0 : ℝ) 1))} := by
  refine ⟨(twist_one_mem_diffeoGroup o).1, ?_⟩
  change twist 1 '' {_} = {_}
  rw [image_singleton, twist_apply, profile_of_le (by simp), mul_zero, Circle.exp_zero, mul_one]

/-- A marked point may lie on the boundary, and the boundary stays fixed when it is forgotten: the
twist along the core of the annulus keeps its infinite order. -/
theorem forgetMarked_twist : ¬ IsOfFinOrder
    (forgetMarked o {((1 : Circle), (⊥ : Icc (0 : ℝ) 1))}
      (QuotientGroup.mk ⟨twist 1, twist_mem_diffeoGroup_boundary o⟩)) :=
  not_isOfFinOrder_mk_twist o

end Annulus

/-- For a closed surface of genus at least two pushing the point is injective. -/
theorem pointPush_injective {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (x : S) (hx : (𝓡 2).IsInteriorPoint x) :
    Function.Injective (Surface.Mod.pointPush o x hx) := by
  change Function.Injective (Surface.Mod.pointPushHom o x hx)
  refine (injective_iff_map_eq_one _).2 fun γ hγ => ?_
  obtain ⟨F, -, hFs, hF0, hF1, q, hq, hφ, hc0⟩ := Surface.Mod.isPointPush_pointPush o x hx γ
  have hc := Surface.PointPush.fromPath_mem_center_of_isotopy o hFs hF0 hq
    (Surface.Mod.mk_eq_mk_iff.1 ((hφ.trans hγ).trans (QuotientGroup.mk_one _).symm))
  rw [hc0, hS.center_fundamentalGroup_eq_bot (by omega) x, Subgroup.mem_bot] at hc
  exact hc

/-- For a closed surface of genus at least two the classes forgotten form the fundamental group. -/
theorem nonempty_ker_mulEquiv {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (x : S) : Nonempty (FundamentalGroup S x ≃* (forgetMarked o {x}).ker) := by
  have hx : (𝓡 2).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  refine ⟨(MonoidHom.ofInjective (f := Surface.Mod.pointPushHom o x hx)
    (pointPush_injective o hS hg x hx)).trans (MulEquiv.subgroupCongr ?_)⟩
  ext φ
  exact ((forgetMarked_eq_one_iff o x hx φ).symm.trans MonoidHom.mem_ker.symm)

/-- For a closed surface of genus at least two forgetting a point is not injective. -/
theorem forgetMarked_not_injective {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (x : S) : ¬ Function.Injective (forgetMarked o ({x} : Set S)) := fun h => by
  obtain ⟨γ, hγ⟩ := exists_pointPush_ne_one o hS hg x
  exact hγ (h (by rw [forgetMarked_pointPush, map_one]))

/-- For the torus with one marked point forgetting is injective: pushes are trivial there. -/
theorem forgetMarked_torus_injective :
    Function.Injective
      (forgetMarked Surface.torusOrientation ({(1, 1)} : Set (Circle × Circle))) := by
  refine (injective_iff_map_eq_one _).2 fun φ hφ => ?_
  obtain ⟨γ, rfl⟩ := (forgetMarked_eq_one_iff Surface.torusOrientation
    ((1 : Circle), (1 : Circle))
    BoundarylessManifold.isInteriorPoint φ).1 hφ
  exact Surface.Mod.pointPush_torus _ _ γ

end StableMappingClass.ForgetSanity
