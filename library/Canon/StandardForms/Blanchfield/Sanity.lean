/-
Tests of curve classes, linking numbers of classes and positive push-offs in the 3-sphere.
-/
import Canon.StandardForms.Blanchfield
import Canon.Knot.GordonLitherlandForm
import Canon.Knot.Seifert.Sanity
import Canon.Knot.Standard
import Canon.Lemmas.GordonLitherland.BasedForm
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Knot.VerticalLinking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.LoopChain
import Canon.Lemmas.SingularHomology.LoopSimplex
import Canon.Lemmas.StandardForms.Blanchfield.CurveClass
import Canon.Lemmas.StandardForms.Blanchfield.Linking
import Canon.Lemmas.StandardForms.Blanchfield.PushOff
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Tests of the data behind a Seifert matrix in the 3-sphere

* The class of a curve is that of its loop in the Hurewicz map; it is natural and homotopy
  invariant, and for a subset of `ℝ³` it is the class used by the Gordon–Litherland form.
* Two smooth closed curves in disjoint sets have a linking number; every Seifert surface has a
  positive push-off.
* The plane unit circle and the vertical circle round `(1, 0, 0)`, seen in the sphere, have
  linking number `-1`; classes of sets that meet have none.
* On the half great 2-sphere `x₃ = 0`, `x₂ ≥ 0` bounded by the great circle `(cos t, sin t, 0, 0)`
  the displacement towards `x₃ > 0` is a positive push-off, and every positive push-off moves the
  point `(1, 0, 0, 0)` to that side, so the displacement towards `x₃ < 0` is none; a set that is
  no Seifert surface has none.
-/

namespace StandardForms.Blanchfield.Sanity

open CategoryTheory AlgebraicTopology Metric
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of a curve is that of the chain that runs once round it. -/
theorem curveClass_eq_cycleClass_loopChain (c : C(Circle, X)) :
    curveClass c = cycleClass ℤ (singularChainComplexB ℤ X) 1
      ((singularChainLinearEquivFinsupp ℤ X 1).symm (loopChain c)) :=
  curveClass_eq c

/-- **Hurewicz.**  The class of a curve is the Hurewicz class of any loop that represents it. -/
theorem curveClass_eq_loopClass {x : X} {g : FundamentalGroup X x} {c : C(Circle, X)}
    (hg : FundamentalGroup.RepresentsLoop g c) :
    curveClass c = Hurewicz.loopClass (coeffEquiv.{0} ℤ) x (Additive.ofMul g) := by
  rw [curveClass_eq_cycleClass_loopChain]
  exact cycleClass_loopChain hg

/-- On subsets of `ℝ³` it is the class of a curve used by the Gordon–Litherland form. -/
theorem curveClass_eq_gordonLitherland {F : Set (EuclideanSpace ℝ (Fin 3))} (a : C(Circle, F)) :
    curveClass a = Knot.IsGordonLitherlandForm.curveClass a := by
  rw [curveClass_eq_loopClass (FundamentalGroup.representsLoop_circleClass a),
    Knot.GordonLitherland.curveClass_eq_of_representsLoop
      (FundamentalGroup.representsLoop_circleClass a)]

/-- A map carries the class of a curve to the class of the image curve. -/
theorem map_curveClass (f : C(X, Y)) (c : C(Circle, X)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom f)).hom (curveClass c) = curveClass (f.comp c) :=
  homologyMap_curveClass f c

/-- Homotopic curves have the same class. -/
theorem curveClass_eq_of_homotopic {c c' : C(Circle, X)} (h : c.Homotopic c') :
    curveClass c = curveClass c' :=
  Circle.cycleClass_comp_loopSimplex_eq_of_homotopic ℤ h

/-- **Generator.**  The class of the circle run once counterclockwise is the generator `1` of
`H₁(S¹; ℤ) ≅ ℤ`. -/
theorem circleHomologyOneEquiv_curveClass_id :
    Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (curveClass (ContinuousMap.id Circle)) =
      1 := by
  rw [curveClass_eq_loopClass
    (FundamentalGroup.representsLoop_circleClass (ContinuousMap.id Circle))]
  refine (Hurewicz.circleHomologyOneEquiv_loopClass _ _ _).trans ?_
  erw [Circle.fundamentalGroupEquiv_circleClass_id]
  rfl

/-- A constant curve has class zero. -/
theorem curveClass_const (x : X) : curveClass (ContinuousMap.const Circle x) = 0 := by
  have h : FundamentalGroup.RepresentsLoop (1 : FundamentalGroup X x)
      (ContinuousMap.const Circle x) := ⟨Path.refl x,
        (map_one (FundamentalGroup.fundamentalGroupMulEquivOfPath _)).trans rfl⟩
  rw [curveClass_eq_loopClass h, ofMul_one, map_zero]

/-- The great circle `(cos t, sin t, 0, 0)` of the sphere, as a set. -/
def circleSet : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Set.range fun t : ℝ => Knot.stereoInv (Knot.unknotCurve t)

/-- The image in the sphere of the vertical circle round `(1, 0, 0)`, as a set. -/
def verticalSet : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Set.range fun t : ℝ => Knot.stereoInv (Knot.xzCircle 1 t)

/-- A closed curve of `ℝ³` seen in the sphere, as a curve in its image. -/
def imageCurve {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : Continuous x)
    (hp : Function.Periodic x (2 * Real.pi)) :
    C(Circle, Set.range fun t => Knot.stereoInv (x t)) where
  toFun z := ⟨Knot.stereoInv (x (Complex.arg z)), ⟨_, rfl⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Knot.continuous_stereoInv.comp ?_) _
    have hq : Topology.IsQuotientMap Circle.exp := Circle.isCoveringMap_exp.isQuotientMap fun z =>
      ⟨_, Circle.exp_arg z⟩
    rw [hq.continuous_iff]
    refine hx.congr fun s => ?_
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s)).symm
    show x s = x (Complex.arg (Circle.exp s : ℂ))
    calc x s = x (Complex.arg (Circle.exp s : ℂ) + m * (2 * Real.pi)) := congrArg x hm
      _ = x (Complex.arg (Circle.exp s : ℂ)) := hp.int_mul m _

/-- The curve in the image, read along the parameter. -/
theorem imageCurve_exp {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : Continuous x)
    (hp : Function.Periodic x (2 * Real.pi)) (s : ℝ) :
    (imageCurve hx hp (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (x s) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp s)).symm
  show Knot.stereoInv (x (Complex.arg (Circle.exp s : ℂ))) = Knot.stereoInv (x s)
  conv_rhs => rw [hm]
  exact congrArg Knot.stereoInv (hp.int_mul m _).symm

/-- **Value.**  The plane unit circle and the vertical circle round `(1, 0, 0)`, the Hopf link of
the source of `Knot.curveLinkingNumber`, have linking number `-1` in the sphere. -/
theorem isLinkingNumber_hopf :
    IsLinkingNumber (A := verticalSet) (B := circleSet)
      (curveClass (imageCurve (Knot.contDiff_xzCircle 1).continuous (Knot.periodic_xzCircle 1)))
      (curveClass (imageCurve Knot.contDiff_unknotCurve.continuous Knot.periodic_unknotCurve))
      (-1) := by
  have hne : Disjoint verticalSet circleSet := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    have h := Knot.stereoInv_injective ht.symm
    have h0 : 1 + Real.cos s = Real.cos t := by
      simpa [Knot.xzCircle, Knot.unknotCurve] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 : 0 = Real.sin t := by
      simpa [Knot.xzCircle, Knot.unknotCurve] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 : Real.sin s = 0 := by
      simpa [Knot.xzCircle, Knot.unknotCurve] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    have hs := Real.cos_sq_add_sin_sq s
    have ht' := Real.cos_sq_add_sin_sq t
    rw [← h1] at ht'
    rw [h2] at hs
    rcases sq_eq_one_iff.1 (show Real.cos t ^ 2 = 1 by linarith) with e | e <;>
      rcases sq_eq_one_iff.1 (show Real.cos s ^ 2 = 1 by linarith) with e' | e' <;> linarith
  refine .of_curves hne (LinearIsometryEquiv.refl ℝ _) (Knot.xzCircle 1) Knot.unknotCurve _ _
    (by simp) (Knot.contDiff_xzCircle 1) Knot.contDiff_unknotCurve (fun s => ?_) (fun s => ?_)
    rfl rfl ?_
  · rw [LinearIsometryEquiv.coe_refl, id_eq]
    exact congrArg Subtype.val (imageCurve_exp _ _ s)
  · rw [LinearIsometryEquiv.coe_refl, id_eq]
    exact congrArg Subtype.val (imageCurve_exp _ _ s)
  · have h := Knot.curveLinkingNumber_xzCircle_vertical 1 (δ := 0) (by norm_num)
    simpa using h.symm

/-- **Single-valued.**  Two classes have at most one linking number: it depends neither on the
curves that represent them nor on the rotation. -/
theorem isLinkingNumber_unique {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of A)}
    {b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of B)} {m n : ℤ} (hm : IsLinkingNumber a b m) (hn : IsLinkingNumber a b n) :
    m = n :=
  hm.unique hn

/-- **Symmetry.**  The linking number does not depend on the order of the two classes. -/
theorem isLinkingNumber_symm {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of A)}
    {b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of B)} {n : ℤ} (h : IsLinkingNumber a b n) : IsLinkingNumber b a n := by
  obtain ⟨hAB, p, q, α, β, m, hαa, hβb, hm, rfl⟩ := h
  refine ⟨hAB.symm, q, p, β, α, fun j i => m i j, hβb, hαa, fun j i => ?_, Finset.sum_comm⟩
  obtain ⟨R, x, y, hR, hx, hy, hα, hβ, he⟩ := hm i j
  refine ⟨R, y, x, hR, hy, hx, hβ, hα, he.trans ?_⟩
  have hne : ∀ s t, x s ≠ y t := fun s t e => by
    have h1 : (α i (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = β j (Circle.exp t) :=
      Subtype.ext (by rw [hα, hβ, e])
    exact Set.disjoint_left.1 hAB (α i (Circle.exp s)).2 (h1 ▸ (β j (Circle.exp t)).2)
  rw [Knot.curveLinkingNumber, Knot.curveLinkingNumber,
    Knot.linkingIntegral_symm (hx.of_le (by simp)) (hy.of_le (by simp)) hne]

/-- The Hopf link has linking number `-1` and no other. -/
theorem isLinkingNumber_hopf_iff (n : ℤ) :
    IsLinkingNumber (A := verticalSet) (B := circleSet)
      (curveClass (imageCurve (Knot.contDiff_xzCircle 1).continuous (Knot.periodic_xzCircle 1)))
      (curveClass (imageCurve Knot.contDiff_unknotCurve.continuous Knot.periodic_unknotCurve))
      n ↔ n = -1 :=
  ⟨fun h => isLinkingNumber_unique h isLinkingNumber_hopf, fun h => h ▸ isLinkingNumber_hopf⟩

/-- Two smooth closed curves in disjoint sets of the sphere are curves of one rotated chart. -/
theorem exists_rotation_chart_pair {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hAB : Disjoint A B) (α : C(Circle, A)) (β : C(Circle, B))
    (hα : ContDiff ℝ ∞ fun s : ℝ =>
      ((α (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
    (hβ : ContDiff ℝ ∞ fun s : ℝ =>
      ((β (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) :
    ∃ (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (x y : ℝ → EuclideanSpace ℝ (Fin 3)),
      LinearMap.det (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
        = 1 ∧
      ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧
      (∀ s, ((α (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = R (Knot.stereoInv (x s))) ∧
      ∀ s, ((β (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = R (Knot.stereoInv (y s)) := by
  let a := fun s : ℝ =>
    ((α (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
  let b := fun s : ℝ =>
    ((β (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
  have hdim : dimH (Set.range (fun p : ℝ × ℝ => p.1 • a p.2) ∪
      Set.range (fun p : ℝ × ℝ => p.1 • b p.2)) <
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ENNReal) := by
    rw [dimH_union]
    refine max_lt ?_ ?_ <;> refine lt_of_le_of_lt (ContDiff.dimH_range_le ?_) ?_
    · exact contDiff_fst.smul ((hα.of_le (by simp)).comp contDiff_snd)
    · simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
      norm_num
    · exact contDiff_fst.smul ((hβ.of_le (by simp)).comp contDiff_snd)
    · simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
      norm_num
  obtain ⟨z, hz, -⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_dist_lt 0 one_pos
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_range, not_exists] at hz
  have hz0 : z ≠ 0 := fun h => hz.1 (0, 0) (by simp [h])
  let q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨‖z‖⁻¹ • z, by simp [norm_smul, hz0]⟩
  obtain ⟨R, hR, hRq⟩ := exists_rotation_pole q
  have hne : ∀ u : EuclideanSpace ℝ (Fin 4), (∀ r : ℝ, r • u ≠ z) → ‖u‖ = 1 →
      (R.symm u) 3 ≠ 1 := by
    intro u hu hu1 h3
    refine hu ‖z‖ ?_
    have h := Knot.norm_sq_eq_sum_four (R.symm u)
    rw [LinearIsometryEquiv.norm_map, hu1, h3] at h
    have e0 : (R.symm u) 0 = 0 := by nlinarith
    have e1 : (R.symm u) 1 = 0 := by nlinarith
    have e2 : (R.symm u) 2 = 0 := by nlinarith
    have e : R.symm u = EuclideanSpace.single 3 1 := by
      ext i
      fin_cases i <;> simp [e0, e1, e2, h3]
    rw [← R.apply_symm_apply u, e, hRq]
    simp [q, hz0]
  have hna : ∀ s, (R.symm (a s)) 3 ≠ 1 :=
    fun s => hne _ (fun r h => hz.1 (r, s) h) (norm_eq_of_mem_sphere _)
  have hnb : ∀ s, (R.symm (b s)) 3 ≠ 1 :=
    fun s => hne _ (fun r h => hz.2 (r, s) h) (norm_eq_of_mem_sphere _)
  refine ⟨R, fun s => Knot.stereoProj (R.symm (a s)), fun s => Knot.stereoProj (R.symm (b s)), hR,
    Knot.contDiffOn_stereoProj.comp_contDiff (R.symm.contDiff.comp hα) hna,
    Knot.contDiffOn_stereoProj.comp_contDiff (R.symm.contDiff.comp hβ) hnb,
    fun s => ?_, fun s => ?_⟩
  · rw [Knot.stereoInv_stereoProj ((R.symm.norm_map _).trans (norm_eq_of_mem_sphere _)) (hna s)]
    exact (R.apply_symm_apply _).symm
  · rw [Knot.stereoInv_stereoProj ((R.symm.norm_map _).trans (norm_eq_of_mem_sphere _)) (hnb s)]
    exact (R.apply_symm_apply _).symm

/-- **Existence.**  Smooth closed curves in disjoint sets of the sphere have a linking number. -/
theorem exists_isLinkingNumber {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hAB : Disjoint A B) (α : C(Circle, A)) (β : C(Circle, B))
    (hα : ContDiff ℝ ∞ fun s : ℝ =>
      ((α (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
    (hβ : ContDiff ℝ ∞ fun s : ℝ =>
      ((β (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) :
    ∃ n : ℤ, IsLinkingNumber (curveClass α) (curveClass β) n := by
  obtain ⟨R, x, y, hR, hx, hy, hα', hβ'⟩ := exists_rotation_chart_pair hAB α β hα hβ
  exact ⟨_, .of_curves hAB R x y α β hR hx hy hα' hβ' rfl rfl rfl⟩

/-- For a link of `ℝ³` seen in the sphere, the linking number of the classes of two components is
`Knot.Link.sphereLinkingNumber`. -/
theorem isLinkingNumber_components {n : ℕ} (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {i j : Fin n} (hij : i ≠ j) :
    IsLinkingNumber (A := Set.range fun t => Knot.stereoInv (k i t))
      (B := Set.range fun t => Knot.stereoInv (k j t))
      (curveClass (imageCurve (k.contDiff i).continuous (k.periodic i)))
      (curveClass (imageCurve (k.contDiff j).continuous (k.periodic j)))
      (k.toSphere.sphereLinkingNumber i j) := by
  refine .of_curves ?_ (LinearIsometryEquiv.refl ℝ _) (k i) (k j) _ _ (by simp) (k.contDiff i)
    (k.contDiff j) (fun s => ?_) (fun s => ?_) rfl rfl ?_
  · rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (k.injective (Knot.stereoInv_injective ht.symm)).1
  · rw [LinearIsometryEquiv.coe_refl, id_eq]
    exact congrArg Subtype.val (imageCurve_exp _ _ s)
  · rw [LinearIsometryEquiv.coe_refl, id_eq]
    exact congrArg Subtype.val (imageCurve_exp _ _ s)
  · simp [Knot.Link.linkingNumber, hij]

/-- A curve that a rotated chart shows as a smooth curve of `ℝ³` is smooth in `ℝ⁴`. -/
theorem contDiff_of_exhibition {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : ContDiff ℝ ∞ x) (α : C(Circle, A))
    (h : ∀ s, ((α (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = R (Knot.stereoInv (x s))) :
    ContDiff ℝ ∞ fun s : ℝ =>
      ((α (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) := by
  have : Fact (_root_.Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  simp only [h]
  exact R.contDiff.comp
    ((contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp Knot.contMDiff_stereoInv)).comp hx)

/-- **Additivity.**  Linking numbers add in the first class, so by symmetry in each: the relation
is not confined to classes of single curves. -/
theorem isLinkingNumber_add_left {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {a a' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of A)}
    {b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of B)} {n n' : ℤ} (h : IsLinkingNumber a b n) (h' : IsLinkingNumber a' b n') :
    IsLinkingNumber (a + a') b (n + n') := by
  obtain ⟨hAB, p, q, α, β, m, ha, hb, hm, rfl⟩ := id h
  obtain ⟨-, p', q', α', β', m', ha', hb', hm', rfl⟩ := id h'
  have happ : ∑ i, curveClass (Fin.append α α' i) = a + a' := by
    simp [Fin.sum_univ_add, ha, ha']
  by_cases h0 : q = 0 ∨ q' = 0
  · have hbz : b = 0 := by
      rcases h0 with rfl | rfl
      · exact hb.symm.trans (by simp)
      · exact hb'.symm.trans (by simp)
    have hz : ∀ {r : ℕ} (γ : Fin r → C(Circle, A)),
        IsLinkingNumber (∑ i, curveClass (γ i)) b 0 := fun γ =>
      ⟨hAB, _, 0, γ, Fin.elim0, fun _ => Fin.elim0, rfl, by simp [hbz], fun _ j => j.elim0,
        by simp⟩
    rw [isLinkingNumber_unique h (ha ▸ hz α), isLinkingNumber_unique h' (ha' ▸ hz α'), add_zero]
    exact happ ▸ hz (Fin.append α α')
  simp only [not_or] at h0
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain rfl : a = 0 := ha.symm.trans (by simp)
    simpa using h'
  have hex : ∀ i j, ∃ (k : ℤ) (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (x y : ℝ → EuclideanSpace ℝ (Fin 3)),
      LinearMap.det (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
        = 1 ∧
      ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧
      (∀ s, ((α' i (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = R (Knot.stereoInv (x s))) ∧
      (∀ s, ((β j (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = R (Knot.stereoInv (y s))) ∧
      k = Knot.curveLinkingNumber x y := fun i j => by
    obtain ⟨R, x, y, hR, hx, hy, hα, hβ', -⟩ := hm ⟨0, hp⟩ j
    obtain ⟨R', x', y', hR', hx', hy', hα', hβ'', -⟩ := hm' i ⟨0, Nat.pos_of_ne_zero h0.2⟩
    obtain ⟨S, u, v, hS, hu, hv, hαu, hβv⟩ := exists_rotation_chart_pair hAB (α' i) (β j)
      (contDiff_of_exhibition R' hx' _ hα') (contDiff_of_exhibition R hy _ hβ')
    exact ⟨_, S, u, v, hS, hu, hv, hαu, hβv, rfl⟩
  choose k hk using hex
  have hk' : IsLinkingNumber a' b (∑ i, ∑ j, k i j) := ⟨hAB, p', q, α', β, k, ha', hb, hk, rfl⟩
  rw [isLinkingNumber_unique h' hk']
  refine ⟨hAB, p + p', q, Fin.append α α', β, fun i j => Fin.append (m · j) (k · j) i, happ, hb,
    fun i j => ?_, by simp [Fin.sum_univ_add]⟩
  induction i using Fin.addCases with
  | left i => simpa using hm i j
  | right i => simpa using hk i j

/-- Classes of sets that meet have no linking number. -/
theorem not_isLinkingNumber_self {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hA : A.Nonempty) (a b : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of A)) (n : ℤ) : ¬ IsLinkingNumber a b n :=
  fun h => hA.ne_empty (disjoint_self.1 h.1)

/-- **Existence.**  Every Seifert surface of every knot of the sphere has a positive push-off. -/
theorem exists_isPositivePushOff_of_isSeifertSurface
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hF : Knot.IsSeifertSurface K F) :
    ∃ f : C(F, ↥Fᶜ), IsPositivePushOff K F f :=
  exists_isPositivePushOff hF

/-- A set that is no Seifert surface has no positive push-off: the empty set. -/
theorem not_isPositivePushOff_empty
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (f : C((∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ↥(∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ)) :
    ¬ IsPositivePushOff K ∅ f := by
  intro h
  have hp : K 0 0 ∈ K.carrier := Set.mem_iUnion.2 ⟨0, 0, rfl⟩
  obtain ⟨φ, -, hpφ, hF, hC⟩ := h.1.2.2 _ hp
  have h1 : φ (K 0 0) ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} :=
    hC ▸ Set.mem_image_of_mem φ ⟨hpφ, hp⟩
  have h2 : φ (K 0 0) ∈ φ '' (φ.source ∩ (∅ : Set _)) := by
    rw [hF]; exact ⟨h1.1, h1.2.1, h1.2.2.ge⟩
  simp at h2

/-- The closed half `x₃ = 0`, `x₂ ≥ 0` of a great 2-sphere. -/
def halfSphere : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 2}

/-- A curve of `ℝ⁴` with differentiable coordinates. -/
theorem hasDerivAt_vec {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun u => (!₂[a u, b u, c u, d u] : EuclideanSpace ℝ (Fin 4)))
      !₂[a', b', c', d'] t := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 fun k => ?_)
  fin_cases k
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- The great circle that bounds it, as a curve of `ℝ⁴`. -/
theorem coe_unknot_toSphere (s : ℝ) :
    ((Knot.unknot.toSphere 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos s, Real.sin s, 0, 0] := by
  rw [Knot.Link.toSphere_apply, Knot.stereoInv_of_norm_eq_one]
  · simp [Knot.unknot, Knot.unknotCurve]
  · rw [EuclideanSpace.norm_eq]
    simp [Knot.unknot, Knot.unknotCurve, Fin.sum_univ_three]

/-- Its velocity. -/
theorem deriv_unknot_toSphere (s : ℝ) :
    deriv (fun u => ((Knot.unknot.toSphere 0 u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))) s = !₂[-Real.sin s, Real.cos s, 0, 0] := by
  refine HasDerivAt.deriv ?_
  simp only [coe_unknot_toSphere]
  exact hasDerivAt_vec (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s) (hasDerivAt_const s 0)
    (hasDerivAt_const s 0)

/-- The point `(1, 0, 0, 0)` of the half sphere. -/
def rimPoint : halfSphere :=
  ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp, by simp⟩

/-- The determinant of a frame at a point of the great circle. -/
theorem det_rimFrame (c s w0 w1 w2 w3 a : ℝ) :
    (Matrix.of ![![c, s, 0, 0], ![w0, w1, w2, w3], ![0, 0, 0, a], ![-s, c, 0, 0]]).det =
      a * w2 * (c ^ 2 + s ^ 2) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The displacement of the half sphere towards `x₃ > 0`. -/
def upperPush : C(halfSphere, ↥halfSphereᶜ) where
  toFun x := ⟨⟨(Real.sqrt (1 + (1 : ℝ) ^ 2))⁻¹ •
    (((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) +
      (1 : ℝ) • EuclideanSpace.single 3 1), by
    have hx : ‖((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
      by simp
    have h2 : ‖((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) +
        (1 : ℝ) • EuclideanSpace.single 3 1‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, hx]
      simp [EuclideanSpace.inner_single_right, x.2.1]
      norm_num
    rw [mem_sphere_zero_iff_norm, norm_smul, ← Real.sqrt_sq (norm_nonneg (_ + _)), h2]
    norm_num [abs_of_pos]⟩, fun h => by
      have := h.1
      simp [x.2.1] at this⟩
  continuous_toFun := by fun_prop

/-- The curve from `(1, 0, 0, 0)` into the half sphere. -/
def rimCurve (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos (s / (1 + s ^ 2)), 0, Real.sin (s / (1 + s ^ 2)), 0]

/-- It stays in the half sphere and starts with velocity `(0, 0, 1, 0)`. -/
theorem rimCurve_spec :
    rimCurve 0 = ((rimPoint : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) ∧
      (∀ s, 0 ≤ s → ∃ y : halfSphere,
        rimCurve s = ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) ∧
      HasDerivWithinAt rimCurve !₂[0, 0, 1, 0] (Set.Ici 0) 0 := by
  refine ⟨?_, fun s hs => ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [rimCurve, rimPoint]
  · obtain ⟨h0, h1⟩ := Knot.slowParam_mem zero_le_one hs
    rw [one_mul] at h0 h1
    refine ⟨⟨⟨rimCurve s, ?_⟩, by simp [rimCurve], ?_⟩, rfl⟩
    · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      simp [rimCurve, Fin.sum_univ_four, Real.cos_sq_add_sin_sq]
    · simpa [rimCurve] using Real.sin_nonneg_of_nonneg_of_le_pi h0
        (by linarith [Real.two_le_pi])
  · have h := Knot.hasDerivAt_slowParam 1
    simp only [one_mul] at h
    refine HasDerivAt.hasDerivWithinAt ?_
    refine hasDerivAt_vec ?_ (hasDerivAt_const 0 0) ?_ (hasDerivAt_const 0 0)
    · simpa [Function.comp_def] using (Real.hasDerivAt_cos _).comp (0 : ℝ) h
    · simpa [Function.comp_def] using (Real.hasDerivAt_sin _).comp (0 : ℝ) h

/-- **Example.**  On the half great 2-sphere bounded by the great circle run from `(1, 0, 0, 0)`
towards `(0, 1, 0, 0)`, the displacement towards `x₃ > 0` is a positive push-off. -/
theorem isPositivePushOff_upperPush :
    IsPositivePushOff Knot.unknot.toSphere halfSphere upperPush := by
  refine ⟨Knot.SeifertSanity.isSeifertSurface_unknot_toSphere_halfGreatSphere,
    ⟨fun _ => EuclideanSpace.single 3 1, continuous_const⟩, 1, one_pos, fun x => ⟨by simp, ?_⟩,
    fun x γ w h0 hγ hw => ?_, fun δ hδ _ x y h => ?_, fun x => rfl⟩
  · simp [EuclideanSpace.inner_single_left, x.2.1]
  · have h3 : ∀ s, 0 ≤ s → γ s 3 = 0 := fun s hs => by
      obtain ⟨y, hy⟩ := hγ s hs
      rw [hy]; exact y.2.1
    have h2 : ∀ s, 0 ≤ s → 0 ≤ γ s 2 := fun s hs => by
      obtain ⟨y, hy⟩ := hγ s hs
      rw [hy]; exact y.2.2
    have hd : ∀ i : Fin 4, HasDerivWithinAt (fun s => γ s i) (w i) (Set.Ici 0) 0 := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
        0 hw
    have hw3 : w 3 = 0 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 0) (hd 3)
      ((hasDerivWithinAt_const 0 (Set.Ici 0) (0 : ℝ)).congr (fun s hs => h3 s hs) (h3 0 le_rfl))
    refine ⟨by simp [EuclideanSpace.inner_single_left, hw3], fun s hs => ?_⟩
    have hx : γ 0 = !₂[Real.cos s, Real.sin s, 0, 0] := by
      rw [h0, hs]; exact coe_unknot_toSphere s
    have hw2 : 0 ≤ w 2 := by
      have hz : γ 0 2 = 0 := by rw [hx]; simp
      refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
        ((hd 2).mono Set.Ioi_subset_Ici_self)) ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      rw [slope_def_field, hz, sub_zero, sub_zero]
      exact div_nonneg (h2 u hu.le) hu.le
    rw [hx, deriv_unknot_toSphere]
    refine le_of_le_of_eq (by rw [one_mul, Real.cos_sq_add_sin_sq, mul_one]; exact hw2)
      (Eq.trans (det_rimFrame (Real.cos s) (Real.sin s) (w 0) (w 1) (w 2) (w 3) 1).symm ?_)
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hw3]
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
    simp [x.2.1, y.2.1] at this
    rcases this with h' | h'
    · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + δ ^ 2 by positivity), sq_nonneg δ]
    · linarith

/-- **The side.**  Every positive push-off of the half sphere moves `(1, 0, 0, 0)` to the side
`x₃ > 0`. -/
theorem pos_of_isPositivePushOff {f : C(halfSphere, ↥halfSphereᶜ)}
    (hf : IsPositivePushOff Knot.unknot.toSphere halfSphere f) :
    0 < ((f rimPoint : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 3 := by
  obtain ⟨-, ν, ε, hε, hν, ho, -, hf⟩ := hf
  obtain ⟨hn, hp⟩ := hν rimPoint
  obtain ⟨hc0, hcF, hcd⟩ := rimCurve_spec
  obtain ⟨h2, hdet⟩ := ho rimPoint rimCurve _ hc0 hcF hcd
  have hcirc : ∀ s, 0 ≤ s → ∃ y : halfSphere,
      ((Knot.unknot.toSphere 0 s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) := fun s _ =>
    ⟨⟨Knot.unknot.toSphere 0 s, by rw [coe_unknot_toSphere]; simp,
      by rw [coe_unknot_toSphere]; simp⟩, rfl⟩
  have hd : HasDerivAt (fun u => ((Knot.unknot.toSphere 0 u :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
      !₂[0, 1, 0, 0] 0 := by
    simp only [coe_unknot_toSphere]
    refine hasDerivAt_vec ?_ ?_ (hasDerivAt_const 0 0) (hasDerivAt_const 0 0)
    · simpa using Real.hasDerivAt_cos 0
    · simpa using Real.hasDerivAt_sin 0
  have h00 : ((Knot.unknot.toSphere 0 0 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = ((rimPoint : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) := by
    rw [coe_unknot_toSphere]
    ext i
    fin_cases i <;> simp [rimPoint]
  obtain ⟨h1, -⟩ := ho rimPoint _ _ h00 hcirc hd.hasDerivWithinAt
  have e0 : ν rimPoint 0 = 0 := by simpa [rimPoint, EuclideanSpace.inner_single_right] using hp
  have e1 : ν rimPoint 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_four] using h1
  have e2 : ν rimPoint 2 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_four] using h2
  have hK : (rimPoint : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.unknot.toSphere 0 0 := by
    refine Subtype.ext ?_
    rw [coe_unknot_toSphere]
    ext i
    fin_cases i <;> simp [rimPoint]
  have h0 := hdet 0 hK
  rw [deriv_unknot_toSphere] at h0
  have hv : 0 ≤ ν rimPoint 3 := by
    refine le_of_le_of_eq h0 (Eq.trans ?_ (show (ν rimPoint 3) * 1 * (1 ^ 2 + 0 ^ 2) = _ by ring))
    rw [← det_rimFrame 1 0 0 0 1 0 (ν rimPoint 3)]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rimCurve, e0, e1, e2]
  have hv1 : ν rimPoint 3 = 1 := by
    have h := hn
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, e0, e1, e2] at h
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hv] using h
  rw [hf rimPoint]
  have hs : 0 < (Real.sqrt (1 + ε ^ 2))⁻¹ := by positivity
  rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, hv1]
  simpa [rimPoint] using mul_pos hs hε

/-- The displacement of the half sphere towards `x₃ < 0`. -/
def lowerPush : C(halfSphere, ↥halfSphereᶜ) where
  toFun x := ⟨⟨(Real.sqrt (1 + (1 : ℝ) ^ 2))⁻¹ •
    (((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) +
      (1 : ℝ) • EuclideanSpace.single 3 (-1)), by
    have hx : ‖((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
      by simp
    have h2 : ‖((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) +
        (1 : ℝ) • EuclideanSpace.single 3 (-1)‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, hx]
      simp [EuclideanSpace.inner_single_right, x.2.1]
      norm_num
    rw [mem_sphere_zero_iff_norm, norm_smul, ← Real.sqrt_sq (norm_nonneg (_ + _)), h2]
    norm_num [abs_of_pos]⟩, fun h => by
      have := h.1
      simp [x.2.1] at this⟩
  continuous_toFun := by fun_prop

/-- **Non-example.**  The displacement along the opposite unit normal is not a positive
push-off. -/
theorem not_isPositivePushOff_lowerPush :
    ¬ IsPositivePushOff Knot.unknot.toSphere halfSphere lowerPush := by
  intro h
  have h3 := pos_of_isPositivePushOff h
  simp [lowerPush, rimPoint] at h3
  linarith [Real.sqrt_nonneg ((1 : ℝ) + 1)]

/-- **Non-example.**  A displacement by the length `ε` along a unit vector normal to `x` is none
if the displacement of `x` by a shorter length `δ` lies on the surface. -/
theorem not_isPositivePushOff_of_mem
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (f : C(F, ↥Fᶜ)) (x y : F)
    (v : EuclideanSpace ℝ (Fin 4)) (δ ε : ℝ)
    (hv : ⟪v, ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))⟫ = 0)
    (hδ : 0 < δ) (hδε : δ ≤ ε)
    (hfx : ((f x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      (Real.sqrt (1 + ε ^ 2))⁻¹ •
        (((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) + ε • v))
    (hy : (Real.sqrt (1 + δ ^ 2))⁻¹ •
        (((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) + δ • v) =
      ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) :
    ¬ IsPositivePushOff K F f := by
  rintro ⟨-, ν, e, he, hν, -, hmiss, hf⟩
  have hε : 0 < ε := hδ.trans_le hδε
  have hinn : ∀ (a : ℝ) (u : EuclideanSpace ℝ (Fin 4)),
      ⟪u, ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))⟫ = 0 →
      ⟪(Real.sqrt (1 + a ^ 2))⁻¹ •
        (((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) + a • u),
        ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))⟫ =
          (Real.sqrt (1 + a ^ 2))⁻¹ := fun a u hu => by
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, hu,
      real_inner_self_eq_norm_sq]
    simp
  have h := (hf x).symm.trans hfx
  have h1 : (Real.sqrt (1 + e ^ 2))⁻¹ = (Real.sqrt (1 + ε ^ 2))⁻¹ := by
    rw [← hinn e (ν x) (hν x).2, ← hinn ε v hv, h]
  have h2 : e = ε := by
    rw [inv_inj, Real.sqrt_inj (by positivity) (by positivity)] at h1
    exact (sq_eq_sq₀ he.le hε.le).1 (by linarith)
  subst h2
  have h3 : ν x = v := smul_right_injective _ he.ne'
    (add_left_cancel (smul_right_injective _ (by positivity) h))
  exact hmiss δ hδ hδε x y (h3.symm ▸ hy)

end

end StandardForms.Blanchfield.Sanity
