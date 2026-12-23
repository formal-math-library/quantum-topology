import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsFunction
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SurfaceSum
import Mathlib.Topology.Separation.Lemmas

/-!
# The class of the round pants

`r - 1` times the winding about the three arcs between spheres: it restricts to the classes of
the three spheres, gives the meridians of the strands the degrees of their colours and vanishes
on paths between base points in the lower half.

## Main definitions

* `Canon.RoundPants.omega k l r`.
-/

noncomputable section

open CategoryTheory Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology Real unitInterval

namespace Canon.RoundPants

open SphereCurves (sphere₂ southPole)
open DecoratedSurface (gradingSphere gradingPoint turnDegree gradingUnit)

variable (k l : ℤ) (r : ℕ) [r.AtLeastTwo]

/-- The base points, in the complement of the graph. -/
abbrev baseSet : Set ↥(graph k l r).imageᶜ :=
  Subtype.val ⁻¹' (bordism.inFace '' range (source k l r).basePoint ∪
    bordism.outFace '' range (target k l r).basePoint)

theorem isTotallyDisconnected_baseSet : IsTotallyDisconnected (baseSet k l r) := by
  refine isTotallyDisconnected_of_image
    (f := fun z : ↥(graph k l r).imageᶜ ↦ domain.val z.1)
    (domain.continuous_val.comp continuous_subtype_val).continuousOn
    (domain.val_injective.comp Subtype.val_injective) ?_
  refine Set.Countable.isTotallyDisconnected (Set.Finite.countable ?_)
  refine Set.Finite.subset
    ((((finite_range (source k l r).basePoint).image bordism.inFace).union
      ((finite_range (target k l r).basePoint).image bordism.outFace)).image domain.val) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z.1, hz, rfl⟩

/-- The class of the round pants. -/
def omega : RelativeCohomologyOne ↥(graph k l r).imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (baseSet k l r) :=
  RelativeCohomologyOne.mk
    (CircleWinding.logCocycle (arcDirection k l r) (turnDegree r)
      (isTotallyDisconnected_baseSet k l r))

/-- On a sphere whose parametrisation the function follows, the class is that of the sphere. -/
theorem map_omega_sphere {n : ℤ} (f : C((gradingSphere r n).Punctured, ↥(graph k l r).imageᶜ))
    (h : MapsTo f (gradingSphere r n).baseSet (baseSet k l r))
    (hf : ∀ y, arcFunction (domain.val (f y).1) / DecoratedSurface.gradingFunction y.1 ∈
      Complex.slitPlane) :
    RelativeCohomologyOne.map f h (omega k l r) = (gradingSphere r n).omega :=
  (CircleWinding.map_mk_logCocycle (arcDirection k l r) (turnDegree r) _ f h
    (DecoratedSurface.subsingleton_southPole n)).trans
    (CircleWinding.logClass_eq_of_div_mem_slitPlane (gradingUnit n)
      (DecoratedSurface.subsingleton_southPole n) (turnDegree r)
      (b := (arcDirection k l r).comp f) fun y ↦ arcDirection_div_mem_slitPlane k l r (hf y))

theorem omega_outFace (f : C((target k l r).Punctured, ↥(graph k l r).imageᶜ))
    (h : MapsTo f (target k l r).baseSet (baseSet k l r))
    (hf : ∀ y, (f y : domain.Space) = bordism.outFace y.1) :
    RelativeCohomologyOne.map f h (omega k l r) = (target k l r).omega :=
  map_omega_sphere k l r f h fun y ↦ by
    rw [show domain.val (f y).1 = (4 : ℝ) • (y.1.1 : EuclideanSpace ℝ (Fin 3)) from
      (congrArg domain.val (hf y)).trans (val_outFace _)]
    exact arcFunction_div_large (gradingUnit (k + l) y).2

theorem omega_inFace (f : C((source k l r).Punctured, ↥(graph k l r).imageᶜ))
    (h : MapsTo f (source k l r).baseSet (baseSet k l r))
    (hf : ∀ x, (f x : domain.Space) = bordism.inFace x.1) :
    RelativeCohomologyOne.map f h (omega k l r) = (source k l r).omega := by
  refine DecoratedSurface.map_eq_disjointUnion_omega (omega k l r) f h (fun g hg hgf ↦ ?_)
    fun g hg hgf ↦ ?_
  · refine map_omega_sphere k l r g hg fun y ↦ ?_
    obtain ⟨hy, e⟩ := hgf y
    rw [e, show domain.val (f ⟨Sum.inl y.1, hy⟩).1 =
      planePoint (-2) 0 + (y.1.1 : EuclideanSpace ℝ (Fin 3)) from
      (congrArg domain.val (hf _)).trans ((val_inFace_inl _).trans rfl)]
    exact arcFunction_div_small (gradingUnit k y).2 (Or.inr rfl)
  · refine map_omega_sphere k l r g hg fun y ↦ ?_
    obtain ⟨hy, e⟩ := hgf y
    rw [e, show domain.val (f ⟨Sum.inr y.1, hy⟩).1 =
      planePoint 2 0 + (y.1.1 : EuclideanSpace ℝ (Fin 3)) from
      (congrArg domain.val (hf _)).trans ((val_inFace_inr _).trans rfl)]
    exact arcFunction_div_small (gradingUnit l y).2 (Or.inl rfl)

/-- An odd winding gives the degree of `V₀`. -/
theorem weightDegree_odd {i : Fin 6} (hi : i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5) (m : ℤ) :
    UnrolledWeightModule.weightDegree
      (turnDegree r ((2 * (m : ℂ) + 1) * (2 * π * Complex.I))) (colour k l r i) := by
  rw [show (2 * (m : ℂ) + 1) = ((2 * m + 1 : ℤ) : ℂ) by push_cast; ring,
    DecoratedSurface.turnDegree_mul, show colour k l r i =
      UnrolledWeightModule.highestWeightModule r 0 by
      obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six i
      · rfl
      · rfl
      · rfl
      · exact absurd rfl hi.1
      · exact absurd rfl hi.2.1
      · exact absurd rfl hi.2.2]
  refine UnrolledWeightModule.weightDegree_highestWeightModule ?_
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨((r : ℤ) - 1) * m, ?_⟩)
  simp [UnrolledQuantumGroup.hwWeight]
  ring

theorem omega_meridian (e : (graph k l r).Strand) (γ : C(Circle, ↥(graph k l r).imageᶜ))
    (hγ : IsMeridianLoop domain.orientation (graph k l r).image ((graph k l r).curve e)
      ((graph k l r).domain e) γ) :
    UnrolledWeightModule.weightDegree
      (RelativeCohomologyOne.toHomologyHom (omega k l r) (loopHomologyClass γ))
      ((graph k l r).strandColour e) := by
  rcases e with e | i
  · exact e.elim0
  obtain ⟨φ, hφ, -, -, hK, ⟨s, hs, -, hsD⟩, hw⟩ := hγ
  have hφd : ContMDiff (𝓡 3) (collarModel 2) ∞ φ := fun x ↦ (hφ x).contMDiffAt
  have hψd : ContDiff ℝ ∞ (domain.val ∘ φ) := (domain.contMDiff_val.comp hφd).contDiff
  have hs0 : s 0 ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (hsD (-1)).1.1 (hs (by norm_num)),
      lt_of_lt_of_le (hs (show (0 : ℝ) < 1 by norm_num)) (hsD 1).1.2⟩
  have haxis (z : ℝ) : domain.val (φ (z • EuclideanSpace.single 2 1)) =
      core (offset k l) (slot k l i) (s z) := by
    rw [show z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = !₂[0, 0, z] by
      ext l; fin_cases l <;> simp, (hsD z).2]
    exact val_band (offset_mem k l) (hsD z).1
  have hψ0 : (domain.val ∘ φ) 0 = core (offset k l) (slot k l i) (s 0) := by simpa using haxis 0
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ arcFunction (domain.val (φ (horizontal x)))
  have hfc : Continuous f :=
    continuous_arcFunction.comp (hψd.continuous.comp horizontal.continuous)
  have hoff : ∀ x, f x = 0 → x = 0 := fun x hx ↦ by
    by_contra hne
    refine arcFunction_val_ne_zero k l r (fun hm ↦ hne ?_) hx
    obtain ⟨h0, h1⟩ := (hK _).1 hm
    ext l
    fin_cases l <;> simp [horizontal_apply] at h0 h1 ⊢ <;> assumption
  have hne : ∀ w : Circle, f (CircleWinding.unitVector w) ≠ 0 := fun w h ↦
    CircleWinding.unitVector_ne_zero w (hoff _ h)
  let g : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun w ↦ ⟨f (CircleWinding.unitVector w), hne w⟩, by fun_prop⟩
  have hval : ∀ w, arcFunction (domain.val (γ w).1) = f (CircleWinding.unitVector w) := fun w ↦
    (congrArg (fun q ↦ arcFunction (domain.val q)) (hw w)).trans
      (congrArg (fun v ↦ arcFunction (domain.val (φ v)))
        (by ext l; fin_cases l <;> simp [horizontal_apply, CircleWinding.unitVector]))
  have hinc : CircleWinding.increment ((arcDirection k l r).comp γ) = CircleWinding.increment g :=
    CircleWinding.increment_eq_of_pos_mul (c := fun w ↦ ‖f (CircleWinding.unitVector w)‖⁻¹)
      (fun w ↦ inv_pos.2 (norm_pos_iff.2 (hne w)))
      ((hfc.comp CircleWinding.continuous_unitVector).norm.inv₀ fun w ↦
        norm_ne_zero_iff.2 (hne w))
      fun w ↦ by simp [g, coe_arcDirection, hval]
  have hdeg : RelativeCohomologyOne.toHomologyHom (omega k l r) (loopHomologyClass γ) =
      turnDegree r (CircleWinding.increment g) :=
    (CircleWinding.toHomologyHom_mk_logCocycle _ _ _ γ).trans (congrArg (turnDegree r) hinc)
  refine Eq.mpr
    (congrArg (fun d ↦ UnrolledWeightModule.weightDegree (r := r) d (colour k l r (slot k l i)))
      hdeg) ?_
  by_cases hi : slot k l i ≠ 3 ∧ slot k l i ≠ 4 ∧ slot k l i ≠ 5
  · have hF := contDiffAt_arcFunction (offset k l) hi hs0
    have hA := domain.surjective_fderiv_val_comp (hφ 0)
    obtain ⟨ε, hε, hinj⟩ := exists_injOn_horizontal (F := arcFunction) hψd hA (hψ0 ▸ hF)
      (surjective_fderiv_arcFunction (hψ0 ▸ hF.differentiableAt (by simp)))
      fun z ↦ (congrArg arcFunction (haxis z)).trans
        ((arcFunction_core (offset_mem k l) (slot k l i) (hsD z).1).2 hi)
    have hzero : ∀ x, f x = 0 ↔ x = 0 := fun x ↦ ⟨hoff x, fun hx ↦ by
      subst hx
      show arcFunction ((domain.val ∘ φ) (horizontal 0)) = 0
      rw [map_zero, hψ0]
      exact (arcFunction_core (offset_mem k l) (slot k l i) (Ioo_subset_Icc_self hs0)).2 hi⟩
    obtain ⟨m, hm⟩ :=
      CircleWinding.exists_odd_increment_of_zero hfc hzero hε hinj g fun _ ↦ rfl
    exact Eq.mpr (congrArg
      (fun d ↦ UnrolledWeightModule.weightDegree (r := r) (turnDegree r d)
        (colour k l r (slot k l i))) hm)
      (weightDegree_odd k l r hi m)
  · have hne' : ∀ x, f x ≠ 0 := fun x hx ↦ by
      obtain rfl := hoff x hx
      refine hi ((arcFunction_core (offset_mem k l) (slot k l i) (Ioo_subset_Icc_self hs0)).1 ?_)
      rw [← hψ0]
      simpa [f] using hx
    have H : g.Homotopic (ContinuousMap.const Circle ⟨f 0, hne' 0⟩) := ⟨{
      toFun := fun p ↦ ⟨f ((1 - (p.1 : ℝ)) • CircleWinding.unitVector p.2), hne' _⟩
      continuous_toFun := (hfc.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun w ↦ Subtype.ext (by simp [g])
      map_one_left := fun w ↦ Subtype.ext (by simp) }⟩
    have hcol : ∀ j : Fin 6, ¬(j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 5) →
        ∃ n : ℤ, colour k l r j = (UnrolledWeightModule.periodicity r).obj ⟨n⟩ := fun j hj ↦ by
      obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six j <;>
        first
        | exact ⟨_, rfl⟩
        | exact (hj ⟨Fin.ne_of_val_ne (by norm_num), Fin.ne_of_val_ne (by norm_num),
            Fin.ne_of_val_ne (by norm_num)⟩).elim
    obtain ⟨n, hn⟩ := hcol _ hi
    have h0 : turnDegree r (CircleWinding.increment g) = 0 := by
      rw [CircleWinding.increment_eq_of_homotopic H, CircleWinding.increment_const, map_zero]
    exact Eq.mpr (congr (congrArg (UnrolledWeightModule.weightDegree (r := r)) h0) hn)
      (DecoratedSurface.weightDegree_periodicity r n)

/-- The class vanishes on paths between base points in the lower half. -/
theorem pathValue_eq_zero (p q : ↥(graph k l r).imageᶜ) (γ : Path p q) (hp : p ∈ baseSet k l r)
    (hq : q ∈ baseSet k l r) (h : ∀ t, domain.val (γ t).1 2 ≤ 0) :
    RelativeCohomologyOne.pathValue γ hp hq (omega k l r) = 0 := by
  set τ := Hurewicz.pathSimplex γ with hτ
  have hs : ∀ u, -(arcDirection k l r (τ u) : ℂ) ∈ Complex.slitPlane := fun u ↦ by
    refine Or.inl ?_
    rw [coe_arcDirection, Complex.neg_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    exact neg_pos.2 (mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2
      (arcFunction_val_ne_zero k l r (τ u).2))) (re_arcFunction_neg (h _)))
  have hL := logIncrement_eq (arcDirection k l r) τ
    ⟨fun u ↦ Complex.log (-(arcDirection k l r (τ u) : ℂ)) + π * Complex.I,
      (((continuous_subtype_val.comp ((arcDirection k l r).continuous.comp τ.continuous)).neg).clog
        hs).add continuous_const⟩ (fun u ↦ by
      show Complex.exp (_ + _) = _
      rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 (arcDirection k l r (τ u)).2),
        Complex.exp_pi_mul_I]
      ring) 0 1
  show turnDegree r (logIncrement (arcDirection k l r) τ 0 1) = 0
  rw [hL]
  have hbase : ∀ i : Fin 2, (arcDirection k l r (τ (simplexVertex i)) : ℂ) = -1 := fun i ↦ by
    have hmem : τ (simplexVertex i) ∈ baseSet k l r := by
      fin_cases i
      · simpa [hτ, Hurewicz.pathSimplex, simplexVertex] using hp
      · simpa [hτ, Hurewicz.pathSimplex, simplexVertex] using hq
    have hv : domain.val (τ (simplexVertex i)).1 1 = 0 := by
      rcases hmem with ⟨x, ⟨c, rfl⟩, hx⟩ | ⟨x, ⟨c, rfl⟩, hx⟩ <;> rw [← hx]
      · fin_cases c
        · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
            (val_inFace_inl southPole)).trans (by simp [southPole])
        · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
            (val_inFace_inr southPole)).trans (by simp [southPole])
      · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
          (val_outFace southPole)).trans (by simp [southPole])
    exact arcDirection_of_base k l r hv (h _)
  simp [hbase]

end Canon.RoundPants
