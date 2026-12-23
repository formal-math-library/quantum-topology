/-
Tests for the linearised equation of holomorphic strips.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Published3.HeegaardFloer.LinearisedOperator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Tests for `Published3.linearisedOperator`

* In a vector space the formula holds with the ordinary derivatives, and it is the derivative of the
  equation `∂u/∂s + J_s ∂u/∂t = 0` at `ε = 0` along the strips `u + ε ν`.
* On a manifold, every chart gives the same value at the points where the strip solves the equation.
* The operator vanishes on the velocity `∂u/∂t` of a holomorphic strip.
* The Cauchy–Riemann operators of the library are linearised equations exactly if they are this
  operator in a frame.
* Values for multiplication by `i` on the plane, and for a structure that depends on the point.
-/

namespace Published3.LinearisedOperatorTests

open scoped Manifold ContDiff Topology
open HeegaardFloer Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **In a vector space** the formula holds with the ordinary derivatives. -/
theorem linearisedOperator_eq (J : ℝ → E → E →L[ℝ] E) (u ν : ℝ × ℝ → E) (p : ℝ × ℝ) :
    linearisedOperator (X := E) J u ν p =
      fderivWithin ℝ ν strip p (1, 0) + J p.1 (u p) (fderivWithin ℝ ν strip p (0, 1)) +
        fderiv ℝ (J p.1) (u p) (ν p) (fderivWithin ℝ u strip p (0, 1)) := by
  have h (z : E) : pathInChart 𝓘(ℝ, E) (X := E) J (u p) (p.1, z) = J p.1 z := by
    simp [pathInChart, chartAt_self_eq]
    rfl
  simp [linearisedOperator, h, mfderivWithin_eq_fderivWithin, chartAt_self_eq]
  rfl

/-- The strip has a well-defined derivative at each of its points. -/
theorem uniqueDiffOn_strip : UniqueDiffOn ℝ strip :=
  (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

/-- **The linearisation.** The operator is the derivative at `ε = 0` of the left side of the
equation `∂u/∂s + J_s ∂u/∂t = 0` for the strips `u + ε ν`. -/
theorem hasDerivAt_equation {J : ℝ → E → E →L[ℝ] E} {u ν : ℝ × ℝ → E} {p : ℝ × ℝ} (hp : p ∈ strip)
    (hJ : DifferentiableAt ℝ (J p.1) (u p)) (hu : DifferentiableWithinAt ℝ u strip p)
    (hν : DifferentiableWithinAt ℝ ν strip p) :
    HasDerivAt (fun ε : ℝ => fderivWithin ℝ (fun q => u q + ε • ν q) strip p (1, 0) +
        J p.1 (u p + ε • ν p) (fderivWithin ℝ (fun q => u q + ε • ν q) strip p (0, 1)))
      (linearisedOperator (X := E) J u ν p) 0 := by
  have h1 (ε : ℝ) : fderivWithin ℝ (fun q => u q + ε • ν q) strip p =
      fderivWithin ℝ u strip p + ε • fderivWithin ℝ ν strip p :=
    (hu.hasFDerivWithinAt.add (hν.hasFDerivWithinAt.const_smul ε)).fderivWithin
      (uniqueDiffOn_strip p hp)
  have h2 (a b : E) : HasDerivAt (fun ε : ℝ => a + ε • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have h3 : HasDerivAt (fun ε : ℝ => J p.1 (u p + ε • ν p)) (fderiv ℝ (J p.1) (u p) (ν p)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hJ.hasFDerivAt (h2 _ _) (by simp)
  simp only [h1, linearisedOperator_eq, add_apply, smul_apply]
  refine ((h2 _ _).add (h3.clm_apply (h2 _ _))).congr_deriv ?_
  simp only [zero_smul, add_zero]
  abel

/-- At an interior point of the strip the derivatives are the ordinary ones. -/
theorem strip_mem_nhds {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) : strip ∈ 𝓝 p :=
  prod_mem_nhds (Icc_mem_nhds hp.1 hp.2) Filter.univ_mem

/-- **The kernel.** The translates of a holomorphic strip are holomorphic, so the operator vanishes
on the field `∂u/∂t`. -/
theorem linearisedOperator_velocity {J : ℝ → E → E →L[ℝ] E} {u : ℝ × ℝ → E} (hu : ContDiff ℝ 2 u)
    (he : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 →
      fderiv ℝ u p (1, 0) + J p.1 (u p) (fderiv ℝ u p (0, 1)) = 0)
    {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) (hJ : DifferentiableAt ℝ (J p.1) (u p)) :
    linearisedOperator (X := E) J u (fun q => fderiv ℝ u q (0, 1)) p = 0 := by
  have hD : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p).hasFDerivAt
  have hsymm (a b : ℝ × ℝ) :
      fderiv ℝ (fderiv ℝ u) p a b = fderiv ℝ (fderiv ℝ u) p b a :=
    hu.contDiffAt.isSymmSndFDerivAt (by simp) a b
  have h0 (a : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ u q (0, 1)) p a =
      fderiv ℝ (fderiv ℝ u) p a (0, 1) := by
    rw [(hD.clm_apply (hasFDerivAt_const (0, 1) p)).fderiv]
    simp
  have ht : HasDerivAt (fun t : ℝ => (p.1, t)) ((0, 1) : ℝ × ℝ) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have h1 := hD.comp_hasDerivAt p.2 ht
  have h2 := hJ.hasFDerivAt.comp_hasDerivAt p.2
    ((hu.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.2 ht)
  have h3 := (h1.clm_apply (hasDerivAt_const p.2 ((1, 0) : ℝ × ℝ))).add
    (h2.clm_apply (h1.clm_apply (hasDerivAt_const p.2 ((0, 1) : ℝ × ℝ))))
  have h4 := h3.unique ((hasDerivAt_const p.2 (0 : E)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => he (p.1, t) hp))
  rw [linearisedOperator_eq, fderivWithin_of_mem_nhds (strip_mem_nhds hp),
    fderivWithin_of_mem_nhds (strip_mem_nhds hp), h0, h0, hsymm (1, 0)]
  simp only [map_zero, add_zero, Function.comp_apply] at h4
  rw [add_assoc, add_comm (J p.1 (u p) _)]
  exact h4

/-- The formula of the operator for coordinates `v` of a strip, `A` of `J_s` and `ν` of a vector
field. -/
noncomputable def coordinateFormula (A : E → E →L[ℝ] E) (v ν : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderivWithin ℝ ν strip p (1, 0) + A (v p) (fderivWithin ℝ ν strip p (0, 1)) +
    fderiv ℝ A (v p) (ν p) (fderivWithin ℝ v strip p (0, 1))

/-- The formula uses the coordinates only near the point. -/
theorem coordinateFormula_congr {A : E → E →L[ℝ] E} {v v' ν ν' : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hp : p ∈ strip) (h : ∀ᶠ q in 𝓝[strip] p, v q = v' q ∧ ν q = ν' q) :
    coordinateFormula A v ν p = coordinateFormula A v' ν' p := by
  have h0 := h.self_of_nhdsWithin hp
  have h1 : v =ᶠ[𝓝[strip] p] v' := h.mono fun _ => And.left
  have h2 : ν =ᶠ[𝓝[strip] p] ν' := h.mono fun _ => And.right
  rw [coordinateFormula, h1.fderivWithin_eq h0.1, h2.fderivWithin_eq h0.2, h0.1, h0.2,
    coordinateFormula]

/-- A change `θ` of the coordinates carries the value of the formula along, at the points where the
strip solves the equation. -/
theorem coordinateFormula_comp {θ : E → E} {A B : E → E →L[ℝ] E} {v ν : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hp : p ∈ strip) (hθ : ContDiffAt ℝ 2 θ (v p)) (hA : DifferentiableAt ℝ A (v p))
    (hB : DifferentiableAt ℝ B (θ (v p))) (hv : DifferentiableWithinAt ℝ v strip p)
    (hν : DifferentiableWithinAt ℝ ν strip p)
    (hAB : ∀ᶠ z in 𝓝 (v p), (B (θ z)).comp (fderiv ℝ θ z) = (fderiv ℝ θ z).comp (A z))
    (he : fderivWithin ℝ v strip p (1, 0) + A (v p) (fderivWithin ℝ v strip p (0, 1)) = 0) :
    coordinateFormula B (fun q => θ (v q)) (fun q => fderiv ℝ θ (v q) (ν q)) p =
      fderiv ℝ θ (v p) (coordinateFormula A v ν p) := by
  have hS := uniqueDiffOn_strip p hp
  have hθ' : HasFDerivAt θ (fderiv ℝ θ (v p)) (v p) :=
    (hθ.differentiableAt (by norm_num)).hasFDerivAt
  have hD : HasFDerivAt (fderiv ℝ θ) (fderiv ℝ (fderiv ℝ θ) (v p)) (v p) :=
    ((hθ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsymm (a b : E) :
      fderiv ℝ (fderiv ℝ θ) (v p) a b = fderiv ℝ (fderiv ℝ θ) (v p) b a :=
    hθ.isSymmSndFDerivAt (by simp) a b
  set D := fderiv ℝ θ (v p)
  set D' := fderiv ℝ (fderiv ℝ θ) (v p)
  have h1 : fderivWithin ℝ (fun q => θ (v q)) strip p = D.comp (fderivWithin ℝ v strip p) :=
    (hθ'.comp_hasFDerivWithinAt p hv.hasFDerivWithinAt).fderivWithin hS
  have h2 (w : ℝ × ℝ) : fderivWithin ℝ (fun q => fderiv ℝ θ (v q) (ν q)) strip p w =
      D' (fderivWithin ℝ v strip p w) (ν p) + D (fderivWithin ℝ ν strip p w) := by
    have h := ((hD.comp_hasFDerivWithinAt p hv.hasFDerivWithinAt).clm_apply
      hν.hasFDerivWithinAt).fderivWithin hS
    have h' := congrArg (fun L : ℝ × ℝ →L[ℝ] E => L w) h
    refine h'.trans ?_
    simp [add_comm, D]
  have h3 (a b : E) : fderiv ℝ B (θ (v p)) (D a) (D b) + B (θ (v p)) (D' a b) =
      D' a (A (v p) b) + D (fderiv ℝ A (v p) a b) := by
    have hl := (hB.hasFDerivAt.comp (v p) hθ').clm_comp hD
    have hr := hD.clm_comp hA.hasFDerivAt
    have h := (hl.congr_of_eventuallyEq (hAB.mono fun z hz => hz.symm)).unique hr
    have h' := congrArg (fun L : E →L[ℝ] E →L[ℝ] E => L a b) h
    simpa [add_comm, D] using h'
  have h4 (b : E) : B (θ (v p)) (D b) = D (A (v p) b) :=
    congrArg (fun L : E →L[ℝ] E => L b) hAB.self_of_nhds
  have h5 := congrArg (D' (ν p)) he
  rw [map_add, map_zero] at h5
  simp only [coordinateFormula, h1, h2, ContinuousLinearMap.comp_apply, map_add, h4]
  rw [eq_sub_of_add_eq (h3 _ _), hsymm _ (ν p), hsymm _ (ν p), eq_neg_of_add_eq_zero_left h5]
  abel

section Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The coordinates of the field `ν` along the strip `u` in the chart at `x₀`. -/
noncomputable def fieldInChart (x₀ : X) (u : ℝ × ℝ → X) (ν : ∀ q, TangentSpace 𝓘(ℝ, E) (u q))
    (q : ℝ × ℝ) : E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (u q) (ν q)

variable {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : ℝ × ℝ → X}
  {ν : ∀ q, TangentSpace 𝓘(ℝ, E) (u q)} {p : ℝ × ℝ}

/-- In a chart the structure `J_s` corresponds to `pathInChart`. -/
theorem pathInChart_mfderiv {x₀ x : X} (hx : x ∈ (chartAt E x₀).source) (s : ℝ)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    pathInChart 𝓘(ℝ, E) J x₀ (s, extChartAt 𝓘(ℝ, E) x₀ x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x (J s x v) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by exact_mod_cast le_top)
  have hx' : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  have key (y : X) (hy : y = x) (w : E) (hw : w = v) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y (J s y w) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x (J s x v) := by
    subst hy hw
    rfl
  exact key _ ((extChartAt 𝓘(ℝ, E) x₀).left_inv hx') _ (congrArg (fun L => L v)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx'))

/-- The structure `J_s` at a point, read in the chart at this point. -/
theorem pathInChart_self (x : X) (s : ℝ) :
    pathInChart 𝓘(ℝ, E) J x (s, extChartAt 𝓘(ℝ, E) x x) = J s x := by
  have : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by exact_mod_cast le_top)
  ext v
  have h := pathInChart_mfderiv (J := J) (mem_chart_source E x) s v
  rwa [mfderiv_extChartAt_self] at h

/-- The derivative of a change of charts carries the coordinates of tangent vectors along. -/
theorem fderiv_coordChange {x₀ x y : X} (hy : y ∈ (chartAt E x).source)
    (hy' : y ∈ (chartAt E x₀).source) (v : TangentSpace 𝓘(ℝ, E) y) :
    fderiv ℝ (fun z => extChartAt 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x).symm z))
        (extChartAt 𝓘(ℝ, E) x y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) y v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y v := by
  have : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by exact_mod_cast le_top)
  have hs : extChartAt 𝓘(ℝ, E) x y ∈
      ((extChartAt 𝓘(ℝ, E) x).symm ≫ extChartAt 𝓘(ℝ, E) x₀).source := by
    simp [hy, hy']
  have hθ : DifferentiableAt ℝ (fun z => extChartAt 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x).symm z))
      (extChartAt 𝓘(ℝ, E) x y) := by
    have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℝ, E)) (n := 1) x₀ x hs
    simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
    exact h.differentiableAt one_ne_zero
  have h := congrArg (fun L => L v)
    (mfderiv_comp y hθ.mdifferentiableAt (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) hy))
  rw [mfderiv_eq_fderiv] at h
  have e : (fun z => extChartAt 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x).symm z)) ∘
      extChartAt 𝓘(ℝ, E) x =ᶠ[𝓝 y] extChartAt 𝓘(ℝ, E) x₀ :=
    Filter.eventually_of_mem (extChartAt_source_mem_nhds' (by rwa [extChartAt_source])) fun z hz =>
      congrArg (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x).left_inv hz)
  exact h.symm.trans (congrArg (fun L : E →L[ℝ] E => L v) (e.mfderiv_eq (I := 𝓘(ℝ, E))))

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivative of a strip is that of its coordinates in the chart at the point. -/
theorem mfderivWithin_strip (hu : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u strip p) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u strip p =
      fderivWithin ℝ (fun q => extChartAt 𝓘(ℝ, E) (u p) (u q)) strip p := by
  refine hu.mfderivWithin.trans ?_
  simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  rfl

/-- The operator is given by the formula in the chart at the point. -/
theorem linearisedOperator_eq_coordinateFormula
    (hu : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u strip p) :
    linearisedOperator J u ν p =
      coordinateFormula (fun z => pathInChart 𝓘(ℝ, E) J (u p) (p.1, z))
        (fun q => extChartAt 𝓘(ℝ, E) (u p) (u q)) (fieldInChart (u p) u ν) p := by
  have : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by exact_mod_cast le_top)
  have h1 : fieldInChart (u p) u ν p = ν p := by
    rw [fieldInChart, mfderiv_extChartAt_self]
    rfl
  simp only [linearisedOperator, coordinateFormula, pathInChart_self, h1, mfderivWithin_strip hu]
  rfl

/-- **Independence of the chart.** Where the strip solves the equation, every chart gives the same
value of the operator. -/
theorem mfderiv_linearisedOperator [FiniteDimensional ℝ E] (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J)
    (hp : p ∈ strip) (hu : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u strip p)
    (hν : DifferentiableWithinAt ℝ (fieldInChart (u p) u ν) strip p)
    (he : (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u strip p ((1, 0) : ℝ × ℝ) +
      J p.1 (u p) (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u strip p ((0, 1) : ℝ × ℝ))) = 0)
    {x₀ : X} (hx₀ : u p ∈ (chartAt E x₀).source) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (u p) (linearisedOperator J u ν p) =
      coordinateFormula (fun z => pathInChart 𝓘(ℝ, E) J x₀ (p.1, z))
        (fun q => extChartAt 𝓘(ℝ, E) x₀ (u q)) (fieldInChart x₀ u ν) p := by
  have : IsManifold 𝓘(ℝ, E) 1 X := .of_le (n := ∞) (by exact_mod_cast le_top)
  set φ := extChartAt 𝓘(ℝ, E) (u p)
  set ψ := extChartAt 𝓘(ℝ, E) x₀
  have hsrc : φ (u p) ∈ (φ.symm ≫ ψ).source := by
    simp [φ, ψ, hx₀]
  have hθ : ContDiffAt ℝ 2 (fun z => ψ (φ.symm z)) (φ (u p)) := by
    have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℝ, E)) (n := ∞) x₀ (u p) hsrc
    simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
    exact h.of_le ENat.LEInfty.out
  have hd (x : X) (hx : u p ∈ (chartAt E x).source) :
      DifferentiableAt ℝ (fun z => pathInChart 𝓘(ℝ, E) J x (p.1, z))
        (extChartAt 𝓘(ℝ, E) x (u p)) := by
    have h : ContDiffOn ℝ ∞ (fun z => pathInChart 𝓘(ℝ, E) J x (p.1, z)) (chartAt E x).target :=
      (FloerAnalysis.contDiffOn_pathInChart hJ x).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun z hz => ⟨hp.1, hz⟩
    exact (h.contDiffAt ((chartAt E x).open_target.mem_nhds
      ((chartAt E x).map_source hx))).differentiableAt (by simp)
  have hv : DifferentiableWithinAt ℝ (fun q => φ (u q)) strip p :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.1
      ((mdifferentiableAt_extChartAt (mem_chart_source E (u p))).comp_mdifferentiableWithinAt p hu)
  have hinv : φ.symm (φ (u p)) = u p := extChartAt_to_inv (u p)
  have h : ∀ᶠ x in 𝓝 (u p), x ∈ (chartAt E (u p)).source ∧ x ∈ (chartAt E x₀).source :=
    Filter.inter_mem ((chartAt E (u p)).open_source.mem_nhds (mem_chart_source E (u p)))
      ((chartAt E x₀).open_source.mem_nhds hx₀)
  have hAB : ∀ᶠ z in 𝓝 (φ (u p)),
      (pathInChart 𝓘(ℝ, E) J x₀ (p.1, ψ (φ.symm z))).comp
          (fderiv ℝ (fun z => ψ (φ.symm z)) z) =
        (fderiv ℝ (fun z => ψ (φ.symm z)) z).comp (pathInChart 𝓘(ℝ, E) J (u p) (p.1, z)) := by
    have hc : ContinuousAt φ.symm (φ (u p)) := continuousAt_extChartAt_symm (u p)
    filter_upwards [(hc.tendsto.mono_right (by rw [hinv])).eventually h,
      extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) (u p)] with z hz hz'
    obtain ⟨x, hx, rfl⟩ : ∃ x, x ∈ φ.source ∧ φ x = z := ⟨_, φ.map_target hz', φ.right_inv hz'⟩
    rw [φ.left_inv hx] at hz ⊢
    ext w
    obtain ⟨v, rfl⟩ : ∃ v : TangentSpace 𝓘(ℝ, E) x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v = w :=
      (isInvertible_mfderiv_extChartAt hx).bijective.2 w
    exact ((congrArg _ (fderiv_coordChange hz.1 hz.2 v)).trans (pathInChart_mfderiv hz.2 _ v)).trans
      ((fderiv_coordChange hz.1 hz.2 _).symm.trans (congrArg _ (pathInChart_mfderiv hz.1 _ v).symm))
  have he' : fderivWithin ℝ (fun q => φ (u q)) strip p (1, 0) +
      pathInChart 𝓘(ℝ, E) J (u p) (p.1, φ (u p))
        (fderivWithin ℝ (fun q => φ (u q)) strip p (0, 1)) = 0 := by
    rw [pathInChart_self, ← mfderivWithin_strip hu]
    exact he
  have key := coordinateFormula_comp hp hθ (hd (u p) (mem_chart_source E (u p)))
    (by rw [hinv]; exact hd x₀ hx₀) hv hν hAB he'
  have h1 : ∀ᶠ q in 𝓝[strip] p, ψ (φ.symm (φ (u q))) = ψ (u q) ∧
      fderiv ℝ (fun z => ψ (φ.symm z)) (φ (u q)) (fieldInChart (u p) u ν q) =
        fieldInChart x₀ u ν q := by
    filter_upwards [hu.continuousWithinAt.tendsto.eventually h] with q hq
    exact ⟨congrArg ψ (φ.left_inv (by rw [extChartAt_source]; exact hq.1)),
      fderiv_coordChange hq.1 hq.2 _⟩
  have h2 := fderiv_coordChange (mem_chart_source E (u p)) hx₀ (linearisedOperator J u ν p)
  rw [mfderiv_extChartAt_self] at h2
  rw [← coordinateFormula_congr hp h1, key, ← linearisedOperator_eq_coordinateFormula hu]
  exact h2.symm

end Manifold

section Frame

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **In a frame.** The Cauchy–Riemann operators that are compared with the linearised equation when
the disks are given signs are `D_u`, read in a frame of the tangent spaces along the strip. -/
theorem isLinearization_iff {r : StripRep d X} (hr : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) r.map p) :
    r.IsLinearization J ↔ ∀ ξ ∈ stripSections d, ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 →
      r.frame p (r.operator J ξ p) =
        linearisedOperator J r.map (fun q => (r.frame q (ξ q) : Fin d → ℂ)) p := by
  refine forall₂_congr fun ξ _ => forall_congr' fun p => ?_
  rw [mem_prod, and_iff_left (mem_univ _)]
  refine forall_congr' fun hp => ?_
  simp only [← fderivWithin_of_mem_nhds (strip_mem_nhds hp),
    ← mfderivWithin_strip (hr p hp).mdifferentiableWithinAt]
  rfl

end Frame

section Values

open Complex

/-- **Value.** For multiplication by `i` on the plane the operator is `∂/∂s + i ∂/∂t`.  It vanishes
on the field `s + i t`. -/
theorem linearisedOperator_standard :
    linearisedOperator (X := ℂ) (fun _ _ => I • ContinuousLinearMap.id ℝ ℂ) (fun _ => 0)
      (fun q => (q.1 + q.2 * I : ℂ)) (1 / 2, 0) = (0 : ℂ) := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (q.1 + q.2 * I : ℂ))
      (ofRealCLM.comp (.fst ℝ ℝ ℝ) + (ofRealCLM.comp (.snd ℝ ℝ ℝ)).smulRight I) (1 / 2, 0) :=
    (ofRealCLM.comp (.fst ℝ ℝ ℝ)).hasFDerivAt.add
      ((ofRealCLM.comp (.snd ℝ ℝ ℝ)).smulRight I).hasFDerivAt
  rw [linearisedOperator_eq, fderivWithin_of_mem_nhds (strip_mem_nhds (by norm_num)), hd.fderiv]
  simp
  rfl

/-- A complex structure of the plane that depends on the point: `J (1) = e^{-x} i` and
`J (i) = -e^x` at `x + i y`. -/
noncomputable def growing (z : ℂ) : ℂ →L[ℝ] ℂ :=
  Real.exp (-z.re) • reCLM.smulRight I - Real.exp z.re • imCLM.smulRight 1

/-- The values of the structure. -/
theorem growing_apply (z v : ℂ) :
    growing z v = ⟨-(Real.exp z.re * v.im), Real.exp (-z.re) * v.re⟩ := by
  apply Complex.ext
  · simp only [growing, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, reCLM_apply,
      imCLM_apply, sub_re, smul_re, smul_eq_mul, I_re, one_re, mul_zero, mul_one, zero_sub]
  · simp only [growing, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, reCLM_apply,
      imCLM_apply, sub_im, smul_im, smul_eq_mul, I_im, one_im, mul_zero, mul_one, sub_zero]

/-- It is a complex structure. -/
theorem growing_growing (z v : ℂ) : growing z (growing z v) = -v := by
  have h : Real.exp z.re * Real.exp (-z.re) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [growing_apply, growing_apply]
  apply Complex.ext
  · rw [neg_re]
    linear_combination -v.re * h
  · rw [neg_im]
    linear_combination -v.im * h

/-- **Value.** For this structure the term `(∇_ν J) du/dt` counts: at the strip `u (s, t) = t` the
constant field `1` is mapped to `-i` where `t = 0`. -/
theorem linearisedOperator_growing :
    linearisedOperator (X := ℂ) (fun _ => growing) (fun q => q.2) (fun _ => (1 : ℂ)) (1 / 2, 0) =
      -I := by
  have hu : HasFDerivAt (fun q : ℝ × ℝ => (q.2 : ℂ)) (ofRealCLM.comp (.snd ℝ ℝ ℝ)) (1 / 2, 0) :=
    (ofRealCLM.comp (.snd ℝ ℝ ℝ)).hasFDerivAt
  have hJ : HasFDerivAt growing
      ((-reCLM).smulRight (reCLM.smulRight I) - reCLM.smulRight (imCLM.smulRight (1 : ℂ))) 0 := by
    have h := ((reCLM.hasFDerivAt (x := 0)).neg.exp.smul_const (reCLM.smulRight I)).sub
      ((reCLM.hasFDerivAt (x := 0)).exp.smul_const (imCLM.smulRight (1 : ℂ)))
    refine h.congr_fderiv ?_
    simp
  rw [linearisedOperator_eq, fderivWithin_of_mem_nhds (strip_mem_nhds (by norm_num)),
    fderivWithin_of_mem_nhds (strip_mem_nhds (by norm_num)), hu.fderiv]
  simp only [ofReal_zero, hJ.fderiv, fderiv_fun_const]
  simp
  rfl

end Values

end Published3.LinearisedOperatorTests
