import Canon.Topology.ThreeManifold.EssentialSurface
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic


open Set Topology
open scoped Manifold

noncomputable section

namespace EssentialSliceTorus

theorem finSnoc_apply_zero {n : ℕ} [NeZero n] (p : Fin n → ℝ) (x : ℝ) :
    Fin.snoc (α := fun _ => ℝ) p x 0 = p 0 := by
  have h : (0 : Fin (n + 1)) = Fin.castSucc (0 : Fin n) := Fin.castSucc_zero.symm
  rw [h, Fin.snoc_castSucc]

def appendHomeomorph (n : ℕ) [NeZero n] :
    ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace n) ≃ₜ EuclideanHalfSpace (n + 1) where
  toFun a := ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp a.2.1) (a.1 0)), by
    change 0 ≤ Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp a.2.1) (a.1 0) 0
    rw [finSnoc_apply_zero]
    exact a.2.2⟩
  invFun y := (WithLp.toLp 2 fun _ => y.1 (Fin.last n),
    ⟨WithLp.toLp 2 (Fin.init (α := fun _ => ℝ) (WithLp.ofLp y.1)), by
      change 0 ≤ y.1 (Fin.castSucc 0)
      rw [Fin.castSucc_zero]
      exact y.2⟩)
  left_inv a := by
    obtain ⟨a, y⟩ := a
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext i
      fin_cases i
      simp
    · ext i
      simp
  right_inv y := by
    refine Subtype.ext ?_
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.init]
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    exact Continuous.finSnoc ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp continuous_snd))
      ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)
  continuous_invFun := by
    refine Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => ?_))
      (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _)
    · exact (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val
    · exact (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val

@[instance_reducible]
def circleTimesChartedSpace (n : ℕ) [NeZero n] (Y : Type*) [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace n) Y] :
    ChartedSpace (EuclideanHalfSpace (n + 1)) (Circle × Y) :=
  letI : ChartedSpace (EuclideanHalfSpace (n + 1))
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace n)) :=
    (appendHomeomorph n).toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  ChartedSpace.comp _ (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace n)) _

theorem mem_boundary_circleTimes_iff {n : ℕ} [NeZero n] {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace n) Y] (x : Circle × Y) :
    x ∈ (letI := circleTimesChartedSpace n Y; (𝓡∂ (n + 1)).boundary (Circle × Y)) ↔
      x.2 ∈ (𝓡∂ n).boundary Y := by
  let _ := circleTimesChartedSpace n Y
  have h : extChartAt (𝓡∂ (n + 1)) x x =
      (appendHomeomorph n (chartAt _ x.1 x.1, chartAt _ x.2 x.2)).val := rfl
  change extChartAt (𝓡∂ (n + 1)) x x ∈ frontier (range (𝓡∂ (n + 1))) ↔
    extChartAt (𝓡∂ n) x.2 x.2 ∈ frontier (range (𝓡∂ n))
  rw [h, frontier_range_modelWithCornersEuclideanHalfSpace,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = Fin.snoc (α := fun _ => ℝ) _ _ 0 ↔
    0 = (chartAt (EuclideanHalfSpace n) x.2 x.2).val 0
  rw [finSnoc_apply_zero]

def expHalfLineChart :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1) where
  toFun x := ⟨WithLp.toLp 2 fun _ => Real.exp (x 0), (Real.exp_pos _).le⟩
  invFun y := WithLp.toLp 2 fun _ => Real.log (y.1 0)
  source := univ
  target := {y | 0 < y.1 0}
  map_source' x _ := Real.exp_pos (x 0)
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    ext i
    fin_cases i
    simp
  right_inv' y hy := by
    refine Subtype.ext ?_
    ext i
    fin_cases i
    exact Real.exp_log hy
  open_source := isOpen_univ
  open_target :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ => ?_)) _)
    exact Real.continuous_exp.comp (PiLp.continuous_apply 2 _ 0)
  continuousOn_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun _ => ?_)
    exact Real.continuousOn_log.comp
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).continuousOn
      fun y hy => (ne_of_gt hy)

@[instance_reducible]
def circleHalfLineChartedSpace : ChartedSpace (EuclideanHalfSpace 1) Circle :=
  letI : ChartedSpace (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 1)) :=
    expHalfLineChart.singletonChartedSpace rfl
  ChartedSpace.comp _ (EuclideanSpace ℝ (Fin 1)) _

attribute [local instance] circleHalfLineChartedSpace

@[instance_reducible]
def torusTwoChartedSpace : ChartedSpace (EuclideanHalfSpace 2) (Circle × Circle) :=
  circleTimesChartedSpace 1 _

attribute [local instance] torusTwoChartedSpace

@[instance_reducible]
def torusThreeChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) (Circle × (Circle × Circle)) :=
  circleTimesChartedSpace 2 _

attribute [local instance] torusThreeChartedSpace

theorem boundary_torusTwo_eq_empty : (𝓡∂ 2).boundary (Circle × Circle) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h : x.2 ∈ (𝓡∂ 1).boundary Circle := (mem_boundary_circleTimes_iff x).1 hx
  change extChartAt (𝓡∂ 1) x.2 x.2 ∈ frontier (range (𝓡∂ 1)) at h
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
  exact (Real.exp_pos _).ne h

theorem boundary_torusThree_eq_empty :
    (𝓡∂ 3).boundary (Circle × (Circle × Circle)) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h : x.2 ∈ (𝓡∂ 2).boundary (Circle × Circle) := (mem_boundary_circleTimes_iff x).1 hx
  rw [boundary_torusTwo_eq_empty] at h
  exact h

def sliceTorus : C(Circle × Circle, Circle × (Circle × Circle)) :=
  ⟨fun y => (1, y), by fun_prop⟩

def torusRetraction : C(Circle × (Circle × Circle), Circle × Circle) :=
  ⟨Prod.snd, continuous_snd⟩

def sliceTorusBicollar :
    C(↥(univ : Set (Circle × Circle)) × Icc (-1 : ℝ) 1, Circle × (Circle × Circle)) :=
  ⟨fun z => (Circle.exp (Real.pi * (z.2 : ℝ) / 2), (z.1 : Circle × Circle)),
    (Circle.exp.continuous.comp
      (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).div_const 2))).prodMk
      (continuous_subtype_val.comp continuous_fst)⟩

theorem sliceTorusBicollar_injective : Function.Injective sliceTorusBicollar := by
  intro z z' h
  have h1 : z.1 = z'.1 := Subtype.ext (congrArg Prod.snd h)
  have h2 : (Complex.exp (((Real.pi * (z.2 : ℝ) / 2 : ℝ) : ℂ) * Complex.I)).im =
      (Complex.exp (((Real.pi * (z'.2 : ℝ) / 2 : ℝ) : ℂ) * Complex.I)).im :=
    congrArg (fun w : Circle × (Circle × Circle) => ((w.1 : Circle) : ℂ).im) h
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at h2
  have hπ := Real.pi_pos
  have hz : Real.pi * (z.2 : ℝ) / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith [z.2.2.1, z.2.2.2]
  have hz' : Real.pi * (z'.2 : ℝ) / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith [z'.2.2.1, z'.2.2.2]
  have h3 := Real.injOn_sin hz hz' h2
  have h4 : Real.pi * (z.2 : ℝ) = Real.pi * (z'.2 : ℝ) := by linarith
  exact Prod.ext h1 (Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero h4))

theorem sliceTorus_isEssentialSurface : IsEssentialSurface sliceTorus where
  isClosedEmbedding :=
    sliceTorus.continuous.isClosedEmbedding fun y y' h => congrArg Prod.snd h
  preimage_boundary := by
    rw [boundary_torusThree_eq_empty, boundary_torusTwo_eq_empty, preimage_empty]
  locallyBicollared x := by
    have : CompactSpace (univ : Set (Circle × Circle)) :=
      isCompact_iff_compactSpace.mp isCompact_univ
    refine ⟨univ, isOpen_univ, mem_univ x, sliceTorusBicollar,
      (sliceTorusBicollar.continuous.isClosedEmbedding sliceTorusBicollar_injective).isEmbedding,
      fun y => ?_, fun y hy => ?_⟩
    · refine Prod.ext ?_ rfl
      change Circle.exp (Real.pi * 0 / 2) = 1
      simp
    · rw [boundary_torusTwo_eq_empty] at hy
      exact absurd hy (notMem_empty _)
  injective_map x := by
    refine Function.LeftInverse.injective
      (g := FundamentalGroup.map torusRetraction (sliceTorus x)) fun p => ?_
    induction p using Quotient.inductionOn with
    | h γ => rfl
  boundaryIncompressible α h0 := by
    rw [boundary_torusTwo_eq_empty] at h0
    exact absurd h0 (notMem_empty _)

end EssentialSliceTorus

end
