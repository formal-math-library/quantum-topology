import Canon.Other.Proofs.Lemmas.Knot.SphereFold
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Plane
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Canon.Other.Proofs.Lemmas.Topology.PlaneWinding
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Canon.Other.Proofs.QuantumGroup.Unrolled.Periodicity
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedSurface

/-!
# The spheres that grade the non-semisimple topological field theory

For every integer `k` a decorated sphere with two points coloured by `V₀` and opposite signs and,
unless `k = 0`, a third one coloured by the periodicity module `σ^k`. Disjoint union with these
spheres grades the state spaces.

## Main definitions

* `Canon.DecoratedSurface.gradingSphere r k`: the sphere `Ŝ_k`.
-/

noncomputable section

open CategoryTheory Set Metric
open scoped Manifold ContDiff Real unitInterval

namespace Canon.DecoratedSurface

open SphereCurves (sphere₂ southPole)

variable (r : ℕ) [r.AtLeastTwo] (k : ℤ)

/-- The places of the points that are present: the middle one only for `k ≠ 0`. -/
def gradingSlots : List (Fin 3) := if k = 0 then [0, 2] else [0, 1, 2]

lemma nodup_gradingSlots : (gradingSlots k).Nodup := by unfold gradingSlots; split <;> decide

lemma zero_two_mem_gradingSlots : 0 ∈ gradingSlots k ∧ 2 ∈ gradingSlots k := by
  unfold gradingSlots; split <;> decide

/-- The coordinate `-1/2`, `0` or `1/2` of a place. -/
def gradingCoordinate (j : Fin 3) : EuclideanSpace ℝ (Fin 2) := !₂[![-1 / 2, 0, 1 / 2] j, 0]

/-- The framed point of a place: its vector is along the positive real direction. -/
def gradingPoint (j : Fin 3) : TangentBundle (𝓡 2) (UnitSphere 2) :=
  ⟨SpherePlane.point (gradingCoordinate j),
    differential (𝓡 2) (𝓡 2) SpherePlane.point (gradingCoordinate j) (EuclideanSpace.single 0 1)⟩

lemma gradingPoint_proj (j : Fin 3) :
    (gradingPoint j).proj = SpherePlane.point (gradingCoordinate j) := rfl

lemma coe_gradingPoint (j : Fin 3) : ((gradingPoint j).proj : EuclideanSpace ℝ (Fin 3)) =
    ![!₂[-4 / 5, 0, 3 / 5], !₂[0, 0, 1], !₂[4 / 5, 0, 3 / 5]] j := by
  ext i
  fin_cases j <;> fin_cases i <;>
    norm_num [gradingPoint_proj, SpherePlane.point, SpherePlane.embedding, gradingCoordinate]

lemma gradingPoint_injective : Function.Injective fun j ↦ (gradingPoint j).proj := fun i j h ↦ by
  have h' := congrArg (fun p : UnitSphere 2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 0) h
  simp only [coe_gradingPoint] at h'
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h')

lemma gradingPoint_ne_southPole (j : Fin 3) : (gradingPoint j).proj ≠ southPole := fun h ↦ by
  have h' := congrArg (fun p : UnitSphere 2 ↦ (p : EuclideanSpace ℝ (Fin 3)) 2) h
  simp only [coe_gradingPoint] at h'
  fin_cases j <;> simp [southPole] at h' <;> norm_num at h'

/-- The set of the marked points. -/
def gradingSet : Set (UnitSphere 2) :=
  range fun i : Fin (gradingSlots k).length ↦ (gradingPoint ((gradingSlots k).get i)).proj

/-- The function whose only zeros are the two outer points, `(z - 3/5) + i y`. -/
def gradingFunction (X : UnitSphere 2) : ℂ :=
  ((X : EuclideanSpace ℝ (Fin 3)) 2 - 3 / 5 : ℝ) + ((X : EuclideanSpace ℝ (Fin 3)) 1 : ℝ) *
    Complex.I

lemma continuous_gradingFunction : Continuous gradingFunction := by
  unfold gradingFunction; fun_prop

lemma gradingFunction_eq_zero {X : UnitSphere 2} :
    gradingFunction X = 0 ↔ X = (gradingPoint 0).proj ∨ X = (gradingPoint 2).proj := by
  constructor
  · intro h
    have hs := SphereCurves.sum_sq X
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [gradingFunction] at hre him
    have h0 : ((X : EuclideanSpace ℝ (Fin 3)) 0 + 4 / 5) *
        ((X : EuclideanSpace ℝ (Fin 3)) 0 - 4 / 5) = 0 := by
      rw [him] at hs
      linear_combination hs -
        ((X : EuclideanSpace ℝ (Fin 3)) 2 + 3 / 5) * hre
    refine (mul_eq_zero.1 h0).imp (fun e ↦ Subtype.ext ?_) fun e ↦ Subtype.ext ?_ <;>
      (rw [coe_gradingPoint]; ext i; fin_cases i <;> simp <;> linarith)
  · rintro (rfl | rfl) <;>
      · simp [gradingFunction, coe_gradingPoint]

/-- The function off the marked points, nowhere zero. -/
def gradingUnit : C(↥(gradingSet k)ᶜ, {z : ℂ // z ≠ 0}) :=
  ⟨fun X ↦ ⟨gradingFunction X, fun h ↦ by
    obtain ⟨h₀, h₂⟩ := zero_two_mem_gradingSlots k
    obtain ⟨a, ha⟩ := List.mem_iff_get.1 h₀
    obtain ⟨b, hb⟩ := List.mem_iff_get.1 h₂
    rcases gradingFunction_eq_zero.1 h with e | e
    · exact X.2 ⟨a, by simp only; rw [ha, e]⟩
    · exact X.2 ⟨b, by simp only; rw [hb, e]⟩⟩,
    (continuous_gradingFunction.comp continuous_subtype_val).subtype_mk _⟩

/-- The value of a logarithm in turns, times `r - 1`, modulo two. -/
def turnDegree : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  (QuotientAddGroup.mk' _).comp (AddMonoidHom.mulLeft (((r : ℂ) - 1) / (2 * π * Complex.I)))

omit [r.AtLeastTwo] in
lemma turnDegree_mul (n : ℤ) :
    turnDegree r (n * (2 * π * Complex.I)) = QuotientAddGroup.mk ((n : ℂ) * ((r : ℂ) - 1)) := by
  refine congrArg QuotientAddGroup.mk ?_
  show ((r : ℂ) - 1) / (2 * π * Complex.I) * (n * (2 * π * Complex.I)) = _
  have : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp

lemma subsingleton_southPole :
    (Subtype.val ⁻¹' range (fun _ : Fin 1 ↦ southPole) : Set ↥(gradingSet k)ᶜ).Subsingleton := by
  rintro x ⟨i, hi⟩ y ⟨j, hj⟩
  exact Subtype.ext (hi.symm.trans hj)

/-- The class of the sphere. -/
def gradingOmega : RelativeCohomologyOne ↥(gradingSet k)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Subtype.val ⁻¹' range (fun _ : Fin 1 ↦ southPole)) :=
  CircleWinding.logClass (gradingUnit k) (subsingleton_southPole k) (turnDegree r)

/-- The colour of a place. -/
def gradingColour : Fin 3 → UnrolledWeightModule r :=
  ![UnrolledWeightModule.highestWeightModule r 0,
    (UnrolledWeightModule.periodicity r).obj ⟨k⟩,
    UnrolledWeightModule.highestWeightModule r 0]

lemma weightDegree_periodicity :
    UnrolledWeightModule.weightDegree (r := r) (QuotientAddGroup.mk 0)
      ((UnrolledWeightModule.periodicity r).obj ⟨k⟩) := by
  set n : ℤ := if Even r then k else 2 * k with hn
  show UnrolledWeightModule.weightDegree (r := r) (QuotientAddGroup.mk 0)
    (UnrolledWeightModule.lineModule r n)
  refine UnrolledWeightModule.weightDegree_of_iSup (eq_top_iff.2 fun x _ ↦ ?_)
  refine Submodule.mem_iSup_of_mem ((n : ℂ) * r) (Submodule.mem_iSup_of_mem ?_
    (UnrolledWeightModule.mem_weightSpace_lineModule n x))
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ?_)
  by_cases h : Even r
  · obtain ⟨m, hm⟩ := h
    refine ⟨-(n * m), ?_⟩
    rw [hm]; simp; ring
  · refine ⟨-(k * r), ?_⟩
    rw [hn, if_neg h]; simp; ring

lemma gradingOmega_meridian (i : Fin (gradingSlots k).length)
    (γ : C(Circle, ↥(gradingSet k)ᶜ))
    (hγ : IsPointMeridian sphere₂ (gradingSet k)
      (gradingPoint ((gradingSlots k).get i)).proj γ) :
    UnrolledWeightModule.weightDegree
      ((if ![true, true, false] ((gradingSlots k).get i) then (-1 : ℤ) else 1) •
        RelativeCohomologyOne.toHomologyHom (gradingOmega r k) (loopHomologyClass γ))
      (gradingColour r k ((gradingSlots k).get i)) := by
  obtain ⟨φ, hφ, hinj, -, hP, h0, hw⟩ := hγ
  have hc : Continuous φ :=
    continuous_iff_continuousAt.2 fun x ↦ ((hφ x).mdifferentiableAt (by simp)).continuousAt
  have hf : Continuous fun x ↦ gradingFunction (φ x) := continuous_gradingFunction.comp hc
  set g : C(Circle, {z : ℂ // z ≠ 0}) := (gradingUnit k).comp γ with hg
  have hgv : ∀ z, (g z : ℂ) = gradingFunction (φ (CircleWinding.unitVector z)) := fun z ↦
    congrArg gradingFunction (hw z)
  rw [gradingOmega, CircleWinding.toHomologyHom_logClass, ← hg]
  obtain ⟨h₀, h₂⟩ := zero_two_mem_gradingSlots k
  have hmem : ∀ x, gradingFunction (φ x) = 0 → x = 0 := fun x hx ↦ by
    refine (hP x).1 ?_
    obtain ⟨a, ha⟩ := List.mem_iff_get.1 h₀
    obtain ⟨b, hb⟩ := List.mem_iff_get.1 h₂
    rcases gradingFunction_eq_zero.1 hx with e | e
    · exact ⟨a, by simp only; rw [ha, e]⟩
    · exact ⟨b, by simp only; rw [hb, e]⟩
  generalize (gradingSlots k).get i = j at h0 ⊢
  by_cases hj : j = 1
  · subst hj
    have hne : ∀ x, gradingFunction (φ x) ≠ 0 := fun x hx ↦ by
      obtain rfl := hmem x hx
      rw [h0, gradingFunction_eq_zero] at hx
      rcases hx with e | e <;> simpa using gradingPoint_injective e
    have H : g.Homotopic (ContinuousMap.const Circle ⟨gradingFunction (φ 0), hne 0⟩) := ⟨{
      toFun := fun p ↦ ⟨gradingFunction (φ ((1 - (p.1 : ℝ)) • CircleWinding.unitVector p.2)), hne _⟩
      continuous_toFun := (hf.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun z ↦ Subtype.ext (by simp [hgv])
      map_one_left := fun z ↦ Subtype.ext (by simp) }⟩
    rw [CircleWinding.increment_eq_of_homotopic H, CircleWinding.increment_const, map_zero,
      smul_zero]
    exact weightDegree_periodicity r k
  · have hzero : ∀ x, gradingFunction (φ x) = 0 ↔ x = 0 := fun x ↦ ⟨hmem x, fun hx ↦ by
      subst hx
      rw [h0, gradingFunction_eq_zero]
      fin_cases j <;> simp at hj ⊢⟩
    set a : ℝ := ((gradingPoint j).proj : EuclideanSpace ℝ (Fin 3)) 0 with ha
    have hane : a ≠ 0 := by
      rw [ha, coe_gradingPoint]
      fin_cases j <;> simp at hj ⊢
    have hopen : IsOpen {x | 0 < a * ((φ x : UnitSphere 2) : EuclideanSpace ℝ (Fin 3)) 0} :=
      isOpen_lt continuous_const (by fun_prop)
    obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1
      (hopen.mem_nhds (show 0 < a * _ by rw [h0]; exact mul_self_pos.2 hane))
    have hinj' : InjOn (fun x ↦ gradingFunction (φ x)) (closedBall 0 ε) := by
      intro x hx y hy e
      refine hinj (Subtype.ext ?_)
      have hx' := hball hx
      have hy' := hball hy
      have sx := SphereCurves.sum_sq (φ x)
      have sy := SphereCurves.sum_sq (φ y)
      have hre := congrArg Complex.re e
      have him := congrArg Complex.im e
      simp [gradingFunction] at hre him
      simp only [mem_ofPred_eq] at hx' hy'
      have hsq : ((φ x : UnitSphere 2) : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 =
          ((φ y : UnitSphere 2) : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 := by
        rw [hre, him] at sx; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e0 | e0
      · ext c; fin_cases c <;> simp [e0, hre, him]
      · rw [e0] at hx'; linarith
    obtain ⟨m, hm⟩ := CircleWinding.exists_odd_increment_of_zero hf hzero hε hinj' g hgv
    rw [hm, show (2 * (m : ℂ) + 1) = ((2 * m + 1 : ℤ) : ℂ) by push_cast; ring, turnDegree_mul,
      ← QuotientAddGroup.mk_zsmul]
    have hcol : gradingColour r k j = UnrolledWeightModule.highestWeightModule r 0 := by
      fin_cases j <;> simp [gradingColour] at hj ⊢
    rw [hcol]
    refine UnrolledWeightModule.weightDegree_highestWeightModule ?_
    refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ?_)
    split
    · exact ⟨-(((r : ℤ) - 1) * (m + 1)), by simp [UnrolledQuantumGroup.hwWeight]; ring⟩
    · exact ⟨((r : ℤ) - 1) * m, by simp [UnrolledQuantumGroup.hwWeight]; ring⟩

/-- The decorated sphere `Ŝ_k` that carries the degree `k`: two points coloured by `V₀` with the
signs `+` and `-` and, for `k ≠ 0`, a positive point between them coloured by `σ^k`.
The class gives the meridians the degrees of the colours.


-/
def gradingSphere : DecoratedSurface r where
  surface := sphere₂
  lagrangian := ⊤
  isLagrangian := by
    have : Subsingleton (singularHomology 1 (UnitSphere 2)) :=
      subsingleton_singularHomology_sphere (m := 2) finrank_euclideanSpace_fin one_ne_zero
        (by norm_num)
    have : Subsingleton (RealFirstCohomology sphere₂.carrier) :=
      ⟨fun u v ↦ AddMonoidHom.ext fun z ↦ by
        rw [Subsingleton.elim (α := singularHomology 1 (UnitSphere 2)) z 0, map_zero, map_zero]⟩
    exact Submodule.ext fun u ↦ by simp [Subsingleton.elim u 0]
  numComponents := 1
  basePoint := fun _ ↦ southPole
  bijective_component := by
    have : ConnectedSpace (UnitSphere 2) := SpherePlane.connectedSpace
    exact ⟨fun i j _ ↦ Subsingleton.elim i j, fun c ↦ ⟨0,
      Subsingleton.elim (α := ConnectedComponents (UnitSphere 2)) _ c⟩⟩
  numPoints := (gradingSlots k).length
  point i := gradingPoint ((gradingSlots k).get i)
  vector_ne_zero i := SpherePlane.differential_point_ne_zero _ _ (by simp)
  injective_point := gradingPoint_injective.comp (nodup_gradingSlots k).injective_get
  point_ne_basePoint i _ := gradingPoint_ne_southPole _
  sign i := ![true, true, false] ((gradingSlots k).get i)
  colour i := gradingColour r k ((gradingSlots k).get i)
  omega := gradingOmega r k
  omega_meridian := gradingOmega_meridian r k

end Canon.DecoratedSurface

end
