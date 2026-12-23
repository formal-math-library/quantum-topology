/-
Tests for the cross-ratio, the pre-Bloch group and the Bloch group.
-/
import Canon.RingTheory.KTheory.PreBloch
import Canon.RingTheory.KTheory.Bloch
import Canon.Hyperbolic.ShapeParameter
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Tests for the Bloch group

Values and invariance of the cross-ratio, its inverse twin `Hyperbolic.shapeParameter`, the effect
of permuting the vertices and the sign against the orientation; the five-term relations in two
parameters, the inversion relations as their consequences, the presentation with
`[0] = [1] = [∞] = 0`, and the isomorphism with the group of a field written with the inverse
cross-ratio; the Dehn invariant of an ideal tetrahedron as the part of `ν` in `ℝ ⊗ ℝ / 2π`;
elements inside and outside the Bloch group, among them the sum of the two regular ideal tetrahedra
of the figure-eight knot complement and the generator that belongs to the Weeks manifold.
-/

namespace PreBlochSanity

open PreBloch Additive

open scoped OnePoint TensorProduct

/-- The tetrahedron `0, ∞, 1, z` has the shape `z`. -/
theorem crossRatio_zero_infty_one (z : ℂ) :
    crossRatio ((0 : ℂ) : OnePoint ℂ) ∞ ((1 : ℂ) : OnePoint ℂ) (z : OnePoint ℂ) = z := by
  simp [crossRatio, det, coord]

/-- On four finite points the cross-ratio is the quotient of differences. -/
theorem crossRatio_coe (a b c d : ℂ) : crossRatio (a : OnePoint ℂ) b c d =
    (d - a) * (c - b) / ((d - b) * (c - a)) := by
  simp [crossRatio, det, coord]

/-- The two factors that contain `∞` are deleted. -/
theorem crossRatio_infty (a b c : ℂ) :
    crossRatio (∞ : OnePoint ℂ) a b c = (b - a) / (c - a) ∧
      crossRatio (a : OnePoint ℂ) b ∞ c = (c - a) / (c - b) ∧
      crossRatio (a : OnePoint ℂ) b c ∞ = (c - b) / (c - a) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [crossRatio, det, coord]
  rw [← neg_sub b a, ← neg_sub c a, neg_div_neg_eq]

/-- The cross-ratio is unchanged by a Möbius transformation. -/
theorem crossRatio_smul [DecidableEq ℂ] (g : GL (Fin 2) ℂ) (a b c d : OnePoint ℂ) :
    crossRatio (g • a) (g • b) (g • c) (g • d) = crossRatio a b c d := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
    have := g.det_ne_zero
    rwa [Matrix.det_fin_two] at this
  have key : ∀ p : OnePoint ℂ, ∃ l : ℂ, l ≠ 0 ∧
      g 0 0 * (coord p).1 + g 0 1 * (coord p).2 = l * (coord (g • p)).1 ∧
      g 1 0 * (coord p).1 + g 1 1 * (coord p).2 = l * (coord (g • p)).2 := by
    intro p
    induction p using OnePoint.rec with
    | infty =>
      by_cases h : g 1 0 = 0
      · exact ⟨g 0 0, fun h0 => hdet (by rw [h, h0]; ring), by
          simp [OnePoint.smul_infty_eq_ite, h, coord], by
          simp [OnePoint.smul_infty_eq_ite, h, coord]⟩
      · exact ⟨g 1 0, h, by simp [OnePoint.smul_infty_eq_ite, h, coord, mul_div_cancel₀],
          by simp [OnePoint.smul_infty_eq_ite, h, coord]⟩
    | coe k =>
      by_cases h : g 1 0 * k + g 1 1 = 0
      · refine ⟨g 0 0 * k + g 0 1, fun h0 => hdet ?_, by
          simp [OnePoint.smul_some_eq_ite, h, coord], by
          simp [OnePoint.smul_some_eq_ite, h, coord]⟩
        linear_combination (g 0 0) * h - (g 1 0) * h0
      · exact ⟨g 1 0 * k + g 1 1, h, by
          simp [OnePoint.smul_some_eq_ite, h, coord, mul_div_cancel₀], by
          simp [OnePoint.smul_some_eq_ite, h, coord]⟩
  choose l hl₀ h₁ h₂ using key
  have hd : ∀ p q : OnePoint ℂ, det (g • p) (g • q) =
      (g 0 0 * g 1 1 - g 0 1 * g 1 0) * det p q / (l p * l q) := by
    intro p q
    rw [eq_div_iff (mul_ne_zero (hl₀ p) (hl₀ q))]
    simp only [det]
    linear_combination (-(l q * (coord (g • q)).2)) * h₁ p + (l q * (coord (g • q)).1) * h₂ p
      + (g 1 0 * (coord p).1 + g 1 1 * (coord p).2) * h₁ q
      - (g 0 0 * (coord p).1 + g 0 1 * (coord p).2) * h₂ q
  simp only [crossRatio, hd]
  have := hl₀ a
  have := hl₀ b
  have := hl₀ c
  have := hl₀ d
  field_simp

/-- Four distinct points exist, and their shape is the given number. -/
theorem exists_shape (z : Shape) : ∃ v : Fin 4 → OnePoint ℂ, ∃ hv : Function.Injective v,
    shape v hv = z := by
  refine ⟨![((0 : ℂ) : OnePoint ℂ), ∞, ((1 : ℂ) : OnePoint ℂ), (z.1 : OnePoint ℂ)],
    fun i j h => ?_, Subtype.ext (crossRatio_zero_infty_one z.1)⟩
  fin_cases i <;> fin_cases j <;> simp [z.2.1, z.2.1.symm, z.2.2, z.2.2.symm] at h ⊢

/-- The shape reads the vertices in their order: `(0, ∞, 1, z)` has shape `z`. -/
theorem shape_zero_infty_one :
    ∀ (z : ℂ) (hv : Function.Injective ![((0 : ℂ) : OnePoint ℂ), ∞, ((1 : ℂ) : OnePoint ℂ), ↑z]),
      (shape _ hv).1 = z :=
  fun z _ => crossRatio_zero_infty_one z

/-- The five shapes of five distinct points are those of the relation in two parameters. -/
theorem relation_values (x : Fin 5 → OnePoint ℂ) (hx : Function.Injective x) :
    let s := fun i : Fin 5 =>
      (shape (x ∘ i.succAbove) (hx.comp Fin.succAbove_right_injective)).1
    s 0 ≠ s 1 ∧ s 2 = s 1 / s 0 ∧ s 3 = (1 - (s 0)⁻¹) / (1 - (s 1)⁻¹) ∧
      s 4 = (1 - s 0) / (1 - s 1) := by
  have d : ∀ i j : Fin 5, i ≠ j → det (x i) (x j) ≠ 0 := fun i j hij h =>
    hij (hx ((det_eq_zero_iff _ _).1 h))
  intro s
  have e : ∀ i : Fin 5, s i = crossRatio (x (i.succAbove 0)) (x (i.succAbove 1))
      (x (i.succAbove 2)) (x (i.succAbove 3)) := fun _ => rfl
  have inv : ∀ i : Fin 5, s i ≠ 0 ∧ s i ≠ 1 :=
    fun i => (shape (x ∘ i.succAbove) (hx.comp Fin.succAbove_right_injective)).2
  have h₂ : s 2 = s 1 / s 0 := by
    simp only [e, crossRatio]
    simp [Fin.succAbove, Fin.lt_def]
    have := d 4 0 (by decide); have := d 4 1 (by decide); have := d 4 2 (by decide)
    have := d 3 0 (by decide); have := d 3 1 (by decide); have := d 3 2 (by decide)
    have := d 4 3 (by decide)
    field_simp
  have one : ∀ i : Fin 5, 1 - s i = det (x (i.succAbove 0)) (x (i.succAbove 1)) *
      det (x (i.succAbove 2)) (x (i.succAbove 3)) /
      (det (x (i.succAbove 3)) (x (i.succAbove 1)) * det (x (i.succAbove 2)) (x (i.succAbove 0))) :=
    fun i => by
      rw [e]
      refine (crossRatio_spec ?_).2.2
      rw [show ![x (i.succAbove 0), x (i.succAbove 1), x (i.succAbove 2), x (i.succAbove 3)] =
        x ∘ i.succAbove from funext fun j => by fin_cases j <;> rfl]
      exact hx.comp Fin.succAbove_right_injective
  refine ⟨fun h => (inv 2).2 (by rw [h₂, h, div_self (inv 1).1]), h₂, ?_, ?_⟩
  · rw [show (1 : ℂ) - (s 0)⁻¹ = -(1 - s 0) / s 0 by field_simp [(inv 0).1]; ring,
      show (1 : ℂ) - (s 1)⁻¹ = -(1 - s 1) / s 1 by field_simp [(inv 1).1]; ring, one 0, one 1]
    simp only [e, crossRatio]
    simp [Fin.succAbove, Fin.lt_def]
    have := d 4 0 (by decide); have := d 4 1 (by decide); have := d 4 2 (by decide)
    have := d 3 0 (by decide); have := d 3 1 (by decide); have := d 3 2 (by decide)
    have := d 4 3 (by decide); have := d 3 4 (by decide); have := d 2 1 (by decide)
    have := d 2 0 (by decide); have := d 1 2 (by decide); have := d 0 2 (by decide)
    have := d 1 0 (by decide); have := d 0 1 (by decide)
    field_simp
    simp only [det]
    ring
  · rw [one 0, one 1]
    simp only [e, crossRatio]
    simp [Fin.succAbove, Fin.lt_def]
    have := d 4 0 (by decide); have := d 4 1 (by decide); have := d 4 2 (by decide)
    have := d 3 0 (by decide); have := d 3 1 (by decide); have := d 3 2 (by decide)
    have := d 4 3 (by decide); have := d 3 4 (by decide); have := d 2 1 (by decide)
    have := d 2 0 (by decide); have := d 1 2 (by decide); have := d 0 2 (by decide)
    have := d 1 0 (by decide); have := d 0 1 (by decide)
    field_simp
    simp only [det]
    ring

/-- For `x ≠ y` in `ℂ ∖ {0, 1}` some five distinct points have `x` and `y` as the first two
shapes. -/
theorem exists_relation (x y : Shape) (hxy : x.1 ≠ y.1) :
    ∃ (p : Fin 5 → OnePoint ℂ) (hp : Function.Injective p),
      shape (p ∘ (0 : Fin 5).succAbove) (hp.comp Fin.succAbove_right_injective) = x ∧
      shape (p ∘ (1 : Fin 5).succAbove) (hp.comp Fin.succAbove_right_injective) = y := by
  obtain ⟨⟨x, hx0, hx1⟩, ⟨y, hy0, hy1⟩⟩ := x, y
  simp only at hxy
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hy1' : y - 1 ≠ 0 := sub_ne_zero.2 hy1
  have hne : ∀ t : ℂ, t ≠ 1 → t / (t - 1) ≠ 1 := fun t ht h => by
    rw [div_eq_one_iff_eq (sub_ne_zero.2 ht)] at h
    exact one_ne_zero (show (1 : ℂ) = 0 by linear_combination h)
  have hxy' : y / (y - 1) ≠ x / (x - 1) := fun h => hxy (by
    rw [div_eq_div_iff hy1' hx1'] at h
    linear_combination h)
  refine ⟨![((y / (y - 1) : ℂ) : OnePoint ℂ), ((x / (x - 1) : ℂ) : OnePoint ℂ), ∞,
    ((1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)], fun i j h => ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [hxy', hxy'.symm, hne x hx1, (hne x hx1).symm, hne y hy1, (hne y hy1).symm,
        hx0, hy0, hx1', hy1', eq_comm (a := (0 : ℂ))] at h ⊢
  all_goals
    apply Subtype.ext
    simp [shape, crossRatio, det, coord, Fin.succAbove, Fin.lt_def]
    field_simp
    ring

/-- The five-term relations are the relations in two parameters `x ≠ y`. -/
theorem fiveTermRelations_eq : fiveTermRelations = AddSubgroup.closure {r | ∃ s : Fin 5 → Shape,
    (s 0).1 ≠ (s 1).1 ∧ (s 2).1 = (s 1).1 / (s 0).1 ∧
    (s 3).1 = (1 - (s 0).1⁻¹) / (1 - (s 1).1⁻¹) ∧ (s 4).1 = (1 - (s 0).1) / (1 - (s 1).1) ∧
    r = ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (s i) 1} := by
  refine congrArg AddSubgroup.closure (Set.ext fun r => ⟨?_, ?_⟩)
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := relation_values x hx
    exact ⟨_, h₁, h₂, h₃, h₄, rfl⟩
  · rintro ⟨s, h₁, h₂, h₃, h₄, rfl⟩
    obtain ⟨p, hp, e₀, e₁⟩ := exists_relation (s 0) (s 1) h₁
    obtain ⟨-, k₂, k₃, k₄⟩ := relation_values p hp
    refine ⟨p, hp, Finset.sum_congr rfl fun i _ => ?_⟩
    congr 2
    refine Subtype.ext ?_
    fin_cases i
    · exact congrArg Subtype.val e₀.symm
    · exact congrArg Subtype.val e₁.symm
    · simp only [e₀, e₁] at k₂; exact h₂.trans k₂.symm
    · simp only [e₀, e₁] at k₃; exact h₃.trans k₃.symm
    · simp only [e₀, e₁] at k₄; exact h₄.trans k₄.symm

/-- The symbol of each shape in the Bloch group of the field `ℂ`, taken at the inverse. -/
noncomputable def toField : (Shape →₀ ℤ) →+ BlochGroup ℂ :=
  Finsupp.liftAddHom fun z => zmultiplesHom _ (BlochGroup.symbol z.1⁻¹)

/-- The relations are sent to zero by the inversion of shapes into the Bloch group of the field
`ℂ`, whose relations are written with the inverse cross-ratio: the two copies are linked. -/
theorem toField_fiveTerm {r : Shape →₀ ℤ} (hr : r ∈ fiveTermRelations) : toField r = 0 := by
  suffices h : fiveTermRelations ≤ toField.ker from h hr
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨x, hx, rfl⟩
  let p : Fin 5 → Fin 2 → ℂ := fun i => ![(coord (x i)).1, (coord (x i)).2]
  have hp : ∀ i j, BlochGroup.det2 (p i) (p j) = det (x i) (x j) := fun i j => rfl
  have hmem : -BlochGroup.freeSymbol (BlochGroup.crossRatio (p 1) (p 2) (p 3) (p 4)) +
      BlochGroup.freeSymbol (BlochGroup.crossRatio (p 0) (p 2) (p 3) (p 4)) -
      BlochGroup.freeSymbol (BlochGroup.crossRatio (p 0) (p 1) (p 3) (p 4)) +
      BlochGroup.freeSymbol (BlochGroup.crossRatio (p 0) (p 1) (p 2) (p 4)) -
      BlochGroup.freeSymbol (BlochGroup.crossRatio (p 0) (p 1) (p 2) (p 3)) ∈
      BlochGroup.fiveTermRelations ℂ :=
    AddSubgroup.subset_closure ⟨p, fun i j hij h => hij (hx ((det_eq_zero_iff _ _).1
      ((hp i j).symm.trans h))), rfl⟩
  have e : ∀ a b c d : Fin 5, BlochGroup.crossRatio (p a) (p b) (p c) (p d) =
      (crossRatio (x a) (x b) (x c) (x d))⁻¹ := fun a b c d => by
    simp only [BlochGroup.crossRatio, crossRatio, hp, inv_div, det]
    ring
  have h0 := (QuotientAddGroup.eq_zero_iff _).2 hmem
  simp only [e, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_neg] at h0
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
  simp only [toField, Fin.sum_univ_five, map_add, map_zsmul, Finsupp.liftAddHom_apply_single,
    zmultiplesHom_apply, one_smul, BlochGroup.symbol, shape, Function.comp_apply]
  norm_num [Fin.succAbove, pow_succ]
  rw [← neg_eq_zero]
  refine Eq.trans ?_ h0
  abel

/-- A five-term combination of symbols is zero. -/
theorem sum_symbol_eq_zero (x : Fin 5 → OnePoint ℂ) (hx : Function.Injective x) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) •
      Group.symbol (shape (x ∘ i.succAbove) (hx.comp Fin.succAbove_right_injective)) = 0 := by
  simp only [Group.symbol, ← map_zsmul, ← map_sum]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨x, hx, rfl⟩)

/-- `ν` sends a symbol to twice the wedge of `z` and `1 - z`. -/
theorem nu_symbol (z : Shape) : nu (Group.symbol z) = (2 : ℤ) • exteriorPower.ιMulti ℤ 2
    ![ofMul (Units.mk0 z.1 z.2.1), ofMul (Units.mk0 (1 - z.1) (sub_ne_zero.2 z.2.2.symm))] := by
  rw [nu, Group.symbol, QuotientAddGroup.mk'_apply]
  erw [QuotientAddGroup.lift_mk]
  simp [Shape.units]

/-- The homomorphism from `ℂˣ ∧ ℂˣ` to `ℝ ⊗ ℝ / 2π`, lengths times angles, with
`a ∧ b ↦ log |b| ⊗ arg a - log |a| ⊗ arg b`. -/
noncomputable def lengthAngle : ⋀[ℤ]^2 (Additive ℂˣ) →ₗ[ℤ] ℝ ⊗[ℤ] Real.Angle :=
  let l : Additive ℂˣ →+ ℝ := AddMonoidHom.mk' (fun a => Real.log ‖((toMul a : ℂˣ) : ℂ)‖)
    fun a b => by simp [Real.log_mul]
  let t : Additive ℂˣ →+ Real.Angle :=
    AddMonoidHom.mk' (fun a => (((toMul a : ℂˣ) : ℂ).arg : Real.Angle))
      fun a b => by simp [Complex.arg_mul_coe_angle]
  exteriorPower.alternatingMapLinearEquiv
    { MultilinearMap.mk' (fun v : Fin 2 → Additive ℂˣ =>
          l (v 1) ⊗ₜ[ℤ] t (v 0) - l (v 0) ⊗ₜ[ℤ] t (v 1))
        (fun v i x y => by
          fin_cases i <;> simp [TensorProduct.add_tmul, TensorProduct.tmul_add] <;> abel)
        (fun v i c x => by
          fin_cases i <;> simp [map_zsmul, TensorProduct.smul_tmul', smul_sub]) with
      map_eq_zero_of_eq' := fun v i j h hij => by
        fin_cases i <;> fin_cases j <;> simp_all }

/-- The value of `lengthAngle` at a wedge. -/
theorem lengthAngle_wedge (a b : ℂˣ) : lengthAngle (exteriorPower.ιMulti ℤ 2 ![ofMul a, ofMul b]) =
    Real.log ‖(b : ℂ)‖ ⊗ₜ[ℤ] ((a : ℂ).arg : Real.Angle) -
      Real.log ‖(a : ℂ)‖ ⊗ₜ[ℤ] ((b : ℂ).arg : Real.Angle) := by
  rw [lengthAngle, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- A flat edge does not count in the Dehn invariant: `r ⊗ π = (r / 2) ⊗ 2π = 0`. -/
theorem tmul_pi (r : ℝ) : r ⊗ₜ[ℤ] (Real.pi : Real.Angle) = 0 := by
  have h : r = (2 : ℤ) • (r / 2) := by simp; ring
  rw [h, TensorProduct.smul_tmul]
  simp

/-- The Dehn invariant of an ideal tetrahedron is the part of `ν` in `ℝ ⊗ ℝ / 2π`. Horospheres at
the four vertices, of any sizes, cut the edge from `vᵢ` to `vⱼ` to the length
`2 log |vᵢ - vⱼ| + hᵢ + hⱼ`; the dihedral angle there is the argument of the cross-ratio of the
vertices in an even order that begins with `vᵢ` and `vⱼ`. The sum over the six edges of the length
times the angle is the value of `ν`, and so does not depend on the horospheres. -/
theorem dehn_invariant (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v) (h : Fin 4 → ℝ)
    (l : Fin 4 → Fin 4 → ℝ) (hl : ∀ i j, l i j = 2 * Real.log ‖det (v i) (v j)‖ + h i + h j)
    (t : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Real.Angle)
    (ht : ∀ i j k m, t i j k m = (crossRatio (v i) (v j) (v k) (v m)).arg) :
    l 0 1 ⊗ₜ[ℤ] t 0 1 2 3 + l 2 3 ⊗ₜ[ℤ] t 2 3 0 1 + l 0 2 ⊗ₜ[ℤ] t 0 2 3 1 +
      l 1 3 ⊗ₜ[ℤ] t 1 3 2 0 + l 0 3 ⊗ₜ[ℤ] t 0 3 1 2 + l 1 2 ⊗ₜ[ℤ] t 1 2 0 3 =
      lengthAngle (nu (Group.symbol (shape v hv))) := by
  have d : ∀ i j : Fin 4, i ≠ j → det (v i) (v j) ≠ 0 := fun i j hij e =>
    hij (hv ((det_eq_zero_iff _ _).1 e))
  have sw : ∀ i j : Fin 4, det (v j) (v i) = -det (v i) (v j) := fun i j => by
    simp only [det]; ring
  have inj : Function.Injective ![v 0, v 1, v 2, v 3] := by
    rwa [show ![v 0, v 1, v 2, v 3] = v from funext fun i => by fin_cases i <;> rfl]
  have d01 := d 0 1 (by decide)
  have d02 := d 0 2 (by decide)
  have d03 := d 0 3 (by decide)
  have d12 := d 1 2 (by decide)
  have d13 := d 1 3 (by decide)
  have d23 := d 2 3 (by decide)
  have hz0 := (shape v hv).2.1
  have hz1 := sub_ne_zero.2 (shape v hv).2.2.symm
  rw [nu_symbol, map_zsmul, lengthAngle_wedge, Units.val_mk0, Units.val_mk0]
  have c : crossRatio (v 0) (v 1) (v 2) (v 3) = (shape v hv).1 := rfl
  generalize (shape v hv).1 = z at hz0 hz1 c ⊢
  have ez : z = det (v 0) (v 3) * det (v 1) (v 2) / (det (v 1) (v 3) * det (v 0) (v 2)) := by
    rw [← c, crossRatio, sw 0 3, sw 1 2, sw 1 3, sw 0 2]; ring
  have e1 : 1 - z = det (v 0) (v 1) * det (v 2) (v 3) / (det (v 1) (v 3) * det (v 0) (v 2)) := by
    rw [← c, (crossRatio_spec inj).2.2, sw 1 3, sw 0 2]; ring
  -- opposite edges have the same cross-ratio
  have c0 : crossRatio (v 2) (v 3) (v 0) (v 1) = z := by
    rw [ez, crossRatio]; ring
  have c1 : crossRatio (v 0) (v 3) (v 1) (v 2) = (1 - z)⁻¹ := by
    rw [e1, crossRatio, sw 0 2, sw 0 1, inv_div]; ring
  have c1' : crossRatio (v 1) (v 2) (v 0) (v 3) = (1 - z)⁻¹ := by
    rw [e1, crossRatio, sw 1 3, sw 2 3, inv_div]; ring
  have c2 : crossRatio (v 0) (v 2) (v 3) (v 1) = -((1 - z) * z⁻¹) := by
    rw [e1, ez, crossRatio, sw 0 1, sw 2 3, sw 0 3, inv_div]
    field_simp
  have c2' : crossRatio (v 1) (v 3) (v 2) (v 0) = -((1 - z) * z⁻¹) := by
    rw [e1, ez, crossRatio, sw 1 2, inv_div]
    field_simp
  have a1 : (((1 - z)⁻¹).arg : Real.Angle) = -(1 - z).arg := Complex.arg_inv_coe_angle _
  have a2 : ((-((1 - z) * z⁻¹)).arg : Real.Angle) = (1 - z).arg - z.arg + Real.pi := by
    rw [Complex.arg_neg_coe_angle (mul_ne_zero hz1 (inv_ne_zero hz0)),
      Complex.arg_mul_coe_angle hz1 (inv_ne_zero hz0), Complex.arg_inv_coe_angle, ← sub_eq_add_neg]
  have n0 : Real.log ‖z‖ = Real.log ‖det (v 0) (v 3)‖ + Real.log ‖det (v 1) (v 2)‖ -
      (Real.log ‖det (v 1) (v 3)‖ + Real.log ‖det (v 0) (v 2)‖) := by
    rw [ez, norm_div, norm_mul, norm_mul, Real.log_div, Real.log_mul, Real.log_mul] <;>
      simp [d02, d03, d12, d13]
  have n1 : Real.log ‖1 - z‖ = Real.log ‖det (v 0) (v 1)‖ + Real.log ‖det (v 2) (v 3)‖ -
      (Real.log ‖det (v 1) (v 3)‖ + Real.log ‖det (v 0) (v 2)‖) := by
    rw [e1, norm_div, norm_mul, norm_mul, Real.log_div, Real.log_mul, Real.log_mul] <;>
      simp [d01, d02, d13, d23]
  simp only [hl, ht, c, c0, c1, c1', c2, c2', a1, a2, n0, n1, two_mul, two_zsmul]
  simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_neg,
    TensorProduct.add_tmul, TensorProduct.sub_tmul, tmul_pi]
  abel

/-- The symbol of `1/2` lies in the Bloch group. -/
theorem symbol_half_mem :
    Group.symbol ⟨1 / 2, by norm_num, by norm_num⟩ ∈ blochGroup := by
  show nu _ = 0
  rw [nu_symbol, (exteriorPower.ιMulti ℤ 2).map_eq_zero_of_eq _ (i := 0) (j := 1) ?_ (by decide),
    smul_zero]
  apply Additive.toMul.injective
  ext
  norm_num

/-- The symbol of `3` does not lie in the Bloch group, so neither group is trivial. -/
theorem symbol_three_notMem : Group.symbol ⟨3, by norm_num, by norm_num⟩ ∉ blochGroup := by
  have hind : LinearIndependent ℚ ![Real.log 3, Real.log 2] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have hq : ∀ m n : ℤ, (m : ℝ) * Real.log 3 + n * Real.log 2 = 0 → m = 0 ∧ n = 0 := by
      intro m n hmn
      have habs : (m.natAbs : ℝ) * Real.log 3 = (n.natAbs : ℝ) * Real.log 2 := by
        have h := congrArg abs (eq_neg_of_add_eq_zero_left hmn)
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (Real.log_pos (by norm_num)),
          abs_of_pos (Real.log_pos (by norm_num))] at h
        simpa [Nat.cast_natAbs] using h
      rw [← Real.log_pow, ← Real.log_pow] at habs
      have hpow : (3 : ℕ) ^ m.natAbs = 2 ^ n.natAbs := by
        exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity))
          (Set.mem_Ioi.2 (by positivity)) habs
      rcases Nat.eq_zero_or_pos m.natAbs with h0 | h0
      · rw [h0, pow_zero, eq_comm, Nat.pow_eq_one] at hpow
        exact ⟨Int.natAbs_eq_zero.1 h0, Int.natAbs_eq_zero.1 (hpow.resolve_left (by norm_num))⟩
      · have h3 : 3 ∣ 2 ^ n.natAbs := hpow ▸ dvd_pow_self 3 h0.ne'
        exact absurd (Nat.prime_three.dvd_of_dvd_pow h3) (by norm_num)
    have h' : ((s.num * t.den : ℤ) : ℝ) * Real.log 3 + ((t.num * s.den : ℤ) : ℝ) * Real.log 2
        = 0 := by
      have hs : ((s.num : ℝ)) = (s : ℝ) * s.den := by exact_mod_cast (Rat.mul_den_eq_num s).symm
      have ht : ((t.num : ℝ)) = (t : ℝ) * t.den := by exact_mod_cast (Rat.mul_den_eq_num t).symm
      simp only [Rat.smul_def] at h
      push_cast
      rw [hs, ht]
      linear_combination ((s.den : ℝ) * t.den) * h
    obtain ⟨hm, hn⟩ := hq _ _ h'
    exact ⟨Rat.num_eq_zero.1 ((mul_eq_zero.1 hm).resolve_right (by simp)),
      Rat.num_eq_zero.1 ((mul_eq_zero.1 hn).resolve_right (by simp))⟩
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective
    (Fintype.linearCombination ℚ ![Real.log 3, Real.log 2])
    (LinearMap.ker_eq_bot.2 hind.fintypeLinearCombination_injective)
  have hf' : ∀ v, f (Fintype.linearCombination ℚ ![Real.log 3, Real.log 2] v) = v :=
    fun v => LinearMap.congr_fun hf v
  have f3 : f (Real.log 3) = ![1, 0] := by
    simpa [Fintype.linearCombination_apply] using hf' ![1, 0]
  have f2 : f (Real.log 2) = ![0, 1] := by
    simpa [Fintype.linearCombination_apply] using hf' ![0, 1]
  let ℓ : Additive ℂˣ →+ (Fin 2 → ℚ) := f.toAddMonoidHom.comp
    (AddMonoidHom.mk' (fun a => Real.log ‖((toMul a : ℂˣ) : ℂ)‖) fun a b => by
      simp [Real.log_mul])
  let A : Additive ℂˣ [⋀^Fin 2]→ₗ[ℤ] ℚ :=
    { MultilinearMap.mk' (fun v : Fin 2 → Additive ℂˣ => ℓ (v 0) 0 * ℓ (v 1) 1 - ℓ (v 0) 1 * ℓ (v 1) 0)
        (fun v i x y => by fin_cases i <;> simp <;> ring)
        (fun v i c x => by fin_cases i <;> simp <;> ring) with
      map_eq_zero_of_eq' := fun v i j h hij => by
        fin_cases i <;> fin_cases j <;> simp_all <;> ring }
  intro h
  have h' : nu (Group.symbol ⟨3, by norm_num, by norm_num⟩) = 0 := h
  rw [nu_symbol] at h'
  have h'' := congrArg (exteriorPower.alternatingMapLinearEquiv A) h'
  rw [map_zsmul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, map_zero] at h''
  norm_num [A, ℓ, f2, f3] at h''

/-- The symbol of a real shape need not vanish: that of the real number `3` does not. -/
theorem symbol_real_ne_zero : Group.symbol ⟨3, by norm_num, by norm_num⟩ ≠ 0 :=
  fun h => symbol_three_notMem (h ▸ zero_mem _)

/-- The symbols of the shapes that are not real generate `P(ℂ)`: a five-term relation with one real
shape and the four others not real expresses the symbol of a real one through them. -/
theorem closure_symbol_nonreal :
    AddSubgroup.closure {g : Group | ∃ z : Shape, z.1.im ≠ 0 ∧ g = Group.symbol z} = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  set K := AddSubgroup.closure {g : Group | ∃ z : Shape, z.1.im ≠ 0 ∧ g = Group.symbol z}
  have key : ∀ z : Shape, Group.symbol z ∈ K := fun z => by
    by_cases hz : z.1.im = 0
    · let u : Shape := ⟨Complex.I, Complex.I_ne_zero, fun h => by
        simpa using congrArg Complex.im h⟩
      have huz : u.1 ≠ z.1 := fun h => by simpa [u, hz] using congrArg Complex.im h
      obtain ⟨p, hp, e₀, e₁⟩ := exists_relation u z huz
      obtain ⟨-, k₂, k₃, k₄⟩ := relation_values p hp
      have hre : z.1.re ≠ 0 := fun h => z.2.1 (Complex.ext h hz)
      have hre1 : 1 - z.1.re ≠ 0 := fun h => z.2.2 (Complex.ext (sub_eq_zero.1 h).symm hz)
      have hzr : z.1 = (z.1.re : ℂ) := Complex.ext rfl (by simp [hz])
      let s := fun i : Fin 5 =>
        shape (p ∘ i.succAbove) (hp.comp Fin.succAbove_right_injective)
      have h0 : s 0 = u := e₀
      have h1 : s 1 = z := e₁
      have mem : ∀ i : Fin 5, i ≠ 1 → Group.symbol (s i) ∈ K := fun i hi =>
        AddSubgroup.subset_closure ⟨s i, by
          fin_cases i
          · show (s 0).1.im ≠ 0
            simp [h0, u]
          · exact absurd rfl hi
          · show (s 2).1.im ≠ 0
            rw [show (s 2).1 = (s 1).1 / (s 0).1 from k₂, h0, h1, hzr]
            simp [u, hre]
          · show (s 3).1.im ≠ 0
            rw [show (s 3).1 = (1 - (s 0).1⁻¹) / (1 - (s 1).1⁻¹) from k₃, h0, h1, hzr]
            show ((1 - Complex.I⁻¹) / (1 - ((z.1.re : ℂ))⁻¹)).im ≠ 0
            rw [show (1 : ℂ) - ((z.1.re : ℂ))⁻¹ = ((1 - z.1.re⁻¹ : ℝ) : ℂ) by simp,
              Complex.div_ofReal_im]
            have : 1 - z.1.re⁻¹ ≠ 0 := fun h => hre1 (by field_simp at h; linarith)
            simp [this]
          · show (s 4).1.im ≠ 0
            rw [show (s 4).1 = (1 - (s 0).1) / (1 - (s 1).1) from k₄, h0, h1, hzr]
            show ((1 - Complex.I) / (1 - (z.1.re : ℂ))).im ≠ 0
            rw [show (1 : ℂ) - (z.1.re : ℂ) = ((1 - z.1.re : ℝ) : ℂ) by simp,
              Complex.div_ofReal_im]
            simp [hre1], rfl⟩
      have hs : ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Group.symbol (s i) = 0 :=
        sum_symbol_eq_zero p hp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin 5))] at hs
      have hrest := AddSubgroup.sum_mem K fun i (hi : i ∈ Finset.univ.erase (1 : Fin 5)) =>
        AddSubgroup.zsmul_mem K (mem i (Finset.ne_of_mem_erase hi)) ((-1 : ℤ) ^ (i : ℕ))
      have he : (-1 : ℤ) ^ ((1 : Fin 5) : ℕ) • Group.symbol (s 1) ∈ K := by
        rw [eq_neg_of_add_eq_zero_left hs]
        exact K.neg_mem hrest
      simpa [h1] using he
    · exact AddSubgroup.subset_closure ⟨z, hz, rfl⟩
  induction g using QuotientAddGroup.induction_on with
  | _ c =>
    induction c using Finsupp.induction_linear with
    | zero => exact K.zero_mem
    | add a b ha hb => exact K.add_mem (ha trivial) (hb trivial)
    | single z n =>
      have : (Finsupp.single z n : Shape →₀ ℤ) = n • Finsupp.single z 1 := by simp
      rw [this]
      exact K.zsmul_mem (key z) n

/-- The pre-Bloch group has more than one element. -/
theorem nontrivial_group : Nontrivial Group :=
  ⟨⟨Group.symbol ⟨3, by norm_num, by norm_num⟩, 0, fun h =>
    symbol_three_notMem (h ▸ zero_mem _)⟩⟩

/-- The shape parameter of the hyperbolic library is the inverse of the cross-ratio. -/
theorem crossRatio_eq_inv_shapeParameter (v : Fin 4 → OnePoint ℂ) :
    crossRatio (v 0) (v 1) (v 2) (v 3) = (Hyperbolic.shapeParameter v)⁻¹ := by
  have hc : ∀ x : OnePoint ℂ, Hyperbolic.homogeneousCoord x = coord x := fun x => by
    induction x using OnePoint.rec <;> rfl
  simp only [crossRatio, Hyperbolic.shapeParameter, Hyperbolic.idealBracket, hc, det, inv_div]
  ring

/-- Interchanging the first two or the last two vertices inverts the shape; interchanging the
middle ones gives `z / (z - 1)`. -/
theorem shape_comp_swap (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v) :
    (shape (v ∘ Equiv.swap 0 1) (hv.comp (Equiv.injective _))).1 = (shape v hv).1⁻¹ ∧
      (shape (v ∘ Equiv.swap 1 2) (hv.comp (Equiv.injective _))).1 =
        (shape v hv).1 / ((shape v hv).1 - 1) ∧
      (shape (v ∘ Equiv.swap 2 3) (hv.comp (Equiv.injective _))).1 = (shape v hv).1⁻¹ := by
  have h : Function.Injective ![v 0, v 1, v 2, v 3] := by
    rwa [show ![v 0, v 1, v 2, v 3] = v from funext fun i => by fin_cases i <;> rfl]
  refine ⟨?_, ?_, ?_⟩
  · simp [shape, crossRatio, Equiv.swap_apply_def, inv_div]
  · have d : ∀ i j : Fin 4, i ≠ j → det (v i) (v j) ≠ 0 := fun i j hij e =>
      hij (hv ((det_eq_zero_iff _ _).1 e))
    simp [shape, Equiv.swap_apply_def]
    rw [← neg_sub (1 : ℂ), div_neg, (crossRatio_spec h).2.2, crossRatio, crossRatio,
      div_div_div_cancel_right₀ (mul_ne_zero (d 3 1 (by decide)) (d 2 0 (by decide))),
      ← neg_div]
    congr 1 <;> simp only [det] <;> ring
  · simp [shape, crossRatio, Equiv.swap_apply_def, inv_div, det]
    ring

/-- An even permutation of the vertices gives `z`, `1 - 1/z` or `1/(1 - z)`, an odd one `1/z`,
`z/(z - 1)` or `1 - z`. -/
theorem shape_comp_perm (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v)
    (σ : Equiv.Perm (Fin 4)) :
    let z := (shape v hv).1
    let w := (shape (v ∘ σ) (hv.comp σ.injective)).1
    (Equiv.Perm.sign σ = 1 → w = z ∨ w = 1 - z⁻¹ ∨ w = (1 - z)⁻¹) ∧
      (Equiv.Perm.sign σ = -1 → w = z⁻¹ ∨ w = z / (z - 1) ∨ w = 1 - z) := by
  have key : ∀ τ ∈ Submonoid.closure (Set.range fun i : Fin 3 =>
      Equiv.swap i.castSucc i.succ), ∀ (u : Fin 4 → OnePoint ℂ) (hu : Function.Injective u),
      let z := (shape u hu).1
      let w := (shape (u ∘ τ) (hu.comp τ.injective)).1
      (Equiv.Perm.sign τ = 1 → w = z ∨ w = 1 - z⁻¹ ∨ w = (1 - z)⁻¹) ∧
        (Equiv.Perm.sign τ = -1 → w = z⁻¹ ∨ w = z / (z - 1) ∨ w = 1 - z) := by
    intro τ hτ
    induction hτ using Submonoid.closure_induction_left with
    | one => exact fun u hu => ⟨fun _ => Or.inl rfl, fun h => absurd h (by decide)⟩
    | mul_left s hs τ _ ih =>
      intro u hu z w
      obtain ⟨i, rfl⟩ := hs
      have hz : z ≠ 0 ∧ z ≠ 1 := (shape u hu).2
      have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 hz.2.symm
      have h1' : z - 1 ≠ 0 := sub_ne_zero.2 hz.2
      have h0 := hz.1
      have hs : Equiv.Perm.sign (Equiv.swap i.castSucc i.succ * τ) = -Equiv.Perm.sign τ := by
        rw [map_mul, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ).ne, neg_one_mul]
      obtain ⟨e₀, e₁, e₂⟩ := shape_comp_swap u hu
      -- the six values at the two possible shapes after one transposition
      have q₁ : (1 : ℂ) - z⁻¹⁻¹ = 1 - z := by rw [inv_inv]
      have q₂ : ((1 : ℂ) - z⁻¹)⁻¹ = z / (z - 1) := by field_simp
      have q₃ : z⁻¹ / (z⁻¹ - 1) = (1 - z)⁻¹ := by field_simp
      have q₄ : (1 : ℂ) - (z / (z - 1))⁻¹ = z⁻¹ := by field_simp; ring
      have q₅ : ((1 : ℂ) - z / (z - 1))⁻¹ = 1 - z := by
        rw [one_sub_div h1']
        field_simp
        ring
      have q₆ : (z / (z - 1))⁻¹ = 1 - z⁻¹ := by field_simp
      have q₇ : z / (z - 1) / (z / (z - 1) - 1) = z := by
        rw [div_sub_one h1']
        field_simp
        ring
      have q₈ : (1 : ℂ) - z / (z - 1) = (1 - z)⁻¹ := by
        rw [one_sub_div h1', inv_eq_one_div, div_eq_div_iff h1' h1]
        ring
      obtain ⟨he, ho⟩ := ih (u ∘ Equiv.swap i.castSucc i.succ) (hu.comp (Equiv.injective _))
      have ha : (shape (u ∘ Equiv.swap i.castSucc i.succ) (hu.comp (Equiv.injective _))).1 = z⁻¹ ∨
          (shape (u ∘ Equiv.swap i.castSucc i.succ) (hu.comp (Equiv.injective _))).1 =
            z / (z - 1) := by
        fin_cases i
        exacts [Or.inl e₀, Or.inr e₁, Or.inl e₂]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have o := ho (by rw [← neg_neg (Equiv.Perm.sign τ), ← hs, h])
        rcases ha with ha | ha <;> rw [ha] at o
        · rw [inv_inv, q₃] at o
          rcases o with e | e | e
          exacts [Or.inl e, Or.inr (Or.inr e), Or.inr (Or.inl e)]
        · rw [q₆, q₇, q₈] at o
          rcases o with e | e | e
          exacts [Or.inr (Or.inl e), Or.inl e, Or.inr (Or.inr e)]
      · have o := he (by rw [← neg_neg (Equiv.Perm.sign τ), ← hs, h, neg_neg])
        rcases ha with ha | ha <;> rw [ha] at o
        · rw [q₁, q₂] at o
          rcases o with e | e | e
          exacts [Or.inl e, Or.inr (Or.inr e), Or.inr (Or.inl e)]
        · rw [q₄, q₅] at o
          rcases o with e | e | e
          exacts [Or.inr (Or.inl e), Or.inl e, Or.inr (Or.inr e)]
  exact key σ (by rw [Equiv.Perm.mclosure_swap_castSucc_succ 3]; trivial) v hv

/-- The shapes at the three edges `z₀z₁`, `z₀z₃`, `z₀z₂` out of the first vertex are `z`,
`z' = 1/(1 - z)`, `z'' = 1 - 1/z`, with product `-1`. -/
theorem shape_three_edges (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v) :
    let z := (shape v hv).1
    crossRatio (v 0) (v 3) (v 1) (v 2) = (1 - z)⁻¹ ∧
      crossRatio (v 0) (v 2) (v 3) (v 1) = 1 - z⁻¹ ∧
      z * (1 - z)⁻¹ * (1 - z⁻¹) = -1 := by
  intro z
  have h : Function.Injective ![v 0, v 1, v 2, v 3] := by
    rwa [show ![v 0, v 1, v 2, v 3] = v from funext fun i => by fin_cases i <;> rfl]
  have hz : z ≠ 0 ∧ z ≠ 1 := (shape v hv).2
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 hz.2.symm
  have hz' : z = crossRatio (v 0) (v 1) (v 2) (v 3) := rfl
  have d : ∀ i j : Fin 4, i ≠ j → det (v i) (v j) ≠ 0 := fun i j hij e =>
    hij (hv ((det_eq_zero_iff _ _).1 e))
  have d30 := d 3 0 (by decide)
  have d21 := d 2 1 (by decide)
  have e : ∀ i j, det (v i) (v j) = -det (v j) (v i) := fun i j => by simp only [det]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hz', (crossRatio_spec h).2.2, inv_div, crossRatio, e 2 0, e 1 3, e 1 0, e 2 3, e 3 2]
    ring_nf
  · rw [hz', crossRatio, crossRatio, inv_div, one_sub_div (mul_ne_zero d30 d21),
      div_eq_div_iff (mul_ne_zero (d 1 2 (by decide)) (d 3 0 (by decide)))
        (mul_ne_zero d30 d21)]
    simp only [det]
    ring
  · field_simp [hz.1, h1]
    ring

/-- Seen from the second vertex at `∞`, the shape is in the upper half plane exactly when the
other three vertices turn counterclockwise. -/
theorem im_shape_pos_iff_counterclockwise (a c d : ℂ) (hac : c ≠ a) :
    0 < (crossRatio (a : OnePoint ℂ) ∞ c d).im ↔
      0 < (c - a).re * (d - a).im - (c - a).im * (d - a).re := by
  have e : crossRatio (a : OnePoint ℂ) ∞ c d = (d - a) / (c - a) := by
    simp [crossRatio, det, coord]
    rw [← neg_sub d a, ← neg_sub c a, neg_div_neg_eq]
  rw [e, Complex.div_im, ← sub_div, div_pos_iff_of_pos_right
    (Complex.normSq_pos.2 (sub_ne_zero.2 hac))]
  constructor <;> intro h <;> linarith

/-- In the upper half plane the principal logarithms of `z`, `z'`, `z''` sum to `π i`, in the
lower one to `-π i`. -/
theorem log_add_log_add_log (z : ℂ) :
    (0 < z.im → Complex.log z + Complex.log (1 - z)⁻¹ + Complex.log (1 - z⁻¹) =
        Real.pi * Complex.I) ∧
      (z.im < 0 → Complex.log z + Complex.log (1 - z)⁻¹ + Complex.log (1 - z⁻¹) =
        -(Real.pi * Complex.I)) := by
  have pos : ∀ w : ℂ, 0 < w.im → Complex.log w + Complex.log (1 - w)⁻¹ +
      Complex.log (1 - w⁻¹) = Real.pi * Complex.I := by
    intro w hw
    have w0 : w ≠ 0 := fun e => by simp [e] at hw
    have w1 : 1 - w ≠ 0 := fun e => by
      have := congrArg Complex.im e
      simp at this
      exact hw.ne' this
    have i1 : 0 < ((1 - w)⁻¹).im := by
      rw [Complex.inv_im]
      exact div_pos (by simpa using hw) (Complex.normSq_pos.2 w1)
    have i2 : 0 < (1 - w⁻¹).im := by
      rw [Complex.sub_im, Complex.inv_im, Complex.one_im, zero_sub, neg_div, neg_neg]
      exact div_pos hw (Complex.normSq_pos.2 w0)
    have w2 : 1 - w⁻¹ ≠ 0 := fun e => by simp [e] at i2
    have hp : w * (1 - w)⁻¹ * (1 - w⁻¹) = -1 := by field_simp; ring
    have he : Complex.exp (Complex.log w + Complex.log (1 - w)⁻¹ + Complex.log (1 - w⁻¹)) =
        Complex.exp (Real.pi * Complex.I) := by
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_log w0, Complex.exp_log (inv_ne_zero w1),
        Complex.exp_log w2, hp, Complex.exp_pi_mul_I]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have him := congrArg Complex.im hn
    simp [Complex.log_im] at him
    have bd : ∀ u : ℂ, 0 < u.im → 0 < u.arg ∧ u.arg < Real.pi := fun u hu =>
      ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hu.le) fun e => by
          have := (Complex.arg_eq_zero_iff.1 e.symm).2
          exact hu.ne' this,
        lt_of_le_of_ne (Complex.arg_le_pi u) fun e => hu.ne' (Complex.arg_eq_pi_iff.1 e).2⟩
    obtain ⟨a0, a1⟩ := bd w hw
    obtain ⟨b0, b1⟩ := bd _ i1
    obtain ⟨c0, c1⟩ := bd _ i2
    have hn0 : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := by
      constructor <;> nlinarith [Real.pi_pos]
    have : n = 0 := by
      have l : (-1 : ℤ) < n := by exact_mod_cast hn0.1
      have r : n < 1 := by exact_mod_cast hn0.2
      omega
    simpa [this] using hn
  refine ⟨pos z, fun hz => ?_⟩
  have hc := congrArg (starRingEnd ℂ) (pos (starRingEnd ℂ z) (by simpa using hz))
  have ne : ∀ w : ℂ, w.im ≠ 0 → w.arg ≠ Real.pi := fun w hw e => hw (Complex.arg_eq_pi_iff.1 e).2
  have i1 : ((1 - z)⁻¹).im ≠ 0 := by
    rw [Complex.inv_im]
    refine div_ne_zero (by simpa using hz.ne) (Complex.normSq_pos.2 fun e => ?_).ne'
    have := congrArg Complex.im e
    simp at this
    exact hz.ne this
  have i2 : (1 - z⁻¹).im ≠ 0 := by
    rw [Complex.sub_im, Complex.inv_im, Complex.one_im, zero_sub, neg_div, neg_neg]
    exact div_ne_zero hz.ne (Complex.normSq_pos.2 fun e => by simp [e] at hz).ne'
  rw [show (1 - starRingEnd ℂ z)⁻¹ = starRingEnd ℂ (1 - z)⁻¹ by simp,
    show 1 - (starRingEnd ℂ z)⁻¹ = starRingEnd ℂ (1 - z⁻¹) by simp,
    Complex.log_conj _ (ne z hz.ne), Complex.log_conj _ (ne _ i1), Complex.log_conj _ (ne _ i2),
    ← map_add, ← map_add, Complex.conj_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg] at hc
  exact hc

/-- The three principal logarithms at the edges out of the first vertex of a shape in the upper
half plane sum to `π i`, of one in the lower half plane to `-π i`. -/
theorem shape_log_sum (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v) :
    (0 < (shape v hv).1.im → Complex.log (shape v hv).1 +
        Complex.log (crossRatio (v 0) (v 3) (v 1) (v 2)) +
        Complex.log (crossRatio (v 0) (v 2) (v 3) (v 1)) = Real.pi * Complex.I) ∧
      ((shape v hv).1.im < 0 → Complex.log (shape v hv).1 +
        Complex.log (crossRatio (v 0) (v 3) (v 1) (v 2)) +
        Complex.log (crossRatio (v 0) (v 2) (v 3) (v 1)) = -(Real.pi * Complex.I)) := by
  obtain ⟨e₁, e₂, -⟩ := shape_three_edges v hv
  rw [e₁, e₂]
  exact log_add_log_add_log _

/-- The rules for interchanging neighbours, for the cross-ratio. -/
theorem crossRatio_swap (a b c d : OnePoint ℂ) (h : Function.Injective ![a, b, c, d]) :
    crossRatio b a c d = (crossRatio a b c d)⁻¹ ∧
      crossRatio a c b d = crossRatio a b c d / (crossRatio a b c d - 1) ∧
      crossRatio a b d c = (crossRatio a b c d)⁻¹ := by
  obtain ⟨h₀, h₁, h₂⟩ := shape_comp_swap ![a, b, c, d] h
  exact ⟨h₀, h₁, h₂⟩

open Classical in
/-- The symbol, extended by `0` to the arguments `0` and `1`. -/
noncomputable def symbolExt (z : ℂ) : Group :=
  if h : z ≠ 0 ∧ z ≠ 1 then Group.symbol ⟨z, h⟩ else 0

/-- The extension is the symbol on shapes. -/
theorem symbolExt_coe (z : Shape) : symbolExt z.1 = Group.symbol z := dif_pos z.2

/-- The five-term relation in two parameters, for symbols. -/
theorem symbolExt_relation {x y : ℂ} (hx : x ≠ 0 ∧ x ≠ 1) (hy : y ≠ 0 ∧ y ≠ 1) (hxy : x ≠ y) :
    symbolExt x - symbolExt y + symbolExt (y / x) - symbolExt ((1 - x⁻¹) / (1 - y⁻¹)) +
      symbolExt ((1 - x) / (1 - y)) = 0 := by
  obtain ⟨p, hp, e₀, e₁⟩ := exists_relation ⟨x, hx⟩ ⟨y, hy⟩ hxy
  obtain ⟨-, h₂, h₃, h₄⟩ := relation_values p hp
  have h := sum_symbol_eq_zero p hp
  simp only [Fin.sum_univ_five, ← symbolExt_coe, h₂, h₃, h₄] at h
  rw [e₀, e₁] at h
  norm_num [pow_succ] at h
  rw [← h]
  abel

/-- Over `ℂ` the five-term relations alone give `[z] + [1/z] = 0`. -/
theorem symbolExt_add_inv (z : ℂ) : symbolExt z + symbolExt z⁻¹ = 0 := by
  set q : ℂ → Group := fun z => symbolExt z + symbolExt z⁻¹ with hq
  have pair : ∀ a b : ℂ, (a ≠ 0 ∧ a ≠ 1) → (b ≠ 0 ∧ b ≠ 1) → a * b ≠ 1 →
      q (a * b) = q a + q b := by
    intro a b ha hb hab
    have d : a * b - 1 ≠ 0 := sub_ne_zero.2 hab
    have b1 : b - 1 ≠ 0 := sub_ne_zero.2 hb.2
    have a1 : a - 1 ≠ 0 := sub_ne_zero.2 ha.2
    have a0 := ha.1
    have b0 := hb.1
    set x := (b - 1) / (a * b - 1) with hxdef
    have x0 : x ≠ 0 := div_ne_zero b1 d
    have ex : 1 - x = b * (a - 1) / (a * b - 1) := by
      rw [hxdef, one_sub_div d]
      congr 1
      ring
    have ey : 1 - a * x = (a - 1) / (a * b - 1) := by
      rw [hxdef, ← mul_div_assoc, one_sub_div d]
      congr 1
      ring
    have x1 : x ≠ 1 := fun e => (div_ne_zero (mul_ne_zero b0 a1) d) (by rw [← ex, e, sub_self])
    have y1 : a * x ≠ 1 := fun e => (div_ne_zero a1 d) (by rw [← ey, e, sub_self])
    have y0 : a * x ≠ 0 := mul_ne_zero a0 x0
    have hne : x ≠ a * x := fun e => a1 (by
      rcases mul_eq_zero.1 (show (a - 1) * x = 0 by linear_combination -e) with h | h
      exacts [h, absurd h x0])
    have h := symbolExt_relation ⟨x0, x1⟩ ⟨y0, y1⟩ hne
    have h' := symbolExt_relation ⟨y0, y1⟩ ⟨x0, x1⟩ hne.symm
    have v₂ : a * x / x = a := mul_div_cancel_right₀ a x0
    have v₄ : (1 - x) / (1 - a * x) = b := by
      rw [ex, ey, div_div_div_cancel_right₀ d, mul_div_cancel_right₀ b a1]
    have v₃ : (1 - x⁻¹) / (1 - (a * x)⁻¹) = a * b := by
      have : (1 : ℂ) - a * x ≠ 0 := sub_ne_zero.2 y1.symm
      have hx : (1 : ℂ) - x = b * (1 - a * x) := by rw [ex, ey]; ring
      have hax : a * x - 1 ≠ 0 := sub_ne_zero.2 y1
      rw [inv_eq_one_div, inv_eq_one_div, one_sub_div x0, one_sub_div y0, div_div_div_eq,
        div_eq_iff (mul_ne_zero x0 hax)]
      linear_combination (-(a * x)) * hx
    rw [v₂, v₃, v₄] at h
    rw [← inv_div (a * x) x, v₂, ← inv_div (1 - x⁻¹) (1 - (a * x)⁻¹), v₃,
      ← inv_div (1 - x) (1 - a * x), v₄] at h'
    simp only [hq]
    rw [← sub_eq_zero, ← neg_eq_zero, ← add_zero (0 : Group)]
    refine Eq.trans ?_ (congrArg₂ (· + ·) h h')
    abel
  have inv : ∀ a, q a⁻¹ = q a := fun a => by simp only [hq, inv_inv, add_comm]
  by_cases hz : z ≠ 0 ∧ z ≠ 1
  · set s := Complex.exp (Complex.log z / 2) with hsdef
    have ss : s * s = z := by
      rw [hsdef, ← Complex.exp_add, add_halves, Complex.exp_log hz.1]
    have s0 : s ≠ 0 := Complex.exp_ne_zero _
    have s1 : s ≠ 1 := fun e => hz.2 (by rw [← ss, e, one_mul])
    obtain ⟨a, a0, a1, as⟩ : ∃ a : ℂ, a ≠ 0 ∧ a ≠ 1 ∧ a * s ≠ 1 := by
      by_cases h : (2 : ℂ) * s = 1
      · refine ⟨3, by norm_num, by norm_num, fun e => ?_⟩
        exact s0 (by linear_combination e - h)
      · exact ⟨2, by norm_num, by norm_num, h⟩
    have p₁ := pair a s ⟨a0, a1⟩ ⟨s0, s1⟩ as
    have p₂ := pair (a * s) s⁻¹ ⟨mul_ne_zero a0 s0, as⟩ ⟨inv_ne_zero s0, inv_ne_one.2 s1⟩
      (by rwa [mul_inv_cancel_right₀ s0])
    rw [mul_inv_cancel_right₀ s0, inv, p₁] at p₂
    have two : q s + q s = 0 := by
      rw [← add_right_inj (q a), add_zero, ← add_assoc]
      exact p₂.symm
    show q z = 0
    rw [← ss, pair s s ⟨s0, s1⟩ ⟨s0, s1⟩ (by rw [ss]; exact hz.2), two]
  · rw [not_and_or, not_not, not_not] at hz
    rcases hz with rfl | rfl <;> simp [symbolExt]

/-- Over `ℂ` the five-term relations alone give `[z] + [1 - z] = 0`. -/
theorem symbolExt_add_one_sub (z : ℂ) : symbolExt z + symbolExt (1 - z) = 0 := by
  by_cases hz : z ≠ 0 ∧ z ≠ 1
  · have const : ∀ x y : ℂ, (x ≠ 0 ∧ x ≠ 1) → (y ≠ 0 ∧ y ≠ 1) →
        symbolExt x + symbolExt (1 - x) = symbolExt y + symbolExt (1 - y) := by
      intro x y hx hy
      by_cases hxy : x = y
      · rw [hxy]
      have x1 : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 hx.2.symm
      have y1 : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 hy.2.symm
      have x0 := hx.1
      have y0 := hy.1
      have h := symbolExt_relation hx hy hxy
      have h' := symbolExt_relation (x := 1 - y) (y := 1 - x) ⟨y1, by simpa using y0⟩
        ⟨x1, by simpa using x0⟩ fun e => hxy (by linear_combination e)
      have v : (1 - (1 - y)⁻¹) / (1 - (1 - x)⁻¹) = (1 - x⁻¹) / (1 - y⁻¹) := by
        have : x - 1 ≠ 0 := sub_ne_zero.2 hx.2
        have : y - 1 ≠ 0 := sub_ne_zero.2 hy.2
        rw [inv_eq_one_div (1 - y), inv_eq_one_div (1 - x), one_sub_div y1, one_sub_div x1,
          inv_eq_one_div x, inv_eq_one_div y, one_sub_div x0, one_sub_div y0, div_div_div_eq,
          div_div_div_eq]
        ring
      rw [v, sub_sub_cancel, sub_sub_cancel] at h'
      rw [← sub_eq_zero, ← sub_self (0 : Group)]
      refine Eq.trans ?_ (congrArg₂ (· - ·) h h')
      abel
    set ω : ℂ := (1 + (Real.sqrt 3 : ℝ) * Complex.I) / 2 with hω
    have hroot : ω * (1 - ω) = 1 := by
      have h3 : ((Real.sqrt 3 : ℝ) : ℂ) * (Real.sqrt 3 : ℝ) = 3 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      rw [hω]
      linear_combination (1 / 4 : ℂ) * h3 - (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_mul_I
    have ω0 : ω ≠ 0 := left_ne_zero_of_mul (hroot ▸ one_ne_zero)
    have ω1 : ω ≠ 1 := fun e => by rw [e] at hroot; simp at hroot
    rw [const z ω hz ⟨ω0, ω1⟩, show 1 - ω = ω⁻¹ from eq_inv_of_mul_eq_one_right hroot,
      symbolExt_add_inv]
  · rw [not_and_or, not_not, not_not] at hz
    rcases hz with rfl | rfl <;> simp [symbolExt]

/-- The inversion relations of Neumann and Yang hold in the pre-Bloch group. -/
theorem symbol_invsim (z : Shape) : symbolExt (1 - z.1⁻¹) = Group.symbol z ∧
    symbolExt (1 - z.1)⁻¹ = Group.symbol z ∧ symbolExt z.1⁻¹ = -Group.symbol z ∧
    symbolExt (z.1 / (z.1 - 1)) = -Group.symbol z ∧ symbolExt (1 - z.1) = -Group.symbol z := by
  have a : ∀ w, symbolExt w⁻¹ = -symbolExt w := fun w =>
    eq_neg_of_add_eq_zero_right (symbolExt_add_inv w)
  have b : ∀ w, symbolExt (1 - w) = -symbolExt w := fun w =>
    eq_neg_of_add_eq_zero_right (symbolExt_add_one_sub w)
  have h1 : z.1 - 1 ≠ 0 := sub_ne_zero.2 z.2.2
  have h0 : z.1 ≠ 0 := z.2.1
  have e : z.1 / (z.1 - 1) = (1 - z.1⁻¹)⁻¹ := by field_simp
  rw [← symbolExt_coe z]
  exact ⟨by rw [b, a, neg_neg], by rw [a, b, neg_neg], a _, by rw [e, a, b, a, neg_neg], b _⟩

/-- The relations `[z] + [1/z]` and `[z] + [1 - z]` lie in the subgroup of the five-term
relations: dividing them out as well changes nothing. -/
theorem inversionRelations_le : AddSubgroup.closure {r | ∃ z w : Shape,
    (w.1 = z.1⁻¹ ∨ w.1 = 1 - z.1) ∧ r = Finsupp.single z (1 : ℤ) + Finsupp.single w 1} ≤
    fiveTermRelations := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨z, w, hw, rfl⟩
  rw [SetLike.mem_coe, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_add]
  show Group.symbol z + Group.symbol w = 0
  rw [← symbolExt_coe, ← symbolExt_coe]
  rcases hw with e | e <;> rw [e]
  exacts [symbolExt_add_inv _, symbolExt_add_one_sub _]

/-- `ν` vanishes on the inversion relations. -/
theorem nu_inversion (z w : Shape) (h : w.1 = z.1⁻¹ ∨ w.1 = 1 - z.1) :
    nu (Group.symbol z) + nu (Group.symbol w) = 0 := by
  rw [← map_add, ← symbolExt_coe, ← symbolExt_coe]
  rcases h with e | e <;> rw [e]
  exacts [by rw [symbolExt_add_inv, map_zero], by rw [symbolExt_add_one_sub, map_zero]]

/-- The five-term relations identify symbols of different shapes: `[3] = [2/3]`. -/
theorem exists_ne_symbol_eq : ∃ z w : Shape, z ≠ w ∧ Group.symbol z = Group.symbol w := by
  refine ⟨⟨3, by norm_num, by norm_num⟩, ⟨2 / 3, by norm_num, by norm_num⟩,
    fun h => by norm_num [Subtype.ext_iff] at h, ?_⟩
  rw [← (symbol_invsim _).1, ← symbolExt_coe]
  norm_num

/-- The symbol of `2` is zero, by the relation of `i` and `-1`. -/
theorem symbolExt_two : symbolExt 2 = 0 := by
  have h := symbolExt_relation (x := Complex.I) (y := -1)
    ⟨Complex.I_ne_zero, by simp [Complex.ext_iff]⟩ ⟨by norm_num, by norm_num⟩
    (by simp [Complex.ext_iff])
  have e₁ : (-1 : ℂ) / Complex.I = Complex.I := by simp
  have e₂ : (1 - Complex.I⁻¹) / (1 - (-1 : ℂ)⁻¹) = 1 - (1 - Complex.I) / 2 := by
    rw [Complex.inv_I]
    ring
  have e₃ : (1 - Complex.I) / (1 - -1) = (1 - Complex.I) / 2 := by norm_num
  have e₄ : (1 - Complex.I) / 2 = (1 - Complex.I⁻¹)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [Complex.inv_I]
    linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
  have a : ∀ w, symbolExt w⁻¹ = -symbolExt w := fun w =>
    eq_neg_of_add_eq_zero_right (symbolExt_add_inv w)
  have b : ∀ w, symbolExt (1 - w) = -symbolExt w := fun w =>
    eq_neg_of_add_eq_zero_right (symbolExt_add_one_sub w)
  rw [e₁, e₂, e₃, b, e₄, a, b, a] at h
  rw [show (2 : ℂ) = 1 - -1 by norm_num, b, ← h]
  abel

/-- Tetrahedra that are not congruent can have the same symbol: the relation of `2` and the golden
ratio `φ` gives `[φ / 2] = [φ² / 2]`. -/
theorem symbol_half_eq {φ : ℂ} (h : φ ^ 2 = φ + 1) {z w : Shape} (hz : z.1 = φ / 2)
    (hw : w.1 = φ ^ 2 / 2) : Group.symbol z = Group.symbol w := by
  have h0 : φ ≠ 0 := fun e => by simp [e] at h
  have h1 : φ ≠ 1 := fun e => by norm_num [e] at h
  have h2 : (2 : ℂ) ≠ φ := fun e => by norm_num [← e] at h
  have d : φ - 1 ≠ 0 := sub_ne_zero.2 h1
  have r := symbolExt_relation (x := 2) ⟨by norm_num, by norm_num⟩ ⟨h0, h1⟩ h2
  have e₁ : (1 - (2 : ℂ)⁻¹) / (1 - φ⁻¹) = φ ^ 2 / 2 := by
    field_simp
    linear_combination -h
  have e₂ : (1 - (2 : ℂ)) / (1 - φ) = φ := by
    rw [div_eq_iff (sub_ne_zero.2 h1.symm)]
    linear_combination h
  rw [symbolExt_two, e₁, e₂, ← hz, ← hw, symbolExt_coe, symbolExt_coe] at r
  rw [← sub_eq_zero, ← r]
  abel

/-- Flat tetrahedra do not all have the same symbol. -/
theorem symbol_three_ne_symbol_two : Group.symbol ⟨3, by norm_num, by norm_num⟩ ≠
    Group.symbol ⟨2, by norm_num, by norm_num⟩ := fun h =>
  symbol_real_ne_zero (h.trans ((symbolExt_coe _).symm.trans symbolExt_two))

/-- With `[0] = [1] = [∞] = 0` the relation holds for all non-zero finite arguments, equal or not,
so these further relations of that presentation are consequences of the others.  A value `∞` of
a quotient reads as `0` here, which has the same symbol. -/
theorem symbolExt_fiveTerm (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    symbolExt x - symbolExt y + symbolExt (y / x) - symbolExt ((1 - x⁻¹) / (1 - y⁻¹)) +
      symbolExt ((1 - x) / (1 - y)) = 0 := by
  have e0 : symbolExt 0 = 0 := by simp [symbolExt]
  have e1 : symbolExt 1 = 0 := by simp [symbolExt]
  by_cases x1 : x = 1
  · subst x1
    simp [e0, e1]
  by_cases y1 : y = 1
  · subst y1
    simpa [e0, e1] using symbolExt_add_inv x
  by_cases hxy : x = y
  · subst hxy
    have u : (1 : ℂ) - x⁻¹ ≠ 0 := sub_ne_zero.2 (fun e => x1 (inv_eq_one.1 e.symm))
    have v : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm x1)
    simp [div_self hx, div_self u, div_self v, e1]
  exact symbolExt_relation ⟨hx, x1⟩ ⟨hy, y1⟩ hxy

/-- The inversion of shapes induces an isomorphism with the pre-Bloch group of the field `ℂ`
written with the inverse cross-ratio. -/
theorem toField_surjective_and_ker :
    Function.Surjective toField ∧ toField.ker = fiveTermRelations := by
  let back₀ : ({x : ℂˣ // x ≠ 1} →₀ ℤ) →+ Group :=
    Finsupp.liftAddHom fun x => zmultiplesHom _ (symbolExt ((x.1 : ℂ)⁻¹))
  have hfree : ∀ c : ℂ, back₀ (BlochGroup.freeSymbol c) = symbolExt c⁻¹ := by
    intro c
    unfold BlochGroup.freeSymbol
    split_ifs with h
    · simp [back₀]
    · rw [not_and_or, not_not, not_not] at h
      rcases h with rfl | rfl <;> simp [symbolExt]
  have hker : BlochGroup.fiveTermRelations ℂ ≤ back₀.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨p, hp, rfl⟩
    let x : Fin 5 → OnePoint ℂ := fun i => if p i 1 = 0 then ∞ else ((p i 0 / p i 1 : ℂ) : _)
    let l : Fin 5 → ℂ := fun i => if p i 1 = 0 then p i 0 else p i 1
    have hl : ∀ i, l i ≠ 0 ∧ l i * (coord (x i)).1 = p i 0 ∧ l i * (coord (x i)).2 = p i 1 := by
      intro i
      by_cases h : p i 1 = 0
      · refine ⟨?_, by simp [l, x, h, coord], by simp [l, x, h, coord]⟩
        obtain ⟨j, hj⟩ := exists_ne i
        simp only [l, if_pos h]
        exact fun h0 => hp hj.symm (by simp [BlochGroup.det2, h, h0])
      · exact ⟨by simp [l, h], by simp [l, x, h, coord, mul_div_cancel₀],
          by simp [l, x, h, coord]⟩
    have hd : ∀ i j, BlochGroup.det2 (p i) (p j) = l i * l j * det (x i) (x j) := fun i j => by
      simp only [BlochGroup.det2, det, ← (hl i).2.1, ← (hl i).2.2, ← (hl j).2.1, ← (hl j).2.2]
      ring
    have hx : Function.Injective x := fun i j h => by
      by_contra hij
      exact hp hij (by rw [hd, (det_eq_zero_iff _ _).2 h, mul_zero])
    have cr : ∀ a b c d, BlochGroup.crossRatio (p a) (p b) (p c) (p d) =
        (crossRatio (x a) (x b) (x c) (x d))⁻¹ := fun a b c d => by
      have := (hl a).1
      have := (hl b).1
      have := (hl c).1
      have := (hl d).1
      simp only [BlochGroup.crossRatio, hd, crossRatio, inv_div]
      field_simp
      simp only [det]
      ring
    have h := sum_symbol_eq_zero x hx
    simp only [Fin.sum_univ_five, ← symbolExt_coe, shape, Function.comp_apply] at h
    norm_num [Fin.succAbove, pow_succ] at h
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, map_sub, map_neg, hfree, cr, inv_inv]
    rw [← neg_eq_zero, ← h]
    abel
  let back : BlochGroup ℂ →+ Group := QuotientAddGroup.lift _ back₀ hker
  refine ⟨fun t => ?_, le_antisymm (fun r hr => ?_) fun r hr => toField_fiveTerm hr⟩
  · induction t using QuotientAddGroup.induction_on with
    | H c =>
      induction c using Finsupp.induction_linear with
      | zero => exact ⟨0, map_zero _⟩
      | add f g hf hg =>
        obtain ⟨a, ha⟩ := hf
        obtain ⟨b, hb⟩ := hg
        exact ⟨a + b, by rw [map_add, ha, hb, QuotientAddGroup.mk_add]⟩
      | single u n =>
        have u1 : (u.1 : ℂ) ≠ 1 := fun e => u.2 (Units.ext e)
        refine ⟨Finsupp.single ⟨(u.1 : ℂ)⁻¹, inv_ne_zero u.1.ne_zero, inv_ne_one.2 u1⟩ n, ?_⟩
        simp only [toField, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
          BlochGroup.symbol, inv_inv, ← QuotientAddGroup.mk_zsmul]
        congr 1
        rw [BlochGroup.freeSymbol, dif_pos ⟨u.1.ne_zero, u1⟩]
        simp
  · have e : back.comp toField = QuotientAddGroup.mk' fiveTermRelations := by
      ext z
      simp [back, toField, BlochGroup.symbol, hfree, symbolExt_coe, Group.symbol]
    rw [← QuotientAddGroup.eq_zero_iff]
    have h := DFunLike.congr_fun e r
    rw [AddMonoidHom.comp_apply, AddMonoidHom.mem_ker.1 hr, map_zero] at h
    exact h.symm

/-- The pre-Bloch group is isomorphic to that of the field `ℂ`, whose relations are written with the
inverse cross-ratio: `[z]` corresponds to `[z⁻¹]`. -/
theorem exists_addEquiv_blochGroup :
    ∃ e : Group ≃+ BlochGroup ℂ, ∀ z, e (Group.symbol z) = BlochGroup.symbol z.1⁻¹ := by
  obtain ⟨hs, hk⟩ := toField_surjective_and_ker
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective toField hs), fun z => ?_⟩
  change toField (Finsupp.single z 1) = _
  simp [toField]

/-- Twice `[ω]`, `ω = exp (π i / 3)`: the Bloch invariant of the figure-eight knot complement,
made of two regular ideal tetrahedra, lies in the Bloch group. -/
theorem figureEight_sum_mem (ω : Shape) (hω : ω.1 * (1 - ω.1) = 1) :
    Group.symbol ω + Group.symbol ω ∈ blochGroup := by
  suffices h : nu (Group.symbol ω) = 0 by
    show nu _ = 0
    rw [map_add, h, add_zero]
  have e : ofMul (Units.mk0 (1 - ω.1) (sub_ne_zero.2 ω.2.2.symm)) =
      (-1 : ℤ) • ofMul (Units.mk0 ω.1 ω.2.1) := by
    apply Additive.toMul.injective
    ext
    simpa using eq_inv_of_mul_eq_one_right hω
  have zero : exteriorPower.ιMulti ℤ 2 ![ofMul (Units.mk0 ω.1 ω.2.1),
      ofMul (Units.mk0 ω.1 ω.2.1)] = 0 :=
    (exteriorPower.ιMulti ℤ 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  rw [nu_symbol, e]
  have := (exteriorPower.ιMulti ℤ 2).map_update_smul
    ![ofMul (Units.mk0 ω.1 ω.2.1), ofMul (Units.mk0 ω.1 ω.2.1)] 1 (-1 : ℤ)
    (ofMul (Units.mk0 ω.1 ω.2.1))
  simp only [show ∀ (a b c : Additive ℂˣ), Function.update ![a, b] 1 c = ![a, c] from
    fun a b c => funext fun i => by fin_cases i <;> simp] at this
  rw [this, zero, smul_zero, smul_zero]

/-- The regular shape `(1 + √3 i) / 2` exists and lies in the upper half plane, and twice its
symbol lies in the Bloch group. -/
theorem exists_figureEight_sum_mem : ∃ ω : Shape, ω.1 * (1 - ω.1) = 1 ∧ 0 < ω.1.im ∧
    Group.symbol ω + Group.symbol ω ∈ blochGroup := by
  set w : ℂ := (1 + (Real.sqrt 3 : ℝ) * Complex.I) / 2 with hw
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) * (Real.sqrt 3 : ℝ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hroot : w * (1 - w) = 1 := by
    rw [hw]
    linear_combination (1 / 4 : ℂ) * h3 - (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_mul_I
  have w0 : w ≠ 0 := left_ne_zero_of_mul (hroot ▸ one_ne_zero)
  have w1 : w ≠ 1 := fun e => by rw [e] at hroot; simp at hroot
  refine ⟨⟨w, w0, w1⟩, hroot, ?_, figureEight_sum_mem ⟨w, w0, w1⟩ hroot⟩
  simp [hw, Complex.div_ofNat_im]

/-- The symbol of a root `θ` of `x³ - x + 1` lies in the Bloch group: there `1 - θ = -θ³`. For the
root in the upper half plane it is the generator that belongs to the Weeks manifold. -/
theorem symbol_weeks_mem (θ : Shape) (h : θ.1 ^ 3 - θ.1 + 1 = 0) : Group.symbol θ ∈ blochGroup := by
  show nu _ = 0
  rw [nu_symbol]
  set a := ofMul (Units.mk0 θ.1 θ.2.1)
  have e : ofMul (Units.mk0 (1 - θ.1) (sub_ne_zero.2 θ.2.2.symm)) = ofMul (-1) + (3 : ℤ) • a :=
    Additive.toMul.injective (Units.ext (by
      show 1 - θ.1 = -1 * θ.1 ^ 3
      linear_combination h))
  have two := congrArg (ExteriorAlgebra.ι ℤ)
    (Additive.toMul.injective (by simp) : ofMul (-1 : ℂˣ) + ofMul (-1 : ℂˣ) = 0)
  have self := ExteriorAlgebra.ι_sq_zero (R := ℤ) a
  rw [map_add, map_zero] at two
  refine Subtype.ext ?_
  simp [e, Matrix.vecTail]
  linear_combination (norm := noncomm_ring) (6 : ℤ) • self +
    congrArg (ExteriorAlgebra.ι ℤ a * ·) two

/-- `ℂˣ ∧ ℂˣ` has no element of order two, as every unit is a square. -/
theorem two_smul_injective :
    Function.Injective fun w : ⋀[ℤ]^2 (Additive ℂˣ) => (2 : ℤ) • w := by
  let h : Additive ℂˣ → Additive ℂˣ := fun a =>
    ofMul (Units.mk0 (Complex.exp (Complex.log ((toMul a : ℂˣ) : ℂ) / 2)) (Complex.exp_ne_zero _))
  have hh : ∀ a, h a + h a = a := fun a => by
    apply Additive.toMul.injective
    ext
    simp [h, ← Complex.exp_add, add_halves, Complex.exp_log]
  let W : Additive ℂˣ → Additive ℂˣ → ⋀[ℤ]^2 (Additive ℂˣ) := fun a b =>
    exteriorPower.ιMulti ℤ 2 ![a, b]
  have upd : ∀ a b c : Additive ℂˣ, Function.update ![a, b] 0 c = ![c, b] ∧
      Function.update ![a, b] 1 c = ![a, c] := fun a b c =>
    ⟨funext fun i => by fin_cases i <;> simp, funext fun i => by fin_cases i <;> simp⟩
  have addl : ∀ a a' b, W (a + a') b = W a b + W a' b := fun a a' b => by
    simpa [W, (upd _ _ _).1] using (exteriorPower.ιMulti ℤ 2).map_update_add ![a, b] 0 a a'
  have addr : ∀ a b b', W a (b + b') = W a b + W a b' := fun a b b' => by
    simpa [W, (upd _ _ _).2] using (exteriorPower.ιMulti ℤ 2).map_update_add ![a, b] 1 b b'
  have self : ∀ a, W a a = 0 := fun a =>
    (exteriorPower.ιMulti ℤ 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have ext2 : ∀ u u' b, u + u = u' + u' → W u b = W u' b := fun u u' b e => by
    rw [← hh b, addr, addr, ← addl, ← addl, e]
  let g : Additive ℂˣ →+ Additive ℂˣ →+ ⋀[ℤ]^2 (Additive ℂˣ) :=
    AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (W (h a)) (addr _)) fun a a' => by
      refine AddMonoidHom.ext fun b => ?_
      show W (h (a + a')) b = W (h a) b + W (h a') b
      rw [← addl]
      refine ext2 _ _ _ ?_
      rw [hh, add_add_add_comm, hh, hh]
  let A : Additive ℂˣ [⋀^Fin 2]→ₗ[ℤ] ⋀[ℤ]^2 (Additive ℂˣ) :=
    { MultilinearMap.mk' (fun v : Fin 2 → Additive ℂˣ => g (v 0) (v 1))
        (fun v i x y => by fin_cases i <;> simp)
        (fun v i c x => by fin_cases i <;> simp [map_zsmul]) with
      map_eq_zero_of_eq' := fun v i j e hij => by
        have e01 : v 0 = v 1 := by fin_cases i <;> fin_cases j <;> simp_all
        show W (h (v 0)) (v 1) = 0
        rw [← e01]
        nth_rw 2 [← hh (v 0)]
        rw [addr, self, add_zero] }
  have half : (exteriorPower.alternatingMapLinearEquiv A) ∘ₗ
      ((2 : ℤ) • LinearMap.id) = LinearMap.id := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    show exteriorPower.alternatingMapLinearEquiv A ((2 : ℤ) • exteriorPower.ιMulti ℤ 2 v) =
      exteriorPower.ιMulti ℤ 2 v
    rw [map_zsmul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, two_zsmul]
    show W (h (v 0)) (v 1) + W (h (v 0)) (v 1) = _
    rw [← addl, hh]
    exact congrArg (exteriorPower.ιMulti ℤ 2)
      (funext fun i : Fin 2 => by fin_cases i <;> rfl)
  intro a b e
  calc a = exteriorPower.alternatingMapLinearEquiv A ((2 : ℤ) • a) :=
        (LinearMap.congr_fun half a).symm
    _ = exteriorPower.alternatingMapLinearEquiv A ((2 : ℤ) • b) := by
        rw [show (2 : ℤ) • a = (2 : ℤ) • b from e]
    _ = b := LinearMap.congr_fun half b

/-- Over `ℂ` the factor two does not change the kernel: membership in the Bloch group is read off
from `∑ nᵢ (zᵢ ∧ (1 - zᵢ))`. -/
theorem mem_blochGroup_iff (c : Shape →₀ ℤ) :
    QuotientAddGroup.mk' fiveTermRelations c ∈ blochGroup ↔
      c.sum (fun z n => n • exteriorPower.ιMulti ℤ 2
        ![ofMul (Units.mk0 z.1 z.2.1),
          ofMul (Units.mk0 (1 - z.1) (sub_ne_zero.2 z.2.2.symm))]) = 0 := by
  have e : nu (QuotientAddGroup.mk' fiveTermRelations c) = (2 : ℤ) •
      c.sum (fun z n => n • exteriorPower.ιMulti ℤ 2
        ![ofMul (Units.mk0 z.1 z.2.1),
          ofMul (Units.mk0 (1 - z.1) (sub_ne_zero.2 z.2.2.symm))]) := by
    rw [nu, QuotientAddGroup.mk'_apply]
    erw [QuotientAddGroup.lift_mk]
    rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun z _ => smul_comm _ _ _
  show nu _ = 0 ↔ _
  rw [e]
  exact ⟨fun he => two_smul_injective (he.trans (smul_zero (2 : ℤ)).symm),
    fun he => (congrArg ((2 : ℤ) • ·) he).trans (smul_zero (2 : ℤ))⟩

/-- The symbol of `-1` lies in the Bloch group. -/
theorem symbol_neg_one_mem :
    Group.symbol ⟨-1, by norm_num, by norm_num⟩ ∈ blochGroup := by
  show nu _ = 0
  rw [nu_symbol]
  set a := ofMul (Units.mk0 (-1 : ℂ) (by norm_num)) with ha
  set b := ofMul (Units.mk0 (1 - (-1 : ℂ)) (by norm_num)) with hb
  have a2 : a + a = 0 := by
    apply Additive.toMul.injective
    ext
    simp [ha]
  have := (exteriorPower.ιMulti ℤ 2).map_update_add ![a, b] 0 a a
  rw [a2, ← two_zsmul] at this
  simp only [show ∀ c : Additive ℂˣ, Function.update ![a, b] 0 c = ![c, b] from
    fun c => funext fun i => by fin_cases i <;> simp] at this
  rw [← this]
  exact (exteriorPower.ιMulti ℤ 2).map_coord_zero 0 rfl

end PreBlochSanity
