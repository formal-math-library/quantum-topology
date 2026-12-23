import Canon.Topology.ThreeManifold.SeifertFibered.Invariants
import Canon.Geometry.Orbifold.Topological.Sanity
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for the Seifert invariants of fibred orbifolds

* The rotation and the reflections of the local models: the product of the rotation and the
  reflection fixes the line at angle `π/n` of the plane and the line at angle `kπ/n` of the
  circle; the groups are finite and act compatibly with the projection to the plane.
* The turning number is unique.
* The quotient of `ℂ × S¹` by the group of a local model is a Seifert-fibred orbifold over the
  quotient of the plane: the trivial fibration of the plane, the cones and the corners.
-/

namespace SeifertInvariantsSanity

open scoped ComplexConjugate Classical
open Set Filter Topology TopologicalSpace TopologicalOrbifold TopologicalOrbifoldSanity
open SeifertFiberedOrbifold

noncomputable section

/-! ### The groups of the local models -/

/-- The root of unity `exp (2π i / n)`. -/
def root (n : ℕ) : Circle :=
  Circle.exp (2 * Real.pi / n)

theorem root_pow (n : ℕ) (hn : 0 < n) : root n ^ n = 1 := by
  rw [root, ← Circle.exp_nsmul, nsmul_eq_mul]
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [show (n : ℝ) * (2 * Real.pi / n) = 2 * Real.pi by field_simp, Circle.exp_two_pi]

theorem totalRotation_apply (n k : ℕ) (v : ℂ × Circle) :
    totalRotation n k v = ((root n : ℂ) * v.1, root n ^ k * v.2) :=
  rfl

theorem totalReflection_apply (v : ℂ × Circle) : totalReflection v = (conj v.1, v.2⁻¹) :=
  rfl

/-- The reflection `rotation ∘ reflection` fixes the line of the plane at angle `π/n` and, on
the circle, the point at angle `kπ/n`. -/
theorem reflection_line (n k : ℕ) (r : ℝ) :
    totalRotation n k (totalReflection
        ((r : ℂ) * (Circle.exp (Real.pi / n) : ℂ), Circle.exp (k * (Real.pi / n)))) =
      ((r : ℂ) * (Circle.exp (Real.pi / n) : ℂ), Circle.exp (k * (Real.pi / n))) := by
  rw [totalReflection_apply, totalRotation_apply, root, Prod.mk.injEq]
  constructor
  · rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, mul_left_comm,
      ← Circle.coe_mul, ← Circle.exp_add]
    ring_nf
  · rw [← Circle.exp_neg, ← Circle.exp_nsmul, ← Circle.exp_add, nsmul_eq_mul]
    ring_nf

/-- A map of a local model: a rotation of the two factors by `n`-th roots of unity, composed or
not with the reflection. -/
def IsStandard (n : ℕ) (g : ℂ × Circle ≃ₜ ℂ × Circle) : Prop :=
  ∃ a b : Circle, a ^ n = 1 ∧ b ^ n = 1 ∧
    ((∀ v : ℂ × Circle, g v = ((a : ℂ) * v.1, b * v.2)) ∨
      ∀ v : ℂ × Circle, g v = ((a : ℂ) * conj v.1, b * v.2⁻¹))

theorem isStandard_of_mem {n k : ℕ} {m : Bool} (hn : 0 < n) {g : ℂ × Circle ≃ₜ ℂ × Circle}
    (hg : g ∈ totalGroup n k m) : IsStandard n g := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    have h1 : IsStandard n (totalRotation n k) :=
      ⟨root n, root n ^ k, root_pow n hn, by rw [← pow_mul, mul_comm, pow_mul, root_pow n hn,
        one_pow], .inl (totalRotation_apply n k)⟩
    have h2 : IsStandard n totalReflection :=
      ⟨1, 1, one_pow n, one_pow n, .inr fun v => by simp [totalReflection_apply]⟩
    cases m <;> simp at hg
    · exact hg ▸ h1
    · rcases hg with rfl | rfl
      exacts [h1, h2]
  | one => exact ⟨1, 1, one_pow n, one_pow n, .inl fun v => by simp⟩
  | mul g h _ _ hg hh =>
    obtain ⟨a, b, ha, hb, hg⟩ := hg
    obtain ⟨c, d, hc, hd, hh⟩ := hh
    rcases hg with hg | hg <;> rcases hh with hh | hh
    · exact ⟨a * c, b * d, by rw [mul_pow, ha, hc, one_mul], by rw [mul_pow, hb, hd, one_mul],
        .inl fun v => by simp [Homeomorph.mul_apply, hg, hh, mul_assoc]⟩
    · exact ⟨a * c, b * d, by rw [mul_pow, ha, hc, one_mul], by rw [mul_pow, hb, hd, one_mul],
        .inr fun v => by simp [Homeomorph.mul_apply, hg, hh, mul_assoc]⟩
    · refine ⟨a * c⁻¹, b * d⁻¹, by rw [mul_pow, ha, inv_pow, hc, inv_one, one_mul],
        by rw [mul_pow, hb, inv_pow, hd, inv_one, one_mul], .inr fun v => ?_⟩
      rw [Homeomorph.mul_apply, hg, hh]
      rw [Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · simp only [map_mul, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.conj_conj]
        ring
      · simp [mul_assoc, mul_comm, mul_left_comm]
    · refine ⟨a * c⁻¹, b * d⁻¹, by rw [mul_pow, ha, inv_pow, hc, inv_one, one_mul],
        by rw [mul_pow, hb, inv_pow, hd, inv_one, one_mul], .inl fun v => ?_⟩
      rw [Homeomorph.mul_apply, hg, hh]
      rw [Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · simp only [map_mul, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.conj_conj]
        ring
      · simp [mul_assoc, mul_comm, mul_left_comm]
  | inv g _ hg =>
    obtain ⟨a, b, ha, hb, hg⟩ := hg
    rcases hg with hg | hg
    · refine ⟨a⁻¹, b⁻¹, by rw [inv_pow, ha, inv_one], by rw [inv_pow, hb, inv_one],
        .inl fun v => g.injective ?_⟩
      rw [Homeomorph.inv_apply, Homeomorph.apply_symm_apply, hg]
      simp
    · refine ⟨a, b, ha, hb, .inr fun v => g.injective ?_⟩
      rw [Homeomorph.inv_apply, Homeomorph.apply_symm_apply, hg]
      simp [← Circle.coe_inv_eq_conj, ← mul_assoc]

theorem finite_rootsOfOne (n : ℕ) (hn : 0 < n) : {a : Circle | a ^ n = 1}.Finite := by
  refine Set.Finite.of_finite_image (f := fun a : Circle => (a : ℂ)) ?_ Subtype.val_injective.injOn
  refine Set.Finite.subset (Polynomial.finite_setOf_isRoot (p := Polynomial.X ^ n - 1) ?_) ?_
  · exact (Polynomial.monic_X_pow_sub_C (1 : ℂ) hn.ne').ne_zero
  · rintro _ ⟨a, ha, rfl⟩
    simp [← Circle.coe_pow, show a ^ n = 1 from ha]

/-- The group of a local model is finite. -/
theorem finite_totalGroup {n k : ℕ} (m : Bool) (hn : 0 < n) : Finite (totalGroup n k m) := by
  suffices h : {g : ℂ × Circle ≃ₜ ℂ × Circle | IsStandard n g}.Finite from
    (h.subset fun g hg => isStandard_of_mem hn hg).to_subtype
  have hR := finite_rootsOfOne n hn
  refine Set.Finite.of_finite_image (f := fun g : ℂ × Circle ≃ₜ ℂ × Circle =>
    (g (1, 1), g (Complex.I, 1))) ?_ ?_
  · refine Set.Finite.subset ((((hR.prod hR).image fun p : Circle × Circle =>
        (((p.1 : ℂ), p.2), ((p.1 : ℂ) * Complex.I, p.2)))).union
      ((hR.prod hR).image fun p : Circle × Circle =>
        (((p.1 : ℂ), p.2), (-((p.1 : ℂ) * Complex.I), p.2)))) ?_
    rintro _ ⟨g, ⟨a, b, ha, hb, hg | hg⟩, rfl⟩
    · exact .inl ⟨(a, b), ⟨ha, hb⟩, by simp [hg]⟩
    · exact .inr ⟨(a, b), ⟨ha, hb⟩, by simp [hg]⟩
  · rintro g ⟨a, b, -, -, hg⟩ g' ⟨a', b', -, -, hg'⟩ h
    simp only [Prod.mk.injEq] at h
    rcases hg with hg | hg <;> rcases hg' with hg' | hg' <;>
      simp [hg, hg'] at h
    · exact Homeomorph.ext fun v => by rw [hg, hg', h.1, h.2]
    · have h4 := h.2.1
      rw [h.1.1] at h4
      simp [eq_neg_iff_add_eq_zero, Complex.I_ne_zero] at h4
    · have h4 := h.2.1
      rw [h.1.1] at h4
      simp [neg_eq_iff_add_eq_zero, Complex.I_ne_zero] at h4
    · exact Homeomorph.ext fun v => by rw [hg, hg', h.1, h.2]

/-- An element of the group of a local model moves the plane as an element of the group of the
base does. -/
theorem exists_baseGroup_of_mem {n k : ℕ} {m : Bool} {g : ℂ × Circle ≃ₜ ℂ × Circle}
    (hg : g ∈ totalGroup n k m) : ∃ γ ∈ baseGroup n m, ∀ v, (g v).1 = γ v.1 := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    cases m <;> simp at hg
    · exact ⟨baseRotation n, Subgroup.subset_closure (by simp), fun v => hg ▸ rfl⟩
    · rcases hg with rfl | rfl
      · exact ⟨baseRotation n, Subgroup.subset_closure (by simp), fun v => rfl⟩
      · exact ⟨baseReflection, Subgroup.subset_closure (by simp), fun v => rfl⟩
  | one => exact ⟨1, one_mem _, fun v => rfl⟩
  | mul g h _ _ hg hh =>
    obtain ⟨γ, hγ, hg⟩ := hg
    obtain ⟨δ, hδ, hh⟩ := hh
    exact ⟨γ * δ, mul_mem hγ hδ, fun v => by simp [Homeomorph.mul_apply, hg, hh]⟩
  | inv g _ hg =>
    obtain ⟨γ, hγ, hg⟩ := hg
    refine ⟨γ⁻¹, inv_mem hγ, fun v => γ.injective ?_⟩
    rw [Homeomorph.inv_apply, Homeomorph.inv_apply, ← hg, Homeomorph.apply_symm_apply,
      Homeomorph.apply_symm_apply]

/-- Conversely every element of the group of the base comes from the group of the local model. -/
theorem exists_totalGroup_of_mem {n k : ℕ} {m : Bool} {γ : ℂ ≃ₜ ℂ} (hγ : γ ∈ baseGroup n m) :
    ∃ g ∈ totalGroup n k m, ∀ v, (g v).1 = γ v.1 := by
  induction hγ using Subgroup.closure_induction with
  | mem g hg =>
    cases m <;> simp at hg
    · exact ⟨totalRotation n k, Subgroup.subset_closure (by simp), fun v => hg ▸ rfl⟩
    · rcases hg with rfl | rfl
      · exact ⟨totalRotation n k, Subgroup.subset_closure (by simp), fun v => rfl⟩
      · exact ⟨totalReflection, Subgroup.subset_closure (by simp), fun v => rfl⟩
  | one => exact ⟨1, one_mem _, fun v => rfl⟩
  | mul g h _ _ hg hh =>
    obtain ⟨γ, hγ, hg⟩ := hg
    obtain ⟨δ, hδ, hh⟩ := hh
    exact ⟨γ * δ, mul_mem hγ hδ, fun v => by simp [Homeomorph.mul_apply, hg, hh]⟩
  | inv g _ hg =>
    obtain ⟨G, hG, hg⟩ := hg
    refine ⟨G⁻¹, inv_mem hG, fun v => g.injective ?_⟩
    rw [Homeomorph.inv_apply, Homeomorph.inv_apply, ← hg, Homeomorph.apply_symm_apply,
      Homeomorph.apply_symm_apply]

theorem finite_baseGroup {n : ℕ} (m : Bool) (hn : 0 < n) : Finite (baseGroup n m) := by
  have := finite_totalGroup (k := 0) m hn
  choose f hf hfv using fun γ : baseGroup n m => exists_totalGroup_of_mem (k := 0) γ.2
  refine Finite.of_injective (fun γ => (⟨f γ, hf γ⟩ : totalGroup n 0 m)) fun γ δ h => ?_
  have h' : f γ = f δ := congrArg Subtype.val h
  refine Subtype.ext (Homeomorph.ext fun z => ?_)
  rw [← hfv γ (z, 1), ← hfv δ (z, 1), h']

/-! ### Turning numbers -/

/-- A path turns a unique number of times. -/
theorem turns_unique {γ : ℝ → ℂ} {d e : ℤ} (hd : Turns γ d) (he : Turns γ e) : d = e := by
  obtain ⟨θ, ρ, hθ, hρ, h1, h2⟩ := hd
  obtain ⟨φ, σ, hφ, hσ, h3, h4⟩ := he
  have hexp : ∀ t, Circle.exp (θ t) = Circle.exp (φ t) := fun t => by
    have h := (h1 t).symm.trans (h3 t)
    have hn := congrArg (fun z : ℂ => ‖z‖) h
    simp [abs_of_pos (hρ t), abs_of_pos (hσ t)] at hn
    rw [hn] at h
    exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hσ t).ne') h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hexp 0)
  have heq : θ = fun t => φ t + m * (2 * Real.pi) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq hθ (hφ.add continuous_const) (funext fun t => ?_)
      0 hm
    simp only [Function.comp_apply, hexp t, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have h5 := h2 0
  have h6 := h4 0
  rw [heq] at h5
  simp only [h6] at h5
  have h7 : (2 * Real.pi) * (e : ℝ) = (2 * Real.pi) * d := by linarith
  exact_mod_cast (mul_left_cancel₀ Real.two_pi_pos.ne' h7).symm

/-- The loop `t ↦ exp (i d t)`, times a positive number, turns `d` times. -/
theorem turns_exp {s : ℝ} (hs : 0 < s) (c : ℝ) (d : ℤ) :
    Turns (fun t => (s : ℂ) * (Circle.exp (d * t + c) : ℂ)) d :=
  ⟨fun t => d * t + c, fun _ => s, by fun_prop, fun _ => hs, fun _ => rfl, fun t => by ring⟩

/-! ### Orientation -/

/-- The maps of the local models preserve the orientation of `ℂ × S¹`: the rotations both
factors, the reflections neither. -/
theorem preservesOrientationAt_standard {n : ℕ} {g : ℂ × Circle ≃ₜ ℂ × Circle}
    (hg : IsStandard n g) (v : ℂ × Circle) :
    PreservesOrientationAt g.toOpenPartialHomeomorph v := by
  obtain ⟨a, b, -, -, hg⟩ := hg
  obtain ⟨c, rfl⟩ : ∃ c, Circle.exp c = a := ⟨_, Circle.exp_arg a⟩
  rcases hg with hg | hg
  · refine ⟨1, .inl rfl, 1, one_pos, fun s hs => ⟨fun _ => trivial, ?_⟩, fun t => t, rfl,
      continuousOn_id, fun x _ y _ h => by simpa using h, fun t _ => ⟨trivial, ?_⟩⟩
    · have := turns_exp hs.1 c 1
      simp only [Int.cast_one, one_mul, Circle.exp_add, Circle.coe_mul] at this
      simp only [Homeomorph.toOpenPartialHomeomorph_apply, hg, mul_add, add_sub_cancel_left]
      convert this using 2 with t
      ring
    · simp [hg, mul_assoc]
  · refine ⟨-1, .inr rfl, 1, one_pos, fun s hs => ⟨fun _ => trivial, ?_⟩, fun t => -t, neg_zero,
      continuousOn_neg, fun x _ y _ h => by simpa using h, fun t _ => ⟨trivial, ?_⟩⟩
    · have := turns_exp hs.1 c (-1)
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Circle.exp_add, Circle.exp_neg,
        Circle.coe_mul, Circle.coe_inv_eq_conj] at this
      simp only [Homeomorph.toOpenPartialHomeomorph_apply, hg, map_add, map_mul,
        Complex.conj_ofReal, mul_add, add_sub_cancel_left]
      convert this using 2 with t
      ring
    · simp [hg, Circle.exp_neg, mul_assoc, mul_comm]

/-- Reflecting the plane alone reverses the orientation of `ℂ × S¹`. -/
theorem not_preservesOrientationAt_conj :
    ¬ PreservesOrientationAt
      (baseReflection.prodCongr (Homeomorph.refl Circle)).toOpenPartialHomeomorph (0, 1) := by
  rintro ⟨d, -, r, hr, hbase, θ, hθ0, hθc, hθm, hθ⟩
  have hd : d = -1 := by
    refine turns_unique ((hbase (r / 2) ⟨by linarith, by linarith⟩).2) ?_
    have := turns_exp (half_pos hr) 0 (-1)
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, add_zero, Circle.exp_neg,
      Circle.coe_inv_eq_conj] at this
    simpa [baseReflection, map_div₀, map_ofNat] using this
  subst hd
  have ht : r / 2 ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hexp : ∀ t : Ioo (-r) r, Circle.exp (θ t) = Circle.exp t := fun t => by
    simpa using (hθ t t.2).2.symm
  have : PreconnectedSpace (Ioo (-r) r : Set ℝ) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hlift : (fun t : ↥(Ioo (-r) r) => θ (t : ℝ)) = fun t : ↥(Ioo (-r) r) => (t : ℝ) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq hθc.domRestrict continuous_subtype_val
      (funext fun t => hexp t) ⟨0, h0⟩ hθ0
  have h1 := hθm h0 ht (half_pos hr)
  have h2 : θ (r / 2) = r / 2 := congrFun hlift ⟨r / 2, ht⟩
  simp only [h2] at h1
  simp [hθ0] at h1
  linarith

/-! ### The quotient of `ℂ × S¹` by the group of a local model -/

/-- The plane as the open set of a chart. -/
def planeTop : ℂ ≃ₜ (⊤ : Opens Plane) where
  toFun z := ⟨planeEquiv z, trivial⟩
  invFun y := planeEquiv.symm y.1
  left_inv z := planeEquiv.symm_apply_apply z
  right_inv y := Subtype.ext (planeEquiv.apply_symm_apply y.1)
  continuous_toFun := planeEquiv.continuous.subtype_mk _
  continuous_invFun := planeEquiv.symm.continuous.comp continuous_subtype_val

section Model

variable (n k : ℕ) (m : Bool)

instance baseAction : MulAction (baseGroup n m) (⊤ : Opens Plane) where
  smul γ y := planeTop ((γ : ℂ ≃ₜ ℂ) (planeTop.symm y))
  one_smul y := planeTop.apply_symm_apply y
  mul_smul γ δ y := by
    change planeTop ((γ : ℂ ≃ₜ ℂ) ((δ : ℂ ≃ₜ ℂ) (planeTop.symm y))) =
      planeTop ((γ : ℂ ≃ₜ ℂ) (planeTop.symm (planeTop ((δ : ℂ ≃ₜ ℂ) (planeTop.symm y)))))
    rw [Homeomorph.symm_apply_apply]

instance : ContinuousConstSMul (baseGroup n m) (⊤ : Opens Plane) :=
  ⟨fun γ => planeTop.continuous.comp ((γ : ℂ ≃ₜ ℂ).continuous.comp planeTop.symm.continuous)⟩

instance totalAction : MulAction (totalGroup n k m) (ℂ × Circle) where
  smul g v := (g : ℂ × Circle ≃ₜ ℂ × Circle) v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : ContinuousConstSMul (totalGroup n k m) (ℂ × Circle) :=
  ⟨fun g => (g : ℂ × Circle ≃ₜ ℂ × Circle).continuous⟩

/-- The underlying space of the base of the model. -/
abbrev ModelBase : Type :=
  MulAction.orbitRel.Quotient (baseGroup n m) (⊤ : Opens Plane)

/-- The underlying space of the total space of the model. -/
abbrev ModelTotal : Type :=
  MulAction.orbitRel.Quotient (totalGroup n k m) (ℂ × Circle)

/-- The projection of the model. -/
def modelProj : C(ModelTotal n k m, ModelBase n m) where
  toFun := Quotient.lift (fun v => Quotient.mk _ (planeTop v.1)) fun v w h => by
    obtain ⟨g, hg⟩ := h
    obtain ⟨γ, hγ, hgγ⟩ := exists_baseGroup_of_mem g.2
    refine Quotient.sound ⟨⟨γ, hγ⟩, ?_⟩
    change planeTop (γ (planeTop.symm (planeTop w.1))) = planeTop v.1
    rw [Homeomorph.symm_apply_apply, ← hgγ, show (g : ℂ × Circle ≃ₜ ℂ × Circle) w = v from hg]
  continuous_toFun :=
    (continuous_quotient_mk'.comp (planeTop.continuous.comp continuous_fst)).quotient_lift _

theorem connectedSpace_modelBase : ConnectedSpace (ModelBase n m) :=
  haveI : ConnectedSpace (⊤ : Opens Plane) := planeTop.surjective.connectedSpace planeTop.continuous
  Quotient.mk''_surjective.connectedSpace continuous_quotient_mk'

variable [NeZero n]

instance : Finite (baseGroup n m) :=
  finite_baseGroup m (Nat.pos_of_ne_zero (NeZero.ne n))

instance : Finite (totalGroup n k m) :=
  finite_totalGroup m (Nat.pos_of_ne_zero (NeZero.ne n))

instance : T2Space (ModelBase n m) :=
  t2Space_quotient _ 2

instance : T2Space (ModelTotal n k m) :=
  t2Space_of_properlyDiscontinuousSMul_of_t2Space

/-- The chart of the model. -/
abbrev modelChart (hk : k < n) : FibredChart (modelProj n k m) where
  chart := Chart.quotient (baseGroup n m) 2
  order := n
  order_pos := Nat.pos_of_ne_zero (NeZero.ne n)
  hasMirror := m
  coord := planeTop.symm
  groupEquiv := MulEquiv.refl _
  coord_smul γ y := planeTop.symm_apply_apply _
  twist := k
  twist_lt := hk
  quotientMap := Quotient.mk _
  continuous_quotientMap := continuous_quotient_mk'
  isOpenMap_quotientMap := isOpenMap_quotient_mk'_mul
  range_quotientMap := by
    rw [range_quotient_mk, eq_comm, eq_univ_iff_forall]
    exact fun _ => trivial
  quotientMap_eq_iff v w := by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := Quotient.exact h
      exact ⟨_, inv_mem g.2, by rw [← hg]; exact inv_smul_smul g w⟩
    · rintro ⟨g, hg, rfl⟩
      exact (Quotient.sound (s := MulAction.orbitRel (totalGroup n k m) (ℂ × Circle))
        ⟨⟨g, hg⟩, rfl⟩).symm
  map_quotientMap _ := rfl

/-- The fibred orbifold of the model: for `n = 1` without mirrors the trivial fibration of the
plane, in general a fibred neighbourhood of a cone point or of a corner reflector of order `n`
with twist `k`. -/
abbrev modelOrbifold (hk : k < n) : SeifertFiberedOrbifold (ModelTotal n k m) (ModelBase n m) where
  t2Space := inferInstance
  proj := modelProj n k m
  baseAtlas := Atlas.quotient (baseGroup n m) 2
  charts := {modelChart n k m hk}
  chart_mem_baseAtlas := by
    rintro _ rfl
    exact (atlas_charts_single (Chart.quotient (baseGroup n m) 2) rfl).symm ▸ Set.mem_singleton _
  exists_mem_domain x := ⟨_, rfl, trivial⟩
  oriented := by
    rintro _ rfl _ rfl v w h
    obtain ⟨g, hg, rfl⟩ := ((modelChart n k m hk).quotientMap_eq_iff v w).1 h
    exact ⟨g.toOpenPartialHomeomorph, trivial, rfl,
      fun u _ => ((((modelChart n k m hk).quotientMap_eq_iff u (g u)).2 ⟨g, hg, rfl⟩)).symm,
      preservesOrientationAt_standard (isStandard_of_mem (Nat.pos_of_ne_zero (NeZero.ne n)) hg) v⟩

/-! ### Sections of the models and their indices -/

/-- The direction of a non-zero complex number. -/
def direction (z : ℂ) : Circle :=
  Circle.exp z.arg

theorem norm_mul_direction (z : ℂ) : (‖z‖ : ℂ) * (direction z : ℂ) = z := by
  rw [direction, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

theorem coe_direction {z : ℂ} (hz : z ≠ 0) : (direction z : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), mul_comm, norm_mul_direction]

theorem continuousOn_direction : ContinuousOn direction {0}ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_induced_rng.2 ?_
  refine Continuous.congr (f := fun z : ({0}ᶜ : Set ℂ) => (z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ?_ fun z => (coe_direction z.2).symm
  exact continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
    fun z => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)

theorem direction_mul (a : Circle) {z : ℂ} (hz : z ≠ 0) :
    direction ((a : ℂ) * z) = a * direction z := by
  refine Circle.ext ?_
  rw [Circle.coe_mul, coe_direction hz, coe_direction (mul_ne_zero (Circle.coe_ne_zero a) hz),
    norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]

theorem direction_conj {z : ℂ} (hz : z ≠ 0) : direction (conj z) = (direction z)⁻¹ := by
  refine Circle.ext ?_
  rw [Circle.coe_inv_eq_conj, coe_direction hz, coe_direction (by simpa using hz),
    Complex.norm_conj, map_div₀, Complex.conj_ofReal]

theorem isPrimitiveRoot_root : IsPrimitiveRoot (root n : ℂ) n := by
  convert Complex.isPrimitiveRoot_exp n (NeZero.ne n) using 1
  rw [root, Circle.coe_exp]
  push_cast
  ring_nf

theorem root_pow_eq_iff {i j : Fin n} : root n ^ (i : ℕ) = root n ^ (j : ℕ) ↔ i = j :=
  ⟨fun h => Fin.ext ((isPrimitiveRoot_root n).pow_inj i.2 j.2
    (by simpa using congrArg (fun a : Circle => (a : ℂ)) h)), fun h => h ▸ rfl⟩

theorem exists_root_pow {w : Circle} (hw : w ^ n = 1) : ∃ i : Fin n, root n ^ (i : ℕ) = w := by
  obtain ⟨i, hi, h⟩ := (isPrimitiveRoot_root n).eq_pow_of_pow_eq_one
    (show (w : ℂ) ^ n = 1 by rw [← Circle.coe_pow, hw, Circle.coe_one])
  exact ⟨⟨i, hi⟩, Circle.ext (by simpa using h)⟩

/-- The condition on a point of `ℂ × S¹` to lie on one of the `n` sheets that turn `j` times
about the origin. -/
def OnSheets (j : ℤ) (v : ℂ × Circle) : Prop :=
  v.2 ^ n = if v.1 = 0 then 1 else (direction v.1 ^ j) ^ n

omit [NeZero n] in
theorem onSheets_standard {g : ℂ × Circle ≃ₜ ℂ × Circle} (hg : IsStandard n g) (j : ℤ)
    (v : ℂ × Circle) : OnSheets n j (g v) ↔ OnSheets n j v := by
  obtain ⟨a, b, ha, hb, hg⟩ := hg
  have haj : (a ^ j) ^ n = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha, one_zpow]
  unfold OnSheets
  rcases hg with hg | hg <;> rw [hg v] <;> rcases eq_or_ne v.1 0 with h | h
  · simp [h, mul_pow, hb]
  · simp [h, direction_mul a h, mul_pow, hb, mul_zpow, haj]
  · simp [h, mul_pow, hb]
  · have h' : conj v.1 ≠ 0 := by simpa using h
    simp [h, direction_mul a h', direction_conj h, mul_pow, hb, mul_zpow, haj]

/-- The weighted sheets of the model: each of the `n` sheets carries the weight `1/n`. -/
def sheets (j : ℤ) : ModelTotal n k m → ℚ :=
  Quotient.lift (fun v => if OnSheets n j v then 1 / (n : ℚ) else 0) fun v w h => by
    obtain ⟨g, rfl⟩ := h
    exact if_congr (onSheets_standard n (isStandard_of_mem (Nat.pos_of_ne_zero (NeZero.ne n)) g.2)
      j w) rfl rfl

/-- The centre of the model. -/
def centre : ModelBase n m :=
  Quotient.mk _ (planeTop 0)

variable (hk : k < n)

theorem point_eq_mk (z : ℂ) : (modelChart n k m hk).point z = Quotient.mk _ (planeTop z) :=
  rfl

theorem point_eq_centre_iff (z : ℂ) : (modelChart n k m hk).point z = centre n m ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨(γ : baseGroup n m), hγ⟩ := Quotient.exact h
  have h0 : (γ : ℂ ≃ₜ ℂ) 0 = 0 := by
    obtain ⟨g, hg, hgv⟩ := exists_totalGroup_of_mem (k := k) γ.2
    obtain ⟨a, b, -, -, hg'⟩ := isStandard_of_mem (Nat.pos_of_ne_zero (NeZero.ne n)) hg
    rw [← hgv (0, 1)]
    rcases hg' with hg' | hg' <;> simp [hg']
  have h1 : planeTop ((γ : ℂ ≃ₜ ℂ) (planeTop.symm (planeTop 0))) = planeTop z := hγ
  rw [Homeomorph.symm_apply_apply, h0] at h1
  exact (planeTop.injective h1).symm

theorem sum_sheets (u w : Circle) :
    (∑ i : Fin n, if u * root n ^ (i : ℕ) = w then 1 / (n : ℚ) else 0) =
      if w ^ n = u ^ n then 1 / (n : ℚ) else 0 := by
  by_cases h : w ^ n = u ^ n
  · obtain ⟨i, hi⟩ := exists_root_pow n (w := u⁻¹ * w) (by rw [mul_pow, h, inv_pow, inv_mul_cancel])
    rw [if_pos h, Finset.sum_eq_single i]
    · rw [if_pos (by rw [hi, mul_inv_cancel_left])]
    · intro l _ hl
      refine if_neg fun h' => hl ((root_pow_eq_iff n).1 ?_)
      rw [hi, ← h', inv_mul_cancel_left]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun i _ => if_neg fun h' => h ?_
    rw [← h', mul_pow, ← pow_mul, mul_comm (i : ℕ), pow_mul,
      root_pow n (Nat.pos_of_ne_zero (NeZero.ne n)), one_pow, mul_one]

/-- The sheets that do not turn form a rational section of the model. -/
theorem hasRationalSection_model : (modelOrbifold n k m hk).HasRationalSection := by
  refine ⟨sheets n k m 0, Set.finite_empty, ?_⟩
  rintro _ rfl z₀ -
  refine ⟨univ, n, fun i _ => 1 * root n ^ (i : ℕ), fun _ => 1 / (n : ℚ), univ_mem,
    fun i => ⟨continuousOn_const, one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n)))⟩,
    by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 (NeZero.ne n))], fun z _ w => ?_⟩
  rw [sum_sheets]
  exact if_congr (by simp [OnSheets]) rfl rfl

/-- Away from the centre the sheets that turn `j` times form a rational section. -/
theorem isRationalSectionOff_sheets (j : ℤ) :
    (modelOrbifold n k m hk).IsRationalSectionOff (sheets n k m j) {centre n m} := by
  refine ⟨Set.finite_singleton _, ?_⟩
  rintro _ rfl z₀ hz₀
  have hz : z₀ ≠ 0 := fun h => hz₀ ((point_eq_centre_iff n k m hk z₀).2 h)
  refine ⟨{0}ᶜ, n, fun i z => direction z ^ j * root n ^ (i : ℕ), fun _ => 1 / (n : ℚ),
    isOpen_compl_singleton.mem_nhds hz,
    fun i => ⟨(continuousOn_direction.zpow j).mul continuousOn_const,
      one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n)))⟩,
    by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 (NeZero.ne n))], fun z hz' w => ?_⟩
  rw [sum_sheets]
  exact if_congr (by simp [OnSheets, show z ≠ 0 from hz']) rfl rfl

/-- The Euler number of the model is `0`, and only `0`: it has a rational section. -/
theorem hasEulerNumber_model_iff [ConnectedSpace (ModelBase n m)] (e : ℚ) :
    (modelOrbifold n k m hk).HasEulerNumber e ↔ e = 0 := by
  refine ⟨fun h => h.2 (hasRationalSection_model n k m hk), ?_⟩
  rintro rfl
  obtain ⟨W, hW⟩ := hasRationalSection_model n k m hk
  exact ⟨⟨W, ∅, fun _ => 0, by simpa using hW, by simp, by simp⟩, fun _ => rfl⟩

/-- The invariants of the model: twist `k` at the centre, `0` elsewhere, Euler number `0`. -/
def modelInvariants : SeifertInvariants (ModelBase n m) where
  baseAtlas := (modelOrbifold n k m hk).baseAtlas
  twist x := if x = centre n m then k else 0
  twist_lt x := ⟨(modelChart n k m hk).toLinearChart,
    (modelOrbifold n k m hk).chart_mem_baseAtlas _ rfl, trivial, by
    by_cases h : x = centre n m
    · subst h
      rw [if_pos rfl, LinearChart.orderAt, if_pos (show (modelChart n k m hk).point 0 = centre n m from rfl)]
      exact hk
    · rw [if_neg h, LinearChart.orderAt, if_neg (fun h' => h (h'.symm.trans rfl))]
      exact Nat.one_pos⟩
  eulerNumber := 0

/-- The model has these invariants. -/
theorem hasInvariants_model [ConnectedSpace (ModelBase n m)] :
    (modelOrbifold n k m hk).HasInvariants (modelInvariants n k m hk) := by
  refine ⟨rfl, fun x => ⟨_, rfl, trivial, ?_⟩, (hasEulerNumber_model_iff n k m hk 0).2 rfl⟩
  change (if x = centre n m then k else 0) = _
  rw [FibredChart.twistAt]
  by_cases h : x = centre n m
  · rw [if_pos h, if_pos (h.symm ▸ rfl)]
  · rw [if_neg h, if_neg fun h' => h (h'.symm.trans rfl)]

/-- The invariants of the model are `k` at the centre, `0` elsewhere and Euler number `0`. -/
theorem eq_of_hasInvariants_model [ConnectedSpace (ModelBase n m)]
    {I : SeifertInvariants (ModelBase n m)} (h : (modelOrbifold n k m hk).HasInvariants I) :
    I.twist (centre n m) = k ∧ (∀ x, x ≠ centre n m → I.twist x = 0) ∧ I.eulerNumber = 0 := by
  refine ⟨?_, fun x hx => ?_, (hasEulerNumber_model_iff n k m hk _).1 h.2.2⟩
  · obtain ⟨c, rfl, -, h'⟩ := h.2.1 (centre n m)
    rw [h', FibredChart.twistAt, if_pos]
    rfl
  · obtain ⟨c, rfl, -, h'⟩ := h.2.1 x
    rw [h', FibredChart.twistAt, if_neg]
    exact fun h'' => hx (h''.symm.trans rfl)

/-- The plane with the trivial fibration: its twist is `0` everywhere and its Euler number `0`. -/
theorem trivialFibration_invariants [ConnectedSpace (ModelBase 1 false)]
    {I : SeifertInvariants (ModelBase 1 false)}
    (h : (modelOrbifold 1 0 false one_pos).HasInvariants I) :
    (∀ x, I.twist x = 0) ∧ I.eulerNumber = 0 := by
  obtain ⟨h0, h1, h2⟩ := eq_of_hasInvariants_model 1 0 false one_pos h
  exact ⟨fun x => (em (x = centre 1 false)).elim (fun hx => hx ▸ h0) (h1 x), h2⟩

theorem card_baseGroup_false : Nat.card (baseGroup n false) = n := by
  rw [baseGroup, if_neg (by simp), ← Subgroup.zpowers_eq_closure, Nat.card_zpowers]
  have hp : ∀ (i : ℕ) (z : ℂ), (baseRotation n ^ i) z = (root n : ℂ) ^ i * z := by
    intro i z
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Homeomorph.mul_apply, ih, pow_succ', mul_assoc]; rfl
  refine (orderOf_eq_iff (Nat.pos_of_ne_zero (NeZero.ne n))).2
    ⟨Homeomorph.ext fun z => by rw [hp, (isPrimitiveRoot_root n).pow_eq_one, one_mul]; rfl,
      fun i hi hi0 h => ?_⟩
  exact (isPrimitiveRoot_root n).pow_ne_one_of_pos_of_lt hi0.ne' hi
    (by simpa [hp] using congrArg (fun f : ℂ ≃ₜ ℂ => f 1) h)

theorem card_stabilizer_centre :
    Nat.card {g : baseGroup n false // (g : ℂ ≃ₜ ℂ) 0 = 0} = n := by
  refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun γ => ?_)).trans (card_baseGroup_false n)
  obtain ⟨g, hg, hgv⟩ := exists_totalGroup_of_mem (k := 0) γ.2
  obtain ⟨a, b, -, -, hg'⟩ := isStandard_of_mem (Nat.pos_of_ne_zero (NeZero.ne n)) hg
  rw [← hgv (0, 1)]
  rcases hg' with hg' | hg' <;> simp [hg']

/-- The `n` sheets at parameter `t` of a circle about the origin. -/
def sheetSet (j : ℤ) (t : ℝ) : Finset Circle :=
  Finset.univ.image fun i : Fin n => Circle.exp (j * t) * root n ^ (i : ℕ)

theorem sheets_circle (j : ℤ) {r : ℝ} (hr : 0 < r) (t : ℝ) (w : Circle) :
    sheets n k m j ((modelChart n k m hk).quotientMap ((r : ℂ) * (Circle.exp t : ℂ), w)) =
      if w ∈ sheetSet n j t then 1 / (n : ℚ) else 0 := by
  have hz : (r : ℂ) * (Circle.exp t : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
  have hdir : direction ((r : ℂ) * (Circle.exp t : ℂ)) = Circle.exp t := by
    refine Circle.ext ?_
    rw [coe_direction hz, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  refine if_congr ?_ rfl rfl
  simp only [OnSheets, if_neg hz, hdir, ← Circle.exp_zsmul, zsmul_eq_mul, sheetSet,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_root_pow n (w := (Circle.exp (j * t))⁻¹ * w)
      (by rw [mul_pow, h, inv_pow, inv_mul_cancel])
    exact ⟨i, by rw [hi, mul_inv_cancel_left]⟩
  · rintro ⟨i, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm (i : ℕ), pow_mul,
      root_pow n (Nat.pos_of_ne_zero (NeZero.ne n)), one_pow, mul_one]

theorem prod_sheetSet (j : ℤ) (t : ℝ) (q : ℕ) :
    ∏ w ∈ sheetSet n j t, w ^ q =
      Circle.exp ((j * (n * q) : ℤ) * t) * ∏ i : Fin n, (root n ^ (i : ℕ)) ^ q := by
  rw [sheetSet, Finset.prod_image fun a _ b _ h => (root_pow_eq_iff n).1 (mul_left_cancel h)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, ← Circle.exp_nsmul, nsmul_eq_mul]
  push_cast
  ring_nf

/-- About a cone point of order `n`, the `n` sheets that turn `j` times have index `j / n`. -/
theorem hasIndexAt_sheets (hk : k < n) (j : ℤ) :
    (modelOrbifold n k false hk).HasIndexAt (sheets n k false j) {centre n false} (centre n false)
      ((j : ℚ) / n) := by
  refine ⟨_, rfl, 0, 1, n, j * n, rfl, one_pos, Nat.pos_of_ne_zero (NeZero.ne n),
    fun z hz _ h => hz ((point_eq_centre_iff n k false hk z).1 h), ?_,
    fun t => ∏ w ∈ sheetSet n j t, w ^ 1, ?_, fun t => ⟨sheetSet n j t, fun _ => 1, rfl, fun w => ?_⟩⟩
  · rw [show Nat.card {g : baseGroup n false // (g : ℂ ≃ₜ ℂ) 0 = 0} = n from
      card_stabilizer_centre n]
    have : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    push_cast
    field_simp
  · obtain ⟨c, hc⟩ : ∃ c, Circle.exp c = ∏ i : Fin n, (root n ^ (i : ℕ)) ^ 1 :=
      ⟨_, Circle.exp_arg _⟩
    have := turns_exp one_pos c (j * n)
    convert this using 2 with t
    simp only [prod_sheetSet, Circle.exp_add, hc]
    simp
  · rw [zero_add, sheets_circle n k false hk j one_pos t w, mul_ite, mul_zero,
      mul_one_div_cancel (Nat.cast_ne_zero.2 (NeZero.ne n)), Nat.cast_one]

/-- The index of these sheets is `j / n` and nothing else. -/
theorem index_sheets_eq (hk : k < n) (j : ℤ) {q : ℚ}
    (h : (modelOrbifold n k false hk).HasIndexAt (sheets n k false j) {centre n false}
      (centre n false) q) : q = (j : ℚ) / n := by
  obtain ⟨c, rfl, z₀, r, L, d, hz₀, hr, hL, -, rfl, P, hP, hsum⟩ := h
  obtain rfl := (point_eq_centre_iff n k false hk z₀).1 hz₀
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hmem : ∀ t, Circle.exp (j * t) * root n ^ ((0 : Fin n) : ℕ) ∈ sheetSet n j t :=
    fun t => Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (L : ℚ) = n * q := by
    obtain ⟨A, μ, -, hW⟩ := hsum 0
    have h := hW (Circle.exp (j * 0) * root n ^ ((0 : Fin n) : ℕ))
    rw [zero_add, sheets_circle n k false hk j hr 0, if_pos (hmem 0)] at h
    split_ifs at h with hA
    · exact ⟨_, by rw [← h]; field_simp⟩
    · simp [hn, hL.ne'] at h
  obtain ⟨c, hc⟩ : ∃ c, Circle.exp c = ∏ i : Fin n, (root n ^ (i : ℕ)) ^ q :=
    ⟨_, Circle.exp_arg _⟩
  have hPt : ∀ t, P t = ∏ w ∈ sheetSet n j t, w ^ q := fun t => by
    obtain ⟨A, μ, hprod, hW⟩ := hsum t
    have hval : ∀ w, (if w ∈ A then (μ w : ℚ) else 0) =
        if w ∈ sheetSet n j t then (q : ℚ) else 0 := fun w => by
      rw [← hW w, zero_add, sheets_circle n k false hk j hr t w, mul_ite, mul_zero, hq]
      field_simp
    have hq0 : (q : ℚ) ≠ 0 := fun h0 => by simp [h0, hL.ne'] at hq
    rw [hprod, ← Finset.prod_subset (s₁ := sheetSet n j t) (s₂ := A) (fun w hw => ?_)
      fun w hw hw' => ?_]
    · refine Finset.prod_congr rfl fun w hw => ?_
      have := hval w
      rw [if_pos hw] at this
      split_ifs at this with hA
      · rw [show μ w = q by exact_mod_cast this]
      · exact absurd this.symm hq0
    · by_contra hA
      have := hval w
      rw [if_pos hw, if_neg hA] at this
      exact hq0 this.symm
    · have := hval w
      rw [if_pos hw, if_neg hw'] at this
      rw [show μ w = 0 by exact_mod_cast this, pow_zero]
  have hd : d = j * (n * q) := turns_unique hP (by
    have := turns_exp one_pos c (j * (n * q))
    convert this using 2 with t
    simp only [hPt t, prod_sheetSet, Circle.exp_add, hc]
    simp)
  rw [show Nat.card {g : baseGroup n false // (g : ℂ ≃ₜ ℂ) 0 = 0} = n from card_stabilizer_centre n,
    hd, hq]
  have hq0 : (q : ℚ) ≠ 0 := fun h0 => by simp [h0, hL.ne'] at hq
  push_cast
  field_simp

end Model

/-! ### The Hopf fibration -/

/-- The sphere in `ℂ × ℝ`, the base of the Hopf fibration. -/
abbrev Sphere2 : Type :=
  {p : ℂ × ℝ // Complex.normSq p.1 + p.2 ^ 2 = 1}

/-- The sphere in `ℂ²`, the total space of the Hopf fibration. -/
abbrev Sphere3 : Type :=
  {p : ℂ × ℂ // Complex.normSq p.1 + Complex.normSq p.2 = 1}

/-- The Hopf map `(u, v) ↦ (2 ū v, |u|² - |v|²)`. -/
def hopf : C(Sphere3, Sphere2) where
  toFun p := ⟨(2 * conj p.1.1 * p.1.2, Complex.normSq p.1.1 - Complex.normSq p.1.2), by
    have h := p.2
    simp only [map_mul, Complex.normSq_conj, Complex.normSq_ofNat]
    nlinarith⟩
  continuous_toFun := by fun_prop

/-- The exchange of the two coordinates of `ℂ²`. -/
def swapSphere : Sphere3 ≃ₜ Sphere3 where
  toFun p := ⟨(p.1.2, p.1.1), by rw [add_comm]; exact p.2⟩
  invFun p := ⟨(p.1.2, p.1.1), by rw [add_comm]; exact p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The corresponding map of the base. -/
def swapBase : Sphere2 ≃ₜ Sphere2 where
  toFun p := ⟨(conj p.1.1, -p.1.2), by simpa using p.2⟩
  invFun p := ⟨(conj p.1.1, -p.1.2), by simpa using p.2⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem hopf_swap (p : Sphere3) : hopf (swapSphere p) = swapBase (hopf p) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp only [hopf, swapSphere, swapBase, ContinuousMap.coe_mk, Homeomorph.homeomorph_mk_coe,
      Equiv.coe_fn_mk, map_mul, map_ofNat, Complex.conj_conj]
    ring
  · simp [hopf, swapSphere, swapBase]

/-- The point of the base with coordinate `z`: the point under `(1, z)/√(1 + |z|²)`. -/
def basePoint (z : ℂ) : Sphere2 :=
  ⟨(2 * z / ((1 + Complex.normSq z : ℝ) : ℂ), (1 - Complex.normSq z) / (1 + Complex.normSq z)), by
    have h : (1 : ℝ) + Complex.normSq z ≠ 0 := by positivity [Complex.normSq_nonneg z]
    simp only [map_div₀, map_mul, Complex.normSq_ofNat, Complex.normSq_ofReal]
    field_simp
    ring⟩

theorem one_add_snd_ne_zero_iff (p : Sphere2) : p.1.2 ≠ -1 ↔ 1 + p.1.2 ≠ 0 :=
  not_congr ⟨fun h => by rw [h, add_neg_cancel], fun h => by linarith⟩

/-- The coordinate `z = v/u` of the base away from the south pole. -/
def baseCoord : OpenPartialHomeomorph Sphere2 Plane where
  toFun p := planeEquiv (p.1.1 / ((1 + p.1.2 : ℝ) : ℂ))
  invFun y := basePoint (planeEquiv.symm y)
  source := {p | p.1.2 ≠ -1}
  target := univ
  map_source' _ _ := trivial
  map_target' y _ := by
    intro h
    have h0 := Complex.normSq_nonneg (planeEquiv.symm y)
    simp only [basePoint] at h
    rw [div_eq_iff (by positivity)] at h
    linarith
  left_inv' p hp := by
    have h1 := (one_add_snd_ne_zero_iff p).1 hp
    have hs := p.2
    have hN : 1 + Complex.normSq (p.1.1 / ((1 + p.1.2 : ℝ) : ℂ)) = 2 / (1 + p.1.2) := by
      rw [map_div₀, Complex.normSq_ofReal]
      field_simp
      linarith
    simp only [LinearIsometryEquiv.symm_apply_apply]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simp only [basePoint, hN]
      have : ((1 + p.1.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
      push_cast
      field_simp
      rw [mul_div_cancel_right₀ _ (by simpa using this)]
    · simp only [basePoint]
      rw [show (1 : ℝ) - Complex.normSq _ = 2 - (1 + Complex.normSq _) by ring, hN]
      field_simp
      ring
  right_inv' y _ := by
    set z := planeEquiv.symm y with hz
    have h0 : (0 : ℝ) < 1 + Complex.normSq z := by linarith [Complex.normSq_nonneg z]
    have h1 : (1 : ℝ) + (1 - Complex.normSq z) / (1 + Complex.normSq z) =
        2 / (1 + Complex.normSq z) := by field_simp; ring
    simp only [basePoint, h1]
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, div_div_div_cancel_right₀
      (Complex.ofReal_ne_zero.2 h0.ne'), mul_div_cancel_left₀ _ two_ne_zero, hz,
      LinearIsometryEquiv.apply_symm_apply]
  open_source := isOpen_ne_fun (by fun_prop) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine planeEquiv.continuous.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    exact fun p hp => Complex.ofReal_ne_zero.2 ((one_add_snd_ne_zero_iff p).1 hp)
  continuousOn_invFun := by
    have hden : ∀ z : ℂ, (1 : ℝ) + Complex.normSq z ≠ 0 := fun z => by
      linarith [Complex.normSq_nonneg z]
    refine (Continuous.comp (g := basePoint) ?_ planeEquiv.symm.continuous).continuousOn
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (by fun_prop : Continuous fun z : ℂ => 2 * z).div (by fun_prop)
        fun z => Complex.ofReal_ne_zero.2 (hden z)
    · exact (by fun_prop : Continuous fun z : ℂ => 1 - Complex.normSq z).div (by fun_prop) hden

/-- The two coordinates of the base. -/
def sphereCoord : Bool → OpenPartialHomeomorph Sphere2 Plane
  | false => baseCoord
  | true => swapBase.toOpenPartialHomeomorph.trans baseCoord

theorem sphereCoord_target (i : Bool) : (sphereCoord i).target = univ := by
  cases i <;> simp [sphereCoord, baseCoord]

theorem exists_mem_sphereCoord (p : Sphere2) : ∃ i, p ∈ (sphereCoord i).source := by
  by_cases h : p.1.2 = -1
  · exact ⟨true, by simp [sphereCoord, baseCoord, swapBase, h]; norm_num⟩
  · exact ⟨false, h⟩

/-- The atlas of the sphere. -/
def sphereAtlas : Atlas 2 Sphere2 :=
  Atlas.ofLocallyEuclidean fun p =>
    let ⟨i, hi⟩ := exists_mem_sphereCoord p; ⟨sphereCoord i, hi⟩

theorem baseGroup_one : baseGroup 1 false = ⊥ := by
  rw [baseGroup, if_neg (by simp), Subgroup.closure_eq_bot_iff, Set.singleton_subset_singleton]
  exact Homeomorph.ext fun z => by simp [baseRotation]

theorem totalGroup_one : totalGroup 1 0 false = ⊥ := by
  rw [totalGroup, if_neg (by simp), Subgroup.closure_eq_bot_iff, Set.singleton_subset_singleton]
  exact Homeomorph.ext fun v => by simp [totalRotation, baseRotation]

/-- A chart with trivial group and target the whole plane is linear. -/
def linearChartOf {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X Plane)
    (he : e.target = univ) : LinearChart X where
  chart := Chart.ofOpenPartialHomeomorph e
  order := 1
  order_pos := Nat.one_pos
  hasMirror := false
  coord :=
    { toFun := fun y => planeEquiv.symm y.1
      invFun := fun z => ⟨planeEquiv z, (he.symm ▸ trivial : planeEquiv z ∈ e.target)⟩
      left_inv := fun y => Subtype.ext (planeEquiv.apply_symm_apply y.1)
      right_inv := fun z => planeEquiv.symm_apply_apply z
      continuous_toFun := planeEquiv.symm.continuous.comp continuous_subtype_val
      continuous_invFun := planeEquiv.continuous.subtype_mk _ }
  groupEquiv :=
    haveI : Subsingleton (baseGroup 1 false) := by rw [baseGroup_one]; infer_instance
    { toFun := fun _ => 1
      invFun := fun _ => (1 : Unit)
      left_inv := fun _ => rfl
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => (one_mul 1).symm }
  coord_smul _ _ := rfl

theorem sqrt_norm_add (z : ℂ) : (Real.sqrt (1 + Complex.normSq z) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by linarith [Complex.normSq_nonneg z]))

/-- The point `w (1, z)/√(1 + |z|²)` of the three-sphere. -/
def spherePoint (v : ℂ × Circle) : Sphere3 :=
  ⟨((v.2 : ℂ) / Real.sqrt (1 + Complex.normSq v.1),
    (v.2 : ℂ) * v.1 / Real.sqrt (1 + Complex.normSq v.1)), by
    have h := Complex.normSq_nonneg v.1
    simp only [map_div₀, map_mul, Complex.normSq_ofReal, Circle.normSq_coe, one_mul]
    rw [Real.mul_self_sqrt (by linarith)]
    field_simp⟩

theorem hopf_spherePoint (v : ℂ × Circle) : hopf (spherePoint v) = basePoint v.1 := by
  have h := Complex.normSq_nonneg v.1
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp only [hopf, spherePoint, basePoint, ContinuousMap.coe_mk, map_div₀, Complex.conj_ofReal,
      ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    have hw := Circle.coe_ne_zero v.2
    have hs := sqrt_norm_add v.1
    field_simp
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith),
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by linarith))]
  · simp only [hopf, spherePoint, basePoint, ContinuousMap.coe_mk, map_div₀, map_mul,
      Complex.normSq_ofReal, Circle.normSq_coe, one_mul]
    rw [Real.mul_self_sqrt (by linarith), sub_div]

theorem norm_fst_of_ne (p : Sphere3) (hp : p.1.1 ≠ 0) :
    Real.sqrt (1 + Complex.normSq (p.1.2 / p.1.1)) = 1 / ‖p.1.1‖ := by
  have h : Complex.normSq p.1.1 ≠ 0 := fun h => hp (Complex.normSq_eq_zero.1 h)
  rw [map_div₀, one_add_div h, p.2, Real.sqrt_div' _ (Complex.normSq_nonneg _), Real.sqrt_one,
    Complex.norm_def]

/-- The fibred neighbourhood of the north pole. -/
def spherePointHomeomorph : ℂ × Circle ≃ₜ {p : Sphere3 // p.1.1 ≠ 0} where
  toFun v := ⟨spherePoint v, div_ne_zero (Circle.coe_ne_zero _) (sqrt_norm_add _)⟩
  invFun p := (p.1.1.2 / p.1.1.1, direction p.1.1.1)
  left_inv v := by
    have hs : (0 : ℝ) < Real.sqrt (1 + Complex.normSq v.1) :=
      Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg v.1])
    have hw := Circle.coe_ne_zero v.2
    have hs' := sqrt_norm_add v.1
    refine Prod.ext ?_ (Circle.ext ?_)
    · simp only [spherePoint]
      field_simp
    · simp only [spherePoint]
      rw [coe_direction (div_ne_zero hw hs'), norm_div, Circle.norm_coe, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs]
      push_cast
      field_simp
  right_inv p := by
    have hn : (‖p.1.1.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 p.2)
    have := p.2
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · simp only [spherePoint, norm_fst_of_ne p.1 p.2, coe_direction p.2]
      push_cast
      field_simp
    · simp only [spherePoint, norm_fst_of_ne p.1 p.2, coe_direction p.2]
      push_cast
      field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact (by fun_prop : Continuous fun v : ℂ × Circle => (v.2 : ℂ)).div (by fun_prop)
        fun v => sqrt_norm_add v.1
    · exact (by fun_prop : Continuous fun v : ℂ × Circle => (v.2 : ℂ) * v.1).div (by fun_prop)
        fun v => sqrt_norm_add v.1
  continuous_invFun := Continuous.prodMk ((by fun_prop : Continuous fun p : {p : Sphere3 // p.1.1 ≠ 0} =>
      p.1.1.2).div (by fun_prop) fun p => p.2)
    (continuousOn_direction.comp_continuous (by fun_prop) fun p => p.2)

theorem isOpenEmbedding_spherePoint : IsOpenEmbedding spherePoint :=
  ((isOpen_ne_fun (by fun_prop : Continuous fun p : Sphere3 => p.1.1)
    continuous_const).isOpenEmbedding_subtypeVal).comp spherePointHomeomorph.isOpenEmbedding

theorem range_spherePoint : range spherePoint = {p : Sphere3 | p.1.1 ≠ 0} := by
  ext p
  refine ⟨fun ⟨v, hv⟩ => hv ▸ (spherePointHomeomorph v).2, fun hp => ?_⟩
  exact ⟨spherePointHomeomorph.symm ⟨p, hp⟩,
    congrArg Subtype.val (spherePointHomeomorph.apply_symm_apply ⟨p, hp⟩)⟩

theorem hopf_mem_source_iff (p : Sphere3) : hopf p ∈ baseCoord.source ↔ p.1.1 ≠ 0 := by
  have h := p.2
  refine not_congr ⟨fun h' => ?_, fun h' => ?_⟩
  · refine Complex.normSq_eq_zero.1 ?_
    simp only [hopf, ContinuousMap.coe_mk] at h'
    linarith
  · simp [hopf, h'] at h ⊢
    linarith

/-- The two parametrisations of the three-sphere. -/
def hopfParam : Bool → ℂ × Circle → Sphere3
  | false => spherePoint
  | true => swapSphere ∘ spherePoint

theorem isOpenEmbedding_hopfParam : ∀ i, IsOpenEmbedding (hopfParam i)
  | false => isOpenEmbedding_spherePoint
  | true => swapSphere.isOpenEmbedding.comp isOpenEmbedding_spherePoint

/-- The fibred charts of the Hopf fibration. -/
def hopfChart (i : Bool) : FibredChart hopf where
  toLinearChart := linearChartOf (sphereCoord i) (sphereCoord_target i)
  twist := 0
  twist_lt := Nat.one_pos
  quotientMap := hopfParam i
  continuous_quotientMap := (isOpenEmbedding_hopfParam i).continuous
  isOpenMap_quotientMap := (isOpenEmbedding_hopfParam i).isOpenMap
  range_quotientMap := by
    cases i
    · exact range_spherePoint.trans (ext fun p => (hopf_mem_source_iff p).symm)
    · rw [show hopfParam true = swapSphere ∘ spherePoint from rfl, range_comp, range_spherePoint]
      ext p
      rw [swapSphere.image_eq_preimage_symm]
      change (swapSphere.symm p).1.1 ≠ 0 ↔ hopf p ∈ (sphereCoord true).source
      rw [← hopf_mem_source_iff, show swapSphere.symm p = swapSphere p from rfl, hopf_swap]
      simp [sphereCoord]
  quotientMap_eq_iff v w := by
    simp only [linearChartOf, totalGroup_one, Subgroup.mem_bot, exists_eq_left,
      (isOpenEmbedding_hopfParam i).injective.eq_iff]
    rfl
  map_quotientMap v := by
    have h : ∀ z, (linearChartOf (sphereCoord i) (sphereCoord_target i)).chart.proj
        ((linearChartOf (sphereCoord i) (sphereCoord_target i)).coord.symm z) =
          (sphereCoord i).symm (planeEquiv z) := fun z => rfl
    rw [h]
    cases i
    · rw [show hopfParam false v = spherePoint v from rfl, hopf_spherePoint]
      simp [sphereCoord, baseCoord]
    · rw [show hopfParam true v = swapSphere (spherePoint v) from rfl, hopf_swap, hopf_spherePoint]
      simp [sphereCoord, baseCoord, swapBase]

/-- The change of parametrisation `(z, w) ↦ (1/z, w z/|z|)`. -/
def hopfTransition : OpenPartialHomeomorph (ℂ × Circle) (ℂ × Circle) where
  toFun v := (v.1⁻¹, v.2 * direction v.1)
  invFun v := (v.1⁻¹, v.2 * direction v.1)
  source := {v | v.1 ≠ 0}
  target := {v | v.1 ≠ 0}
  map_source' _ hv := inv_ne_zero hv
  map_target' _ hv := inv_ne_zero hv
  left_inv' v hv := by
    have h : direction v.1⁻¹ = (direction v.1)⁻¹ := by
      refine Circle.ext ?_
      rw [Circle.coe_inv, coe_direction hv, coe_direction (inv_ne_zero hv), norm_inv,
        Complex.ofReal_inv, inv_div_inv, inv_div]
    rw [inv_inv, h, mul_inv_cancel_right]
  right_inv' v hv := by
    have h : direction v.1⁻¹ = (direction v.1)⁻¹ := by
      refine Circle.ext ?_
      rw [Circle.coe_inv, coe_direction hv, coe_direction (inv_ne_zero hv), norm_inv,
        Complex.ofReal_inv, inv_div_inv, inv_div]
    rw [inv_inv, h, mul_inv_cancel_right]
  open_source := isOpen_ne_fun continuous_fst continuous_const
  open_target := isOpen_ne_fun continuous_fst continuous_const
  continuousOn_toFun := (continuousOn_inv₀.comp continuousOn_fst fun _ h => h).prodMk
    (continuousOn_snd.mul (continuousOn_direction.comp continuousOn_fst fun _ h => h))
  continuousOn_invFun := (continuousOn_inv₀.comp continuousOn_fst fun _ h => h).prodMk
    (continuousOn_snd.mul (continuousOn_direction.comp continuousOn_fst fun _ h => h))

theorem hopfTransition_apply (v : ℂ × Circle) :
    hopfTransition v = (v.1⁻¹, v.2 * direction v.1) :=
  rfl

theorem swap_spherePoint_transition {v : ℂ × Circle} (hv : v.1 ≠ 0) :
    swapSphere (spherePoint (hopfTransition v)) = spherePoint v := by
  have hn : (0 : ℝ) < ‖v.1‖ := norm_pos_iff.2 hv
  have hn' : (‖v.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  have hs := sqrt_norm_add v.1
  have hroot : Real.sqrt (1 + Complex.normSq v.1⁻¹) =
      Real.sqrt (1 + Complex.normSq v.1) / ‖v.1‖ := by
    rw [eq_div_iff hn.ne', Complex.norm_def, ← Real.sqrt_mul (by
      linarith [Complex.normSq_nonneg v.1⁻¹]), map_inv₀, add_mul, one_mul,
      inv_mul_cancel₀ (fun h => hv (Complex.normSq_eq_zero.1 h)), add_comm]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp only [swapSphere, spherePoint, hopfTransition_apply, Homeomorph.homeomorph_mk_coe,
      Equiv.coe_fn_mk]
    rw [hroot, Circle.coe_mul, coe_direction hv]
    push_cast
    field_simp
  · simp only [swapSphere, spherePoint, hopfTransition_apply, Homeomorph.homeomorph_mk_coe,
      Equiv.coe_fn_mk]
    rw [hroot, Circle.coe_mul, coe_direction hv]
    push_cast
    field_simp

/-- The loop `t ↦ K e^{it} / (1 + a e^{it})` turns once when `|a| < 1` and `K ≠ 0`. -/
theorem turns_mobius {K a : ℂ} (hK : K ≠ 0) (ha : ‖a‖ < 1) :
    Turns (fun t => K * (Circle.exp t : ℂ) / (1 + a * (Circle.exp t : ℂ))) 1 := by
  have hre : ∀ t : ℝ, 0 < (1 + a * (Circle.exp t : ℂ)).re := fun t => by
    have := Complex.abs_re_le_norm (a * (Circle.exp t : ℂ))
    rw [norm_mul, Circle.norm_coe, mul_one] at this
    simp only [Complex.add_re, Complex.one_re]
    linarith [abs_le.1 this]
  have hne : ∀ t : ℝ, (1 + a * (Circle.exp t : ℂ)) ≠ 0 := fun t h => by
    have := hre t
    rw [h, Complex.zero_re] at this
    exact lt_irrefl _ this
  refine ⟨fun t => K.arg + t - (1 + a * (Circle.exp t : ℂ)).arg,
    fun t => ‖K‖ / ‖1 + a * (Circle.exp t : ℂ)‖, ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · refine (continuous_const.add continuous_id).sub (continuous_iff_continuousAt.2 fun t => ?_)
    exact ContinuousAt.comp (x := t) (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (.inl (hre t))))
      (by fun_prop)
  · exact div_pos (norm_pos_iff.2 hK) (norm_pos_iff.2 (hne t))
  · beta_reduce
    rw [show K * (Circle.exp t : ℂ) / (1 + a * (Circle.exp t : ℂ)) =
      (‖K‖ : ℂ) * (direction K : ℂ) * (Circle.exp t : ℂ) /
        ((‖1 + a * (Circle.exp t : ℂ)‖ : ℂ) * (direction (1 + a * (Circle.exp t : ℂ)) : ℂ)) by
      simp only [norm_mul_direction]]
    simp only [direction, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, Circle.coe_mul,
      Circle.coe_inv]
    push_cast
    have h1 := Circle.coe_ne_zero (Circle.exp (1 + a * (Circle.exp t : ℂ)).arg)
    have h2 : ((‖1 + a * (Circle.exp t : ℂ)‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne t))
    field_simp
  · simp only [Circle.exp_add, Circle.exp_two_pi, mul_one, Int.cast_one]
    ring

theorem preservesOrientationAt_hopfTransition {v : ℂ × Circle} (hv : v.1 ≠ 0) :
    PreservesOrientationAt hopfTransition v := by
  refine ⟨1, .inl rfl, ‖v.1‖, norm_pos_iff.2 hv, fun s hs => ?_, fun t => t, rfl, continuousOn_id,
    fun x _ y _ h => by simpa using h, fun t _ => ⟨hv, ?_⟩⟩
  · have hne : ∀ t : ℝ, v.1 + (s : ℂ) * (Circle.exp t : ℂ) ≠ 0 := fun t h => by
      have := congrArg norm (eq_neg_of_add_eq_zero_left h)
      rw [norm_neg, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs.1] at this
      linarith [hs.2]
    refine ⟨hne, ?_⟩
    have ha : ‖(s : ℂ) / v.1‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1,
        div_lt_one (norm_pos_iff.2 hv)]
      exact hs.2
    have hK : -(s : ℂ) / v.1 ^ 2 ≠ 0 :=
      div_ne_zero (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hs.1.ne')) (pow_ne_zero _ hv)
    convert turns_mobius hK ha using 2 with t
    have h1 := hne t
    simp only [hopfTransition_apply]
    rw [show (1 : ℂ) + (s : ℂ) / v.1 * (Circle.exp t : ℂ) =
      (v.1 + (s : ℂ) * (Circle.exp t : ℂ)) / v.1 by field_simp]
    field_simp
    ring
  · simp only [hopfTransition_apply]
    rw [mul_right_comm]

/-- The Hopf fibration. -/
abbrev hopfOrbifold : SeifertFiberedOrbifold Sphere3 Sphere2 where
  t2Space := inferInstance
  proj := hopf
  baseAtlas := sphereAtlas
  charts := range hopfChart
  chart_mem_baseAtlas := by
    rintro _ ⟨i, rfl⟩
    exact ⟨sphereCoord i, rfl⟩
  exists_mem_domain p := let ⟨i, hi⟩ := exists_mem_sphereCoord p; ⟨_, ⟨i, rfl⟩, hi⟩
  oriented := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ v w h
    change hopfParam i v = hopfParam j w at h
    rcases eq_or_ne i j with rfl | hij
    · obtain rfl := (isOpenEmbedding_hopfParam i).injective h
      exact ⟨(Homeomorph.refl _).toOpenPartialHomeomorph, trivial, rfl, fun _ _ => rfl,
        preservesOrientationAt_standard (n := 1) ⟨1, 1, one_pow _, one_pow _, .inl fun v => by simp⟩ v⟩
    · have hv : v.1 ≠ 0 := by
        intro h0
        cases i <;> cases j <;> first | exact absurd rfl hij | skip
        all_goals
          have := congrArg (fun p : Sphere3 => (p.1.1, p.1.2)) h
          simp [hopfParam, swapSphere, spherePoint, h0, sqrt_norm_add] at this
          first
            | exact div_ne_zero (Circle.coe_ne_zero _) (sqrt_norm_add _) this.1.symm
            | exact div_ne_zero (Circle.coe_ne_zero _) (sqrt_norm_add _) this.2.symm
      have hvw : hopfTransition v = w := by
        apply isOpenEmbedding_spherePoint.injective
        cases i <;> cases j <;> first | exact absurd rfl hij | skip
        · exact swapSphere.injective ((swap_spherePoint_transition hv).trans h)
        · change swapSphere (spherePoint v) = spherePoint w at h
          rw [← h, ← swap_spherePoint_transition hv]
          rfl
      refine ⟨hopfTransition, hv, hvw, fun u hu => ?_, preservesOrientationAt_hopfTransition hv⟩
      cases i <;> cases j <;> first | exact absurd rfl hij | skip
      · exact swap_spherePoint_transition hu
      · change spherePoint (hopfTransition u) = swapSphere (spherePoint u)
        rw [← swap_spherePoint_transition (v := u) hu]
        rfl

theorem point_hopfChart (i : Bool) (z : ℂ) :
    (hopfChart i).point z = hopf (hopfParam i (z, 1)) :=
  ((hopfChart i).map_quotientMap (z, 1)).symm

/-- The north pole and the south pole of the base. -/
def pole : Bool → Sphere2
  | false => ⟨(0, 1), by simp⟩
  | true => ⟨(0, -1), by simp⟩

theorem point_hopfChart_zero (i : Bool) : (hopfChart i).point 0 = pole i := by
  cases i <;> rw [point_hopfChart] <;> refine Subtype.ext (Prod.ext ?_ ?_) <;>
    simp [hopfParam, hopf, spherePoint, swapSphere, pole]

theorem point_false_ne_pole (z : ℂ) : (hopfChart false).point z ≠ pole true := by
  rw [point_hopfChart]
  intro h
  refine baseCoord.map_target (x := planeEquiv z) trivial ?_
  change (basePoint (planeEquiv.symm (planeEquiv z))).1.2 = -1
  rw [LinearIsometryEquiv.symm_apply_apply, ← hopf_spherePoint (z, 1)]
  exact (congrArg (fun p : Sphere2 => p.1.2) h).trans rfl

/-- A circle point over a non-zero point in the second chart, read in the first. -/
theorem param_true_eq {v : ℂ × Circle} (hv : v.1 ≠ 0) :
    hopfParam true v = spherePoint (hopfTransition v) := by
  change swapSphere (spherePoint v) = _
  rw [← swap_spherePoint_transition hv]
  rfl

theorem connectedSpace_sphere2 : ConnectedSpace Sphere2 := by
  have h : ∀ i, IsPreconnected (range (hopfChart i).point) := fun i => by
    rw [show (hopfChart i).point = fun z => hopf (hopfParam i (z, 1)) from
      funext (point_hopfChart i)]
    exact isPreconnected_range
      (hopf.continuous.comp ((isOpenEmbedding_hopfParam i).continuous.comp (by fun_prop)))
  have hcover : range (hopfChart false).point ∪ range (hopfChart true).point = univ := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨i, hi⟩ := exists_mem_sphereCoord p
    have : p ∈ range (hopfChart i).point := by
      refine ⟨planeEquiv.symm (sphereCoord i p), ?_⟩
      change (sphereCoord i).symm (planeEquiv (planeEquiv.symm (sphereCoord i p))) = p
      rw [LinearIsometryEquiv.apply_symm_apply, (sphereCoord i).left_inv hi]
    cases i
    exacts [.inl this, .inr this]
  have hmeet : (hopfChart true).point 1 ∈ range (hopfChart false).point := by
    refine ⟨(hopfTransition (1, 1)).1, ?_⟩
    rw [point_hopfChart, point_hopfChart, param_true_eq one_ne_zero]
    change hopf (spherePoint ((hopfTransition (1, 1)).1, 1)) = _
    rw [hopf_spherePoint, hopf_spherePoint]
  haveI : PreconnectedSpace Sphere2 :=
    ⟨hcover ▸ IsPreconnected.union' ⟨_, hmeet, mem_range_self 1⟩ (h false) (h true)⟩
  exact ⟨⟨pole false⟩⟩

instance : ConnectedSpace Sphere2 :=
  connectedSpace_sphere2

/-- The section with `u` real and positive, away from the south pole. -/
def hopfSection (p : Sphere3) : ℚ :=
  if 0 < p.1.1.re ∧ p.1.1.im = 0 then 1 else 0

theorem coe_re_im_iff {r : ℝ} (hr : 0 < r) (w : Circle) :
    (0 < ((w : ℂ) * (r : ℂ)).re ∧ ((w : ℂ) * (r : ℂ)).im = 0) ↔ w = 1 := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => by simp [h, hr]⟩
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.mul_im, zero_add, mul_eq_zero, hr.ne', false_or, or_false] at h1 h2
  have h3 := Circle.normSq_coe w
  rw [Complex.normSq_apply, h2, mul_zero, add_zero] at h3
  refine Circle.ext (Complex.ext ?_ (by simpa using h2))
  have hpos : 0 < (w : ℂ).re := pos_of_mul_pos_left h1 hr.le
  simp only [Circle.coe_one, Complex.one_re]
  nlinarith

theorem hopfSection_param_false (z : ℂ) (w : Circle) :
    hopfSection (spherePoint (z, w)) = if (1 : Circle) = w then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  have hr : 0 < 1 / Real.sqrt (1 + Complex.normSq z) :=
    one_div_pos.2 (Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg z]))
  rw [show ((1 : Circle) = w ↔ w = 1) from eq_comm, ← coe_re_im_iff hr w]
  simp [spherePoint, div_eq_mul_inv]

theorem hopfSection_param_true {z : ℂ} (hz : z ≠ 0) (w : Circle) :
    hopfSection (hopfParam true (z, w)) = if (direction z)⁻¹ = w then 1 else 0 := by
  rw [param_true_eq (v := (z, w)) hz, hopfTransition_apply, hopfSection_param_false]
  exact if_congr (by rw [eq_comm, mul_eq_one_iff_eq_inv, eq_comm]) rfl rfl

theorem isRationalSectionOff_hopfSection :
    hopfOrbifold.IsRationalSectionOff hopfSection {pole true} := by
  refine ⟨Set.finite_singleton _, ?_⟩
  rintro _ ⟨i, rfl⟩ z₀ hz₀
  cases i
  · exact ⟨univ, 1, fun _ _ => 1, fun _ => 1, univ_mem, fun _ => ⟨continuousOn_const, one_pos⟩,
      by simp, fun z _ w => by
        rw [Fin.sum_univ_one]
        exact hopfSection_param_false z w⟩
  · have hz : z₀ ≠ 0 := fun h => hz₀ (h ▸ point_hopfChart_zero true)
    exact ⟨{0}ᶜ, 1, fun _ z => (direction z)⁻¹, fun _ => 1, isOpen_compl_singleton.mem_nhds hz,
      fun _ => ⟨continuousOn_direction.inv, one_pos⟩, by simp, fun z hz' w => by
        rw [Fin.sum_univ_one]
        exact hopfSection_param_true hz' w⟩

/-- The singular point of this section has index `-1`. -/
theorem hasIndexAt_hopfSection :
    hopfOrbifold.HasIndexAt hopfSection {pole true} (pole true) (-1) := by
  refine ⟨_, ⟨true, rfl⟩, 0, 1, 1, -1, point_hopfChart_zero true, one_pos, one_pos,
    fun z hz _ h => ?_, ?_, fun t => (Circle.exp t)⁻¹, ?_, fun t =>
      ⟨{(Circle.exp t)⁻¹}, fun _ => 1, by simp, fun w => ?_⟩⟩
  · have h' : (hopfChart true).point z = (hopfChart true).point 0 :=
      (mem_singleton_iff.1 h).trans (point_hopfChart_zero true).symm
    simp only [point_hopfChart] at h'
    refine point_false_ne_pole (hopfTransition (z, 1)).1 ?_
    rw [point_hopfChart, ← point_hopfChart_zero true, point_hopfChart, ← h',
      param_true_eq (v := (z, 1)) hz]
    change hopf (spherePoint ((hopfTransition (z, 1)).1, 1)) = _
    rw [hopf_spherePoint, hopf_spherePoint]
  · have : Subsingleton (baseGroup 1 false) := by rw [baseGroup_one]; infer_instance
    rw [show Nat.card {g : baseGroup (hopfChart true).order (hopfChart true).hasMirror //
      (g : ℂ ≃ₜ ℂ) 0 = 0} = 1 from ?_]
    · norm_num
    · exact Nat.card_eq_one_iff_unique.2
        ⟨⟨fun a b => Subtype.ext (Subsingleton.elim (α := baseGroup 1 false) a.1 b.1)⟩,
          ⟨⟨1, rfl⟩⟩⟩
  · have := turns_exp one_pos 0 (-1)
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, add_zero, Circle.exp_neg,
      Complex.ofReal_one] at this
    exact this
  · rw [zero_add, Complex.ofReal_one, one_mul, Nat.cast_one, one_mul]
    change hopfSection (hopfParam true ((Circle.exp t : ℂ), w)) = _
    rw [hopfSection_param_true (Circle.coe_ne_zero _),
      show direction (Circle.exp t : ℂ) = Circle.exp t from Circle.ext (by
        rw [coe_direction (Circle.coe_ne_zero _), Circle.norm_coe, Complex.ofReal_one, div_one])]
    exact if_congr (by rw [Finset.mem_singleton, eq_comm]) rfl rfl

/-- The value `P` collects the values of `W` at `z` in the chart, each counted `L` times its
weight, when `P = ∏ w^(m w)` and the multiplicities add up to `L`. -/
def IsFibreProduct (W : Sphere3 → ℚ) (i : Bool) (L : ℕ) (z : ℂ) (P : Circle) : Prop :=
  ∃ (A : Finset Circle) (μ : Circle → ℕ), P = ∏ w ∈ A, w ^ μ w ∧ ∑ w ∈ A, μ w = L ∧
    ∀ w, (L : ℚ) * W (hopfParam i (z, w)) = if w ∈ A then (μ w : ℚ) else 0

theorem fibreProduct_unique {W : Sphere3 → ℚ} {i : Bool} {L : ℕ} {z : ℂ} {P Q : Circle}
    (hP : IsFibreProduct W i L z P) (hQ : IsFibreProduct W i L z Q) : P = Q := by
  obtain ⟨A, μ, rfl, -, hA⟩ := hP
  obtain ⟨B, ν, rfl, -, hB⟩ := hQ
  have h : ∀ w, (if w ∈ A then μ w else 0) = if w ∈ B then ν w else 0 := fun w => by
    have := (hA w).symm.trans (hB w)
    split_ifs at this ⊢ <;> exact_mod_cast this
  calc ∏ w ∈ A, w ^ μ w = ∏ w ∈ A ∪ B, w ^ (if w ∈ A then μ w else 0) := by
        rw [← Finset.prod_subset Finset.subset_union_left (f := fun w => w ^ (if w ∈ A then μ w else 0))
          fun w _ hw => by rw [if_neg hw, pow_zero]]
        exact Finset.prod_congr rfl fun w hw => by rw [if_pos hw]
    _ = ∏ w ∈ A ∪ B, w ^ (if w ∈ B then ν w else 0) := by simp only [h]
    _ = ∏ w ∈ B, w ^ ν w := by
        rw [← Finset.prod_subset Finset.subset_union_right (f := fun w => w ^ (if w ∈ B then ν w else 0))
          fun w _ hw => by rw [if_neg hw, pow_zero]]
        exact Finset.prod_congr rfl fun w hw => by rw [if_pos hw]

theorem exists_multiple {W : Sphere3 → ℚ} (hW : hopfOrbifold.IsRationalSectionOff W ∅) :
    ∃ L : ℕ, 0 < L ∧ ∀ i : Bool, ∀ z₀ : ℂ, ‖z₀‖ ≤ 1 →
      ∃ (U : Set ℂ) (P : ℂ → Circle), U ∈ 𝓝 z₀ ∧ ContinuousOn P U ∧
        ∀ z ∈ U, IsFibreProduct W i L z (P z) := by
  choose U m s a hU hs hsum heq using fun (i : Bool) (z₀ : ℂ) =>
    hW.2 (hopfChart i) ⟨i, rfl⟩ z₀ (notMem_empty _)
  have hK := isCompact_closedBall (0 : ℂ) 1
  choose T hT hcov using fun i => hK.elim_nhds_subcover (fun z => interior (U i z))
    fun z _ => interior_mem_nhds.2 (hU i z)
  let L := ∏ i : Bool, ∏ z ∈ T i, ∏ l, (a i z l).den
  refine ⟨L, Finset.prod_pos fun i _ => Finset.prod_pos fun z _ => Finset.prod_pos fun l _ =>
    (a i z l).pos, fun i z₀ hz₀ => ?_⟩
  obtain ⟨z₁, hz₁, hz₁'⟩ : ∃ z₁ ∈ T i, z₀ ∈ interior (U i z₁) := by
    simpa using hcov i (mem_closedBall_zero_iff.2 hz₀)
  have hn : ∀ l, ∃ q : ℕ, (L : ℚ) * a i z₁ l = q := fun l => by
    obtain ⟨e, he⟩ : (a i z₁ l).den ∣ L :=
      ((Finset.dvd_prod_of_mem (fun l => (a i z₁ l).den) (Finset.mem_univ l)).trans
        (Finset.dvd_prod_of_mem (fun z => ∏ l, (a i z l).den) hz₁)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ z ∈ T i, ∏ l, (a i z l).den) (Finset.mem_univ i))
    refine ⟨e * (a i z₁ l).num.toNat, ?_⟩
    have hnum : ((a i z₁ l).num.toNat : ℚ) = (a i z₁ l).num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 (hs i z₁ l).2.le)
    rw [he]
    push_cast
    rw [hnum, mul_comm ((a i z₁ l).den : ℚ), mul_assoc, mul_comm ((a i z₁ l).den : ℚ),
      Rat.mul_den_eq_num]
  choose q hq using hn
  refine ⟨interior (U i z₁), fun z => ∏ l, s i z₁ l z ^ q l, isOpen_interior.mem_nhds hz₁',
    continuousOn_finsetProd _ fun l _ => ((hs i z₁ l).1.mono interior_subset).pow _, fun z hz => ?_⟩
  refine ⟨Finset.univ.image fun l => s i z₁ l z,
    fun w => ∑ l ∈ Finset.univ.filter fun l => s i z₁ l z = w, q l, ?_, ?_, fun w => ?_⟩
  · beta_reduce
    rw [← Finset.prod_fiberwise_of_maps_to
      (fun l _ => Finset.mem_image_of_mem (fun l => s i z₁ l z) (Finset.mem_univ l))]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun l hl => by rw [(Finset.mem_filter.1 hl).2]
  · rw [Finset.sum_fiberwise_of_maps_to
      fun l _ => Finset.mem_image_of_mem (fun l => s i z₁ l z) (Finset.mem_univ l)]
    have h : ((∑ l, q l : ℕ) : ℚ) = L := by
      push_cast
      simp only [← hq, ← Finset.mul_sum, hsum i z₁, mul_one]
    exact_mod_cast h
  · change (L : ℚ) * W ((hopfChart i).quotientMap (z, w)) = _
    rw [heq i z₁ z (interior_subset hz) w, Finset.mul_sum]
    simp only [Finset.sum_filter]
    split_ifs with hw
    · push_cast
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp [hq]
    · refine Finset.sum_eq_zero fun l _ => ?_
      rw [if_neg fun h => hw (Finset.mem_image.2 ⟨l, Finset.mem_univ l, h⟩), mul_zero]

/-- The Hopf fibration has no rational section. -/
theorem not_hasRationalSection_hopf : ¬ hopfOrbifold.HasRationalSection := by
  rintro ⟨W, hW⟩
  obtain ⟨L, hL, hloc⟩ := exists_multiple hW
  choose U P hU hP hprod using hloc
  let F : Bool → ℂ → Circle := fun i z => if h : ‖z‖ ≤ 1 then P i z h z else 1
  have hF : ∀ i z, ‖z‖ ≤ 1 → IsFibreProduct W i L z (F i z) := fun i z hz => by
    simp only [F, dif_pos hz]
    exact hprod i z hz z (mem_of_mem_nhds (hU i z hz))
  let clamp : ℂ → ℂ := fun z => z / ((max 1 ‖z‖ : ℝ) : ℂ)
  have hclampc : Continuous clamp := continuous_id.div (by fun_prop) fun z =>
    Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
  have hclamp : ∀ z, ‖clamp z‖ ≤ 1 := fun z => by
    have : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    simp only [clamp, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos this]
    exact (div_le_one this).2 (le_max_right _ _)
  have hlift : ∀ i, ∃ G : C(ℂ, ℝ), ∀ z, Circle.exp (G z) = F i (clamp z) := fun i => by
    have hc : Continuous fun z => F i (clamp z) := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      refine ContinuousAt.congr ((hP i _ (hclamp z)).continuousAt (hU i _ (hclamp z)) |>.comp
        hclampc.continuousAt) ?_
      filter_upwards [hclampc.continuousAt.preimage_mem_nhds (hU i _ (hclamp z))] with y hy
      exact fibreProduct_unique (hprod i _ (hclamp z) _ hy) (hF i _ (hclamp y))
    obtain ⟨e₀, he₀⟩ : ∃ e₀, Circle.exp e₀ = F i (clamp 0) := ⟨_, Circle.exp_arg _⟩
    obtain ⟨G, ⟨-, hG⟩, -⟩ :=
      Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨_, hc⟩ 0 e₀ he₀
    exact ⟨G, fun z => congrFun hG z⟩
  choose G hG using hlift
  have hrel : ∀ t : ℝ,
      Circle.exp (G true ((Circle.exp (-t) : Circle) : ℂ)) =
        Circle.exp (G false (Circle.exp t : ℂ) + L * t) := fun t => by
    have hc : ∀ u : Circle, clamp (u : ℂ) = u := fun u => by
      simp only [clamp, Circle.norm_coe, max_self, Complex.ofReal_one, div_one]
    rw [hG, hc, Circle.exp_add, hG, hc, ← nsmul_eq_mul, Circle.exp_nsmul]
    obtain ⟨A, μ, hA, hAL, hAW⟩ := hF false (Circle.exp t : ℂ) (by simp)
    refine fibreProduct_unique (hF true _ (by simp))
      ⟨A.image (· * Circle.exp t), fun w => μ (w * (Circle.exp t)⁻¹), ?_, ?_, fun w => ?_⟩
    · rw [Finset.prod_image fun a _ b _ h => mul_right_cancel h, hA, ← hAL,
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ => by simp only [mul_inv_cancel_right, mul_pow]
    · rw [Finset.sum_image fun a _ b _ h => mul_right_cancel h, ← hAL]
      exact Finset.sum_congr rfl fun a _ => by simp only [mul_inv_cancel_right]
    · have hne := Circle.coe_ne_zero (Circle.exp (-t))
      rw [param_true_eq (v := (((Circle.exp (-t) : Circle) : ℂ), w)) hne, hopfTransition_apply,
        show direction ((Circle.exp (-t) : Circle) : ℂ) = (Circle.exp t)⁻¹ from Circle.ext (by
          rw [coe_direction hne, Circle.norm_coe, Complex.ofReal_one, div_one, Circle.exp_neg]),
        ← Circle.coe_inv, Circle.exp_neg, inv_inv,
        show spherePoint ((Circle.exp t : ℂ), w * (Circle.exp t)⁻¹) =
          hopfParam false ((Circle.exp t : ℂ), w * (Circle.exp t)⁻¹) from rfl, hAW]
      exact if_congr (by
        rw [Finset.mem_image]
        exact ⟨fun h => ⟨_, h, inv_mul_cancel_right _ _⟩,
          fun ⟨a, ha, h⟩ => by rwa [← h, mul_inv_cancel_right]⟩) rfl rfl
  have hc1 : Continuous fun t : ℝ => G true ((Circle.exp (-t) : Circle) : ℂ) := by fun_prop
  have hc2 : Continuous fun t : ℝ => G false (Circle.exp t : ℂ) + L * t := by fun_prop
  obtain ⟨c, hc⟩ := Circle.exp_eq_exp.1 (hrel 0)
  have heq : (fun t : ℝ => G true ((Circle.exp (-t) : Circle) : ℂ)) =
      fun t => G false (Circle.exp t : ℂ) + L * t + c * (2 * Real.pi) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq hc1 (hc2.add continuous_const) (funext fun t => by
      simp only [Function.comp_apply, hrel t, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one])
      0 hc
  have h0 := congrFun heq 0
  have h1 := congrFun heq (2 * Real.pi)
  simp only [neg_zero, Circle.exp_zero, Circle.exp_neg, Circle.exp_two_pi, inv_one, mul_zero,
    add_zero] at h0 h1
  have : (L : ℝ) * (2 * Real.pi) = 0 := by linarith
  simp [hL.ne', Real.pi_ne_zero] at this

/-- The Euler number of the Hopf fibration is `-1`, and it is not `0`. -/
theorem hasEulerNumber_hopf :
    hopfOrbifold.HasEulerNumber (-1) := by
  refine ⟨⟨hopfSection, {pole true}, fun _ => -1, ?_, fun x hx => ?_, by simp⟩,
    fun h => absurd h not_hasRationalSection_hopf⟩
  · rw [Finset.coe_singleton]
    exact isRationalSectionOff_hopfSection
  · rw [Finset.mem_singleton.1 hx, Finset.coe_singleton]
    exact hasIndexAt_hopfSection

/-- The invariants of the Hopf fibration: the twist `0` everywhere and the Euler number `-1`. -/
def hopfInvariants : SeifertInvariants Sphere2 where
  baseAtlas := hopfOrbifold.baseAtlas
  twist _ := 0
  twist_lt p := by
    obtain ⟨i, hi⟩ := exists_mem_sphereCoord p
    refine ⟨(hopfChart i).toLinearChart, hopfOrbifold.chart_mem_baseAtlas _ ⟨i, rfl⟩, hi, ?_⟩
    rw [LinearChart.orderAt]
    split_ifs
    · exact (hopfChart i).order_pos
    · exact Nat.one_pos
  eulerNumber := -1

/-- The Hopf fibration has these invariants. -/
theorem hasInvariants_hopf : hopfOrbifold.HasInvariants hopfInvariants := by
  refine ⟨rfl, fun p => ?_, hasEulerNumber_hopf⟩
  obtain ⟨i, hi⟩ := exists_mem_sphereCoord p
  refine ⟨_, ⟨i, rfl⟩, hi, ?_⟩
  unfold FibredChart.twistAt
  split_ifs <;> rfl

/-! ### The bound on the twist -/

/-- Over a base with trivial groups, such as a surface, every twist is `0`. -/
theorem twist_eq_zero_of_trivial_groups {X : Type*} [TopologicalSpace X] [T2Space X]
    (I : SeifertInvariants X) (h : ∀ c ∈ I.baseAtlas.charts, Subsingleton c.Γ) (x : X) :
    I.twist x = 0 := by
  obtain ⟨c, hc, -, hlt⟩ := I.twist_lt x
  have := h _ hc
  have h1 : c.order = 1 := by
    haveI : NeZero c.order := ⟨c.order_pos.ne'⟩
    haveI : Subsingleton (baseGroup c.order c.hasMirror) :=
      c.groupEquiv.symm.toEquiv.subsingleton
    have hmem : baseRotation c.order ∈ baseGroup c.order c.hasMirror :=
      Subgroup.subset_closure (by cases c.hasMirror <;> simp)
    have h2 : baseRotation c.order = 1 :=
      congrArg Subtype.val (Subsingleton.elim (⟨_, hmem⟩ : baseGroup c.order c.hasMirror) 1)
    have h3 : (root c.order : ℂ) = 1 := by
      have h4 : (baseRotation c.order) 1 = 1 := by rw [h2]; rfl
      simpa [baseRotation, root] using h4
    exact (isPrimitiveRoot_root c.order).unique (h3.symm ▸ IsPrimitiveRoot.one)
  rw [LinearChart.orderAt, h1, ite_self] at hlt
  omega

/-! ### The trivial fibration of the plane -/

/-- The real plane as the complex line. -/
noncomputable def flatEquiv : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- The chart of the whole plane with a group acting trivially. -/
noncomputable def flatChart (Γ : Type) [CommGroup Γ] [Finite Γ] : Chart 2 ℂ :=
  letI : MulAction Γ (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  { domain := ⊤
    Γ := Γ
    cover := ⊤
    continuousConstSMul := ⟨fun _ => continuous_id⟩
    φ :=
      { toFun := fun x => Quotient.mk _ ⟨flatEquiv x.1, trivial⟩
        invFun := Quotient.lift (fun y => ⟨flatEquiv.symm y.1, trivial⟩) (by
          rintro a b ⟨g, rfl⟩
          rfl)
        left_inv := fun x => Subtype.ext (flatEquiv.symm_apply_apply x.1)
        right_inv := fun q => by
          induction q using Quotient.ind with
          | _ y => exact congrArg _ (Subtype.ext (flatEquiv.apply_symm_apply y.1))
        continuous_toFun := continuous_quotient_mk'.comp
          ((flatEquiv.continuous.comp continuous_subtype_val).subtype_mk _)
        continuous_invFun := Continuous.quotient_lift
          ((flatEquiv.symm.continuous.comp continuous_subtype_val).subtype_mk _) _ } }

/-- The identity of this chart. -/
noncomputable def flatRefl (Γ : Type) [CommGroup Γ] [Finite Γ] :
    (flatChart Γ).Transition (flatChart Γ) where
  f := MonoidHom.id _
  injective_f := Function.injective_id
  lift := id
  isEmbedding_lift := Topology.IsEmbedding.id
  map_smul _ _ := rfl
  proj_lift _ := rfl

/-- The atlas of this one chart. -/
noncomputable def flatAtlas (Γ : Type) [CommGroup Γ] [Finite Γ] : Atlas 2 ℂ where
  charts := {flatChart Γ}
  exists_mem_domain _ := ⟨_, rfl, trivial⟩
  exists_domain_eq_inf := by
    rintro c rfl d rfl
    exact ⟨_, rfl, (inf_idem _).symm⟩
  transition c hc d hd _ :=
    Quotient.mk _ ((show c = flatChart Γ from hc).symm ▸ (show d = flatChart Γ from hd).symm ▸
      flatRefl Γ)
  cocycle := by
    rintro c rfl d rfl e rfl _ _ s t r hs ht hr
    obtain ⟨a, ha₁, ha₂⟩ := Chart.Transition.Rel.symm (Quotient.exact hs)
    obtain ⟨b, hb₁, hb₂⟩ := Chart.Transition.Rel.symm (Quotient.exact ht)
    obtain ⟨d, hd₁, hd₂⟩ := Chart.Transition.Rel.symm (Quotient.exact hr)
    refine ⟨1, fun x => ?_, fun g => ?_⟩
    · rw [hb₁, ha₁, hd₁]
      rfl
    · rw [hb₂, ha₂, hd₂, one_mul, inv_one, mul_one]
      have hcomm : ∀ x y : (flatChart Γ).Γ, x * y = y * x := fun x y => mul_comm (G := Γ) x y
      simp [flatRefl, hcomm _ (g : (flatChart Γ).Γ), mul_assoc]

theorem flatBaseGroup : baseGroup 1 false = ⊥ := by
  rw [baseGroup, if_neg (by simp), Subgroup.closure_eq_bot_iff, Set.singleton_subset_singleton]
  exact Homeomorph.ext fun z => by simp [baseRotation]

theorem flatTotalGroup (k : ℕ) : totalGroup 1 k false = ⊥ := by
  rw [totalGroup, if_neg (by simp), Subgroup.closure_eq_bot_iff, Set.singleton_subset_singleton]
  exact Homeomorph.ext fun v => by simp [totalRotation, baseRotation]

/-- The linear chart of the plane. -/
noncomputable def flatLinearChart : LinearChart ℂ where
  chart := flatChart Unit
  order := 1
  order_pos := Nat.one_pos
  hasMirror := false
  coord :=
    { toFun := fun y => flatEquiv.symm y.1
      invFun := fun z => ⟨flatEquiv z, trivial⟩
      left_inv := fun y => Subtype.ext (flatEquiv.apply_symm_apply y.1)
      right_inv := fun z => flatEquiv.symm_apply_apply z
      continuous_toFun := flatEquiv.symm.continuous.comp continuous_subtype_val
      continuous_invFun := flatEquiv.continuous.subtype_mk _ }
  groupEquiv :=
    haveI : Subsingleton (baseGroup 1 false) := by rw [flatBaseGroup]; infer_instance
    { toFun := fun _ => 1
      invFun := fun _ => (1 : Unit)
      left_inv := fun _ => rfl
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => (one_mul 1).symm }
  coord_smul _ _ := rfl

/-- The fibred chart of the trivial fibration. -/
noncomputable def flatFibredChart : FibredChart (⟨Prod.fst, continuous_fst⟩ : C(ℂ × Circle, ℂ)) where
  toLinearChart := flatLinearChart
  twist := 0
  twist_lt := Nat.one_pos
  quotientMap := id
  continuous_quotientMap := continuous_id
  isOpenMap_quotientMap := IsOpenMap.id
  range_quotientMap := by
    ext v
    simp only [range_id, mem_univ, true_iff, mem_preimage]
    exact trivial
  quotientMap_eq_iff v w := by
    simp only [flatLinearChart, flatTotalGroup, Subgroup.mem_bot, exists_eq_left, id_eq]
    rfl
  map_quotientMap v := (flatEquiv.symm_apply_apply v.1).symm

/-- The trivial fibration `ℂ × S¹ → ℂ`. -/
noncomputable abbrev flatOrbifold : SeifertFiberedOrbifold (ℂ × Circle) ℂ where
  t2Space := inferInstance
  proj := ⟨Prod.fst, continuous_fst⟩
  baseAtlas := flatAtlas Unit
  charts := {flatFibredChart}
  chart_mem_baseAtlas := by
    rintro _ rfl
    rfl
  exists_mem_domain _ := ⟨_, rfl, trivial⟩
  oriented := by
    rintro _ rfl _ rfl v w h
    obtain rfl : v = w := h
    refine ⟨(Homeomorph.refl _).toOpenPartialHomeomorph, trivial, rfl, fun _ _ => rfl,
      1, .inl rfl, 1, one_pos, fun s hs => ⟨fun _ => trivial, ?_⟩, fun t => t, rfl,
      continuousOn_id, fun x _ y _ hxy => by simpa using hxy, fun t _ => ⟨trivial, rfl⟩⟩
    refine ⟨fun t => t, fun _ => s, continuous_id, fun _ => hs.1, fun t => ?_, fun t => by simp⟩
    exact add_sub_cancel_left _ _

/-- The constant section of the trivial fibration. -/
noncomputable def flatSection (v : ℂ × Circle) : ℚ :=
  if (1 : Circle) = v.2 then 1 else 0

/-- The trivial fibration `ℝ² × S¹ → ℝ²` has a rational section. -/
theorem exists_hasRationalSection :
    ∃ S : SeifertFiberedOrbifold (ℂ × Circle) ℂ, S.HasRationalSection := by
  refine ⟨flatOrbifold, flatSection, Set.finite_empty, ?_⟩
  rintro _ rfl z₀ -
  exact ⟨univ, 1, fun _ _ => 1, fun _ => 1, univ_mem, fun _ => ⟨continuousOn_const, one_pos⟩,
    by simp, fun z _ w => by rw [Fin.sum_univ_one]; rfl⟩

/-- A linear chart with trivial group is that of an ordinary point: its order is one. -/
theorem order_eq_one_of_subsingleton :
    ∀ c : LinearChart ℂ, Subsingleton c.chart.Γ → c.order = 1 := by
  intro c hc
  haveI : NeZero c.order := ⟨c.order_pos.ne'⟩
  haveI : Subsingleton (baseGroup c.order c.hasMirror) :=
    c.groupEquiv.symm.toEquiv.subsingleton
  have hmem : baseRotation c.order ∈ baseGroup c.order c.hasMirror :=
    Subgroup.subset_closure (by cases c.hasMirror <;> simp)
  have h2 : baseRotation c.order = 1 :=
    congrArg Subtype.val (Subsingleton.elim (⟨_, hmem⟩ : baseGroup c.order c.hasMirror) 1)
  have h3 : (root c.order : ℂ) = 1 := by
    have h4 : (baseRotation c.order) 1 = 1 := by rw [h2]; rfl
    simpa [baseRotation, root] using h4
  exact (isPrimitiveRoot_root c.order).unique (h3.symm ▸ IsPrimitiveRoot.one)

/-- The projection of a linear chart is invariant under the rotation of its order. -/
theorem point_baseRotation :
    ∀ (c : LinearChart ℂ) (z : ℂ), c.point (baseRotation c.order z) = c.point z := by
  intro c z
  have hmem : baseRotation c.order ∈ baseGroup c.order c.hasMirror :=
    Subgroup.subset_closure (by cases c.hasMirror <;> simp)
  obtain ⟨γ, hγ⟩ := c.groupEquiv.surjective ⟨_, hmem⟩
  have h := c.coord_smul γ (c.coord.symm z)
  rw [hγ, c.coord.apply_symm_apply] at h
  unfold LinearChart.point
  rw [← h, Homeomorph.symm_apply_apply, proj_smul]

/-- A fibred chart over an ordinary point has twist zero. -/
theorem twist_eq_zero_of_subsingleton :
    ∀ c : FibredChart (⟨Prod.fst, continuous_fst⟩ : C(ℂ × Circle, ℂ)),
      Subsingleton c.chart.Γ → c.twist = 0 := by
  intro c hc
  have h := c.twist_lt
  rw [order_eq_one_of_subsingleton c.toLinearChart hc] at h
  omega

/-- The charts of the fibration are those of the base orbifold: over one domain the groups have
one order. -/
theorem card_eq_of_domain_eq :
    ∀ (S : SeifertFiberedOrbifold (ℂ × Circle) ℂ), ∀ c ∈ S.charts, ∀ d ∈ S.baseAtlas.charts,
      c.chart.domain = d.domain → Nat.card c.chart.Γ = Nat.card d.Γ :=
  fun S c hc d hd h => atlas_card_eq_of_domain_eq S.baseAtlas (S.chart_mem_baseAtlas c hc) hd h

/-- A section whose singular set is the whole base has no index. -/
theorem not_hasIndexAt_univ :
    ∀ (S : SeifertFiberedOrbifold (ℂ × Circle) ℂ) (W : ℂ × Circle → ℚ) (x : ℂ) (q : ℚ),
      ¬ S.HasIndexAt W Set.univ x q := by
  rintro S W x q ⟨c, -, z₀, r, L, d, -, hr, -, hF, -⟩
  refine hF (z₀ + r) ?_ ?_ (mem_univ _)
  · simpa using hr.ne'
  · simp [abs_of_pos hr]

/-- A rational section charges some point of every fibre. -/
theorem exists_ne_zero_of_isRationalSection :
    ∀ (S : SeifertFiberedOrbifold (ℂ × Circle) ℂ) (W : ℂ × Circle → ℚ),
      S.IsRationalSectionOff W ∅ → ∀ x : ℂ, ∃ y, S.proj y = x ∧ W y ≠ 0 := by
  intro S W hW x
  obtain ⟨c, hc, hx⟩ := S.exists_mem_domain x
  have hx' : x ∈ range c.chart.proj := by rw [range_proj]; exact hx
  obtain ⟨p, hp⟩ := hx'
  obtain ⟨U, m, s, a, hU, hs, hsum, hval⟩ := hW.2 c hc (c.coord p) (notMem_empty _)
  obtain ⟨i₀, -⟩ : ∃ i : Fin m, True := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hsum
    · exact ⟨⟨0, hm⟩, trivial⟩
  refine ⟨c.quotientMap (c.coord p, s i₀ (c.coord p)),
    by rw [c.map_quotientMap, Homeomorph.symm_apply_apply, hp], ?_⟩
  rw [hval _ (mem_of_mem_nhds hU)]
  refine (Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩).ne'
  · split_ifs
    exacts [(hs i).2.le, le_rfl]
  · rw [if_pos rfl]
    exact (hs i₀).2

/-- The Euler number is an obstruction: it vanishes when there is a rational section. -/
theorem eulerNumber_eq_zero_of_section :
    ∀ (S : SeifertFiberedOrbifold (ℂ × Circle) ℂ) (e : ℚ),
      S.HasRationalSection → S.HasEulerNumber e → e = 0 :=
  fun _ _ hS he => he.2 hS

/-- The invariants of a fibration have its base. -/
theorem base_eq_of_hasInvariants :
    ∀ (S : SeifertFiberedOrbifold (ℂ × Circle) ℂ) (I : SeifertInvariants ℂ),
      S.HasInvariants I → I.base = S.base :=
  fun _ _ h => h.1

end

end SeifertInvariantsSanity
