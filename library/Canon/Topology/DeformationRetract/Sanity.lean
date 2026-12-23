/-
Tests for deformation retracts.
-/
import Canon.Topology.DeformationRetract
import Canon.Manifold3.Handlebody
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Topology.Broom
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for `Topology.IsDeformationRetract`

* Properties: the textbook form with an explicit homotopy, retractions, the inclusion as a
  homotopy equivalence, closedness in Hausdorff spaces, invariance under homeomorphisms,
  transitivity.
* Examples: a vector space onto its origin, and the standard handlebody of genus one, a solid
  torus, onto its core circle.
* Non-examples: two points of the line, a point of a discrete pair, a point of the circle, a
  point of the solid torus, and a half-open interval of the line, onto which the line deformation
  retracts in the weak sense only.
* The strong form against a retraction homotopic to the identity: the broom, the cone over a
  convergent sequence, deformation retracts onto its apex and not onto the foot of its limit
  segment, although the constant map at that foot is a retraction homotopic to the identity.
-/

namespace Topology

open scoped unitInterval

section Properties

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The textbook form of the definition: a map `F : [0, 1] × X → X` that starts at the identity,
ends in `A`, and does not move the points of `A`. -/
theorem isDeformationRetract_iff_exists_homotopy (A : Set X) :
    IsDeformationRetract A ↔ ∃ F : C(I × X, X),
      (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) ∈ A) ∧ ∀ t, ∀ a ∈ A, F (t, a) = a := by
  constructor
  · rintro ⟨r, hr, ⟨H⟩⟩
    refine ⟨H.toContinuousMap, fun x => H.apply_zero x, fun x => ?_, fun t a ha => H.eq_fst t ha⟩
    have : H (1, x) = r x := H.apply_one x
    exact this ▸ hr x
  · rintro ⟨F, h0, h1, hA⟩
    refine ⟨⟨fun x => F (1, x), by fun_prop⟩, h1, ⟨?_⟩⟩
    exact
      { toContinuousMap := F
        map_zero_left := h0
        map_one_left := fun x => rfl
        prop' := fun t a ha => hA t a ha }

/-- A deformation retract is a retract: some continuous map of the space into `A` fixes every
point of `A`. -/
theorem IsDeformationRetract.exists_retraction {A : Set X} (h : IsDeformationRetract A) :
    ∃ r : C(X, X), Set.range r = A ∧ ∀ a ∈ A, r a = a := by
  obtain ⟨r, hr, ⟨H⟩⟩ := h
  have hfix : ∀ a ∈ A, r a = a := fun a ha => (H.fst_eq_snd ha).symm
  refine ⟨r, Set.Subset.antisymm (Set.range_subset_iff.mpr hr) fun a ha => ⟨a, hfix a ha⟩, hfix⟩

/-- The inclusion of a deformation retract is a homotopy equivalence. -/
theorem IsDeformationRetract.nonempty_homotopyEquiv {A : Set X} (h : IsDeformationRetract A) :
    ∃ e : ContinuousMap.HomotopyEquiv A X, ∀ a : A, e a = a := by
  obtain ⟨r, hr, ⟨H⟩⟩ := h
  refine ⟨
    { toFun := ⟨Subtype.val, continuous_subtype_val⟩
      invFun := ⟨fun x => ⟨r x, hr x⟩, by fun_prop⟩
      left_inv := ?_
      right_inv := ?_ }, fun a => rfl⟩
  · have : (ContinuousMap.comp ⟨fun x => (⟨r x, hr x⟩ : A), by fun_prop⟩
        ⟨Subtype.val, continuous_subtype_val⟩) = ContinuousMap.id A := by
      ext a
      exact (H.fst_eq_snd a.2).symm
    rw [this]
  · have : (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
        ⟨fun x => (⟨r x, hr x⟩ : A), by fun_prop⟩) = r := by
      ext x
      rfl
    rw [this]
    exact ⟨H.toHomotopy.symm⟩

/-- A nonempty space does not deformation retract onto the empty set. -/
theorem not_isDeformationRetract_empty [Nonempty X] : ¬ IsDeformationRetract (∅ : Set X) := by
  rintro ⟨r, hr, -⟩
  exact hr (Classical.arbitrary X)

/-- A deformation retract of a Hausdorff space is closed. -/
theorem IsDeformationRetract.isClosed [T2Space X] {A : Set X} (h : IsDeformationRetract A) :
    IsClosed A := by
  obtain ⟨r, hr, ⟨H⟩⟩ := h
  have : A = {x | r x = x} := by
    ext x
    constructor
    · intro hx
      exact (H.fst_eq_snd hx).symm
    · intro hx
      have := hr x
      rw [Set.mem_ofPred_eq.mp hx] at this
      exact this
  rw [this]
  exact isClosed_eq r.continuous continuous_id

/-- Deformation retracts are carried to deformation retracts by homeomorphisms. -/
theorem IsDeformationRetract.image_homeomorph {A : Set X} (h : IsDeformationRetract A)
    (e : X ≃ₜ Y) : IsDeformationRetract (e '' A) := by
  rw [isDeformationRetract_iff_exists_homotopy] at h ⊢
  obtain ⟨F, h0, h1, hA⟩ := h
  refine ⟨⟨fun p => e (F (p.1, e.symm p.2)), by fun_prop⟩, fun y => ?_, fun y => ?_, ?_⟩
  · simp [h0]
  · exact ⟨_, h1 (e.symm y), rfl⟩
  · rintro t _ ⟨a, ha, rfl⟩
    simp [hA t a ha]

/-- Every point of the space is joined by a path to a point of a deformation retract. -/
theorem IsDeformationRetract.exists_joined {A : Set X} (h : IsDeformationRetract A) (x : X) :
    ∃ a ∈ A, Joined x a := by
  rw [isDeformationRetract_iff_exists_homotopy] at h
  obtain ⟨F, h0, h1, -⟩ := h
  refine ⟨F (1, x), h1 x, ⟨⟨⟨fun t => F (t, x), by fun_prop⟩, h0 x, rfl⟩⟩⟩

/-- Deformation retracts are transitive. -/
theorem IsDeformationRetract.trans {A B : Set X} (hB : IsDeformationRetract B)
    (hA : IsDeformationRetract (Subtype.val ⁻¹' A : Set B)) (hAB : A ⊆ B) :
    IsDeformationRetract A := by
  obtain ⟨r, hr, ⟨H⟩⟩ := hB
  obtain ⟨s, hs, ⟨K⟩⟩ := hA
  let r' : C(X, B) := ⟨fun x => ⟨r x, hr x⟩, by fun_prop⟩
  let ι : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨(ι.comp s).comp r', fun x => hs (r' x), ⟨?_⟩⟩
  have H' : ContinuousMap.HomotopyRel (ContinuousMap.id X) r A :=
    { toHomotopy := H.toHomotopy
      prop' := fun t a ha => H.prop t a (hAB ha) }
  have K' : ContinuousMap.HomotopyRel r ((ι.comp s).comp r') A :=
    { toContinuousMap := ⟨fun p => ι (K (p.1, r' p.2)), by fun_prop⟩
      map_zero_left := fun x => by simp [ι, r']
      map_one_left := fun x => by simp [ι, r']
      prop' := fun t a ha => by
        have hfix : r a = a := (H.fst_eq_snd (hAB ha)).symm
        have hmem : r' a ∈ (Subtype.val ⁻¹' A : Set B) := by
          show r a ∈ A
          rw [hfix]
          exact ha
        have := K.eq_fst t hmem
        show ι (K (t, r' a)) = r a
        rw [this]
        rfl }
  exact H'.trans K'

end Properties

section Examples

variable {X : Type*} [TopologicalSpace X]

/-- Every space deformation retracts onto itself. -/
theorem isDeformationRetract_univ : IsDeformationRetract (Set.univ : Set X) :=
  ⟨ContinuousMap.id X, fun _ => Set.mem_univ _, ContinuousMap.HomotopicRel.refl _⟩

/-- A real topological vector space deformation retracts onto its origin, along the straight
lines through the origin. -/
theorem isDeformationRetract_singleton_zero (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] : IsDeformationRetract ({0} : Set E) := by
  refine ⟨ContinuousMap.const E 0, fun _ => rfl, ⟨?_⟩⟩
  exact
    { toContinuousMap := ⟨fun p : I × E => (1 - (p.1 : ℝ)) • p.2, by fun_prop⟩
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp
      prop' := fun t a ha => by
        rw [Set.mem_singleton_iff.mp ha]
        simp }

/-- The core circle of the standard handlebody of genus one: the circle of radius `1` about the
hole, at the height `1 / 2`. -/
def coreCircle : Set (Manifold3.handlebody 1) :=
  {p | ‖p.1.1‖ = 1 ∧ p.1.2 = 1 / 2}

/-- The points `(z, s)` of the standard handlebody of genus one are those with
`1 / 4 ≤ ‖z‖ ≤ 2` and `0 ≤ s ≤ 1`. -/
theorem norm_pos_of_mem_handlebody_one {p : ℂ × ℝ} (hp : p ∈ Manifold3.handlebody 1) :
    1 / 4 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have := h2 0 Nat.zero_lt_one
  simp only [Nat.cast_zero, sub_zero] at this
  norm_num at h1
  exact ⟨this, h1, h3, h4⟩

/-- The standard handlebody of genus one, a solid torus, deformation retracts onto its core
circle: every point moves radially to the circle of radius `1` and vertically to the height
`1 / 2`. -/
theorem isDeformationRetract_coreCircle : IsDeformationRetract coreCircle := by
  have hmem : ∀ (t : I) (p : Manifold3.handlebody 1),
      ((((1 - (t : ℝ)) + t / ‖p.1.1‖ : ℝ) : ℂ) * p.1.1, (1 - (t : ℝ)) * p.1.2 + t / 2) ∈
        Manifold3.handlebody 1 := by
    intro t p
    obtain ⟨h1, h2, h3, h4⟩ := norm_pos_of_mem_handlebody_one p.2
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hpos : 0 < ‖p.1.1‖ := by linarith
    have hc : 0 ≤ (1 - (t : ℝ)) + t / ‖p.1.1‖ := by positivity
    have hnorm : ‖((((1 - (t : ℝ)) + t / ‖p.1.1‖ : ℝ) : ℂ) * p.1.1)‖ =
        (1 - (t : ℝ)) * ‖p.1.1‖ + t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
      field_simp
    refine ⟨⟨?_, fun k hk => ?_⟩, ?_, ?_⟩
    · rw [hnorm]
      norm_num
      nlinarith
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.cast_zero, sub_zero]
      rw [hnorm]
      nlinarith
    · have : 0 ≤ (1 - (t : ℝ)) * p.1.2 := by nlinarith
      simp only
      linarith
    · simp only
      nlinarith
  have hnz : ∀ q : I × Manifold3.handlebody 1, ‖q.2.1.1‖ ≠ 0 := fun q =>
    (lt_of_lt_of_le (by norm_num) (norm_pos_of_mem_handlebody_one q.2.2).1).ne'
  have hcont : Continuous fun q : I × Manifold3.handlebody 1 =>
      ((((1 - (q.1 : ℝ)) + q.1 / ‖q.2.1.1‖ : ℝ) : ℂ) * q.2.1.1,
        (1 - (q.1 : ℝ)) * q.2.1.2 + q.1 / 2) := by
    refine Continuous.prodMk ?_ (by fun_prop)
    refine Continuous.mul (Complex.continuous_ofReal.comp ?_) (by fun_prop)
    exact Continuous.add (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) hnz)
  rw [isDeformationRetract_iff_exists_homotopy]
  refine ⟨⟨fun q => ⟨_, hmem q.1 q.2⟩, hcont.subtype_mk _⟩, fun p => ?_, fun p => ?_, ?_⟩
  · apply Subtype.ext
    simp
  · obtain ⟨h1, -⟩ := norm_pos_of_mem_handlebody_one p.2
    have hpos : 0 < ‖p.1.1‖ := by linarith
    refine ⟨?_, ?_⟩
    · show ‖((((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) / ‖p.1.1‖ : ℝ) : ℂ) * p.1.1)‖ = 1
      rw [norm_mul, Complex.norm_real, Set.Icc.coe_one, sub_self, zero_add, one_div, norm_inv,
        norm_norm, inv_mul_cancel₀ hpos.ne']
    · show (1 - ((1 : I) : ℝ)) * p.1.2 + ((1 : I) : ℝ) / 2 = 1 / 2
      rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add]
  · rintro t a ⟨ha1, ha2⟩
    apply Subtype.ext
    show ((((1 - (t : ℝ)) + t / ‖a.1.1‖ : ℝ) : ℂ) * a.1.1, (1 - (t : ℝ)) * a.1.2 + t / 2) = a.1
    refine Prod.ext ?_ ?_
    · show (((1 - (t : ℝ)) + t / ‖a.1.1‖ : ℝ) : ℂ) * a.1.1 = a.1.1
      rw [ha1, div_one, sub_add_cancel, Complex.ofReal_one, one_mul]
    · show (1 - (t : ℝ)) * a.1.2 + t / 2 = a.1.2
      rw [ha2]
      ring

end Examples

section NonExamples

/-- The real line does not deformation retract onto the two points `0` and `1`: a retraction
would take the value `1 / 2` somewhere between them. -/
theorem not_isDeformationRetract_pair : ¬ IsDeformationRetract ({0, 1} : Set ℝ) := by
  intro h
  obtain ⟨r, hr, hfix⟩ := h.exists_retraction
  have h0 : r 0 = 0 := hfix 0 (by simp)
  have h1 : r 1 = 1 := hfix 1 (by simp)
  have hivt := intermediate_value_Icc (zero_le_one' ℝ) r.continuous.continuousOn
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (r 0) (r 1) := by
    rw [h0, h1]
    constructor <;> norm_num
  obtain ⟨x, -, hx⟩ := hivt hmem
  have : r x ∈ ({0, 1} : Set ℝ) := hr ▸ Set.mem_range_self x
  rw [hx] at this
  rcases this with h | h
  · norm_num at h
  · have : (1 / 2 : ℝ) = 1 := h
    norm_num at this

/-- A discrete space with two points does not deformation retract onto one of them: the other
point cannot move. -/
theorem not_isDeformationRetract_singleton_bool : ¬ IsDeformationRetract ({true} : Set Bool) := by
  intro h
  obtain ⟨a, ha, ⟨γ⟩⟩ := h.exists_joined false
  have hconst := isPreconnected_univ.constant (f := γ) γ.continuous.continuousOn
    (Set.mem_univ 0) (Set.mem_univ 1)
  rw [γ.source, γ.target, Set.mem_singleton_iff.mp ha] at hconst
  exact Bool.false_ne_true hconst

/-- The circle does not deformation retract onto a point. -/
theorem not_isDeformationRetract_singleton_circle (z : Circle) :
    ¬ IsDeformationRetract ({z} : Set Circle) := by
  rintro ⟨r, hr, H⟩
  have hrz : r = ContinuousMap.const Circle z := by
    ext x
    exact congrArg _ (Set.mem_singleton_iff.mp (hr x))
  rw [hrz] at H
  exact Circle.not_nullhomotopic_id ⟨z, H.homotopic⟩

/-- The standard handlebody of genus one does not deformation retract onto a point: its core
circle is not null-homotopic in it. -/
theorem not_isDeformationRetract_singleton_handlebody (p : Manifold3.handlebody 1) :
    ¬ IsDeformationRetract ({p} : Set (Manifold3.handlebody 1)) := by
  rintro ⟨r, hr, H⟩
  have hrp : r = ContinuousMap.const _ p := by
    ext1 x
    exact Set.mem_singleton_iff.mp (hr x)
  rw [hrp] at H
  -- the core circle and the radial projection onto the circle
  let γ : C(Circle, Manifold3.handlebody 1) :=
    ⟨fun w => ⟨((w : ℂ), 1 / 2), by
      refine ⟨⟨?_, fun k hk => ?_⟩, by norm_num, by norm_num⟩
      · simp only [Circle.norm_coe]
        norm_num
      · have hk0 : k = 0 := by omega
        subst hk0
        simp only [Nat.cast_zero, sub_zero, Circle.norm_coe]
        norm_num⟩, by fun_prop⟩
  let ρ : C(Manifold3.handlebody 1, Circle) :=
    Circle.ofNonzero.comp ⟨fun q => ⟨q.1.1, by
      have := (norm_pos_of_mem_handlebody_one q.2).1
      intro h0
      rw [h0, norm_zero] at this
      norm_num at this⟩, by fun_prop⟩
  have hid : ∀ w, ρ (γ w) = w := fun w => Circle.ofNonzero_toNonzero w
  refine Circle.not_nullhomotopic_of_comp_eq_id γ ρ hid ?_
  have hγ : γ = (ContinuousMap.id _).comp γ := rfl
  rw [hγ]
  exact ⟨p, (H.homotopic.comp (ContinuousMap.Homotopic.refl γ))⟩

/-- The strong form against the weak one.  The half-open interval `[0, 1)` is not a deformation
retract of the real line, as it is not closed.  But the line deformation retracts onto it in the
weak sense: the homotopy `F (t, x) = (1 - t) x + t c(x) / 2`, where `c` clamps the line to
`[0, 1]`, starts at the identity, ends in `[0, 1)` and takes `[0, 1)` into itself at every time,
moving its points. -/
theorem not_isDeformationRetract_Ico :
    ¬ IsDeformationRetract (Set.Ico (0 : ℝ) 1) ∧
      ∃ F : C(I × ℝ, ℝ), (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) ∈ Set.Ico (0 : ℝ) 1) ∧
        (∀ t, ∀ a ∈ Set.Ico (0 : ℝ) 1, F (t, a) ∈ Set.Ico (0 : ℝ) 1) ∧
        F (1, 1 / 2) ≠ 1 / 2 := by
  constructor
  · intro h
    have hc : IsClosed (Set.Ico (0 : ℝ) 1) := h.isClosed
    have h1 : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by
      rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨zero_le_one, le_rfl⟩
    rw [hc.closure_eq] at h1
    exact lt_irrefl 1 h1.2
  · refine ⟨⟨fun p : I × ℝ => (1 - (p.1 : ℝ)) * p.2 + (p.1 : ℝ) * (max 0 (min p.2 1) / 2),
      by fun_prop⟩, fun x => by simp, fun x => ?_, fun t a ha => ?_, ?_⟩
    · have h0 : (0 : ℝ) ≤ max 0 (min x 1) := le_max_left _ _
      have h1 : max 0 (min x 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      have e : (((1 : I) : ℝ)) = 1 := rfl
      simp only [ContinuousMap.coe_mk, e, sub_self, zero_mul, zero_add, one_mul]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨ha0, ha1⟩ := ha
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hm : max 0 (min a 1) = a := by
        rw [min_eq_left ha1.le, max_eq_right ha0]
      simp only [ContinuousMap.coe_mk, hm]
      constructor
      · have : 0 ≤ (1 - (t : ℝ)) * a := mul_nonneg (by linarith) ha0
        have : 0 ≤ (t : ℝ) * (a / 2) := mul_nonneg ht0 (by linarith)
        linarith
      · nlinarith
    · have e : (((1 : I) : ℝ)) = 1 := rfl
      have hm : max (0 : ℝ) (min (1 / 2) 1) = 1 / 2 := by
        rw [min_eq_left (by norm_num), max_eq_right (by norm_num)]
      simp only [ContinuousMap.coe_mk, e, sub_self, zero_mul, zero_add, one_mul, hm]
      norm_num

end NonExamples

section StrongVersusWeak

/-- The broom as a space: the union of the segments that join the apex `(0, 1)` of the plane to
the points `(0, 0)` and `(1 / (n + 1), 0)` of the horizontal axis, with the topology of the
plane. -/
abbrev Broom : Type :=
  {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1 ∧ (q.1 = 0 ∨ ∃ n : ℕ, q.1 = (1 - q.2) / (n + 1))}

/-- The broom deformation retracts onto its apex `(0, 1)`, along its segments. -/
theorem isDeformationRetract_broom_apex (p : Broom) (hp : (p : ℝ × ℝ) = (0, 1)) :
    IsDeformationRetract ({p} : Set Broom) := by
  refine ⟨ContinuousMap.const _ p, fun _ => rfl, ⟨?_⟩⟩
  exact
    { toContinuousMap :=
        ⟨fun z => ⟨(z.1 : ℝ) • ((0 : ℝ), (1 : ℝ)) + (1 - (z.1 : ℝ)) • (z.2 : ℝ × ℝ),
            starConvex_broom z.2.2 z.1.2.1 (sub_nonneg.2 z.1.2.2) (add_sub_cancel _ _)⟩,
          by fun_prop⟩
      map_zero_left := fun x => Subtype.ext (by simp)
      map_one_left := fun x => Subtype.ext (by simp [hp])
      prop' := fun t a ha => by
        rw [Set.mem_singleton_iff.mp ha]
        refine Subtype.ext ?_
        simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply, hp]
        ext <;> simp }

/-- The strong form, which this definition takes, against the form that asks only for a
retraction homotopic to the identity.  The foot `(0, 0)` of the limit segment of the broom is a
deformation retract of it in that sense: the constant map at the foot is a retraction onto it and
is homotopic to the identity.  But the broom does not deformation retract onto the foot: the feet
of the other segments come arbitrarily near and cannot reach it without leaving a small
neighbourhood, in which a fixed foot would keep them. -/
theorem not_isDeformationRetract_broom_foot (p : Broom) (hp : (p : ℝ × ℝ) = (0, 0)) :
    (∃ r : C(Broom, Broom),
        (∀ x, r x ∈ ({p} : Set Broom)) ∧ r p = p ∧ (ContinuousMap.id Broom).Homotopic r) ∧
      ¬ IsDeformationRetract ({p} : Set Broom) := by
  refine ⟨⟨ContinuousMap.const _ p, fun _ => rfl, rfl, id_homotopic_const_broom p⟩, ?_⟩
  rintro ⟨r, hr, H⟩
  have hrp : r = ContinuousMap.const _ p := by
    ext1 x
    exact Set.mem_singleton_iff.mp (hr x)
  rw [hrp] at H
  exact not_homotopicRel_const_broom p hp H

end StrongVersusWeak

end Topology
