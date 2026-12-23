import Canon.Published2.Flow.Flowout
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests of flowouts and flow boxes

The flowout starts at the set, moves with the flow and covers the orbits of the points of the set.
It is injective if no orbit comes back to the set: this holds for a translation, and it fails for a
rotation of the circle. If a vector field generates the flow, the flowout carries the unit field of
the line to it.

A set is a flow box exactly if the flow raises a function on it at unit rate between `-s` and `s`,
with the cross-section as the zero set. No flow box contains a rest point.
-/

namespace Published2.Flow.FlowoutSanity

open Set Topology Function

section Flowout

variable {M : Type*} [TopologicalSpace M] (φ : Flow ℝ M) (S : Set M)

/-- At the time `0` every point of the set is at its place. -/
theorem flowout_zero (y : S) : flowout φ S (y, 0) = y :=
  φ.map_zero_apply y

/-- The flow moves the flowout by a translation of the times. -/
theorem flow_flowout (y : S) (s t : ℝ) : φ s (flowout φ S (y, t)) = flowout φ S (y, s + t) :=
  (φ.map_add s t y).symm

/-- The flowout is continuous. -/
theorem continuous_flowout : Continuous (flowout φ S) :=
  φ.continuous continuous_snd (continuous_subtype_val.comp continuous_fst)

/-- The flowout covers the union of the orbits of the points of the set. -/
theorem range_flowout : range (flowout φ S) = ⋃ y ∈ S, φ.orbit y := by
  ext x
  simp [flowout, Flow.mem_orbit_iff]

/-- The flowout is injective if and only if the orbits of the points of the set never come back to
the set. -/
theorem injective_flowout_iff :
    Injective (flowout φ S) ↔ ∀ y ∈ S, ∀ t, φ t y ∈ S → t = 0 := by
  constructor
  · intro h y hy t ht
    exact congrArg Prod.snd (@h (⟨y, hy⟩, t) (⟨φ t y, ht⟩, 0) (φ.map_zero_apply _).symm)
  · rintro h ⟨y, s⟩ ⟨z, t⟩ (hyz : φ s y = φ t z)
    have hz : φ (-t + s) y = z := by
      rw [φ.map_add, hyz, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
    have hst := h y y.2 _ (hz ▸ z.2)
    rw [hst, φ.map_zero_apply] at hz
    rw [Prod.mk.injEq]
    exact ⟨Subtype.ext hz, by linarith⟩

end Flowout

/-- The translation of the second factor of `X × ℝ`. -/
def translation (X : Type*) [TopologicalSpace X] : Flow ℝ (X × ℝ) where
  toFun t x := (x.1, x.2 + t)
  cont' := by fun_prop
  map_add' s t x := by simp [add_comm s t, add_assoc]
  map_zero' x := by simp

/-- The flowout of the slice at the height `0` along the translation is a homeomorphism. -/
theorem isHomeomorph_flowout_translation (X : Type*) [TopologicalSpace X] :
    IsHomeomorph (flowout (translation X) {x | x.2 = 0}) := by
  refine isHomeomorph_iff_exists_inverse.mpr ⟨continuous_flowout _ _,
    fun x ↦ (⟨(x.1, 0), rfl⟩, x.2), ?_, ?_, by fun_prop⟩
  · rintro ⟨⟨⟨x, r⟩, hr⟩, t⟩
    obtain rfl : r = 0 := hr
    simp [flowout, translation]
  · rintro ⟨x, t⟩
    simp [flowout, translation]

/-- The rotation of the circle at unit speed. -/
noncomputable def rotation : Flow ℝ Circle where
  toFun t z := Circle.exp t * z
  cont' := by fun_prop
  map_add' s t z := by rw [Circle.exp_add, mul_assoc]
  map_zero' z := by simp

/-- The flowout of a point of the circle along the rotation is not injective. -/
theorem not_injective_flowout_rotation : ¬Injective (flowout rotation {1}) := fun h ↦
  Real.two_pi_pos.ne' ((injective_flowout_iff _ _).mp h 1 rfl (2 * Real.pi) (by simp [rotation]))

/-- If a vector field `v` generates the flow, the derivative of the flowout in the direction of the
time is `v` at the place that the flowout has reached. -/
theorem hasDerivAt_flowout {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Flow ℝ E)
    (v : E → E) (hv : ∀ x, HasDerivAt (fun t ↦ φ t x) (v x) 0) (S : Set E) (y : S) (t : ℝ) :
    HasDerivAt (fun s ↦ flowout φ S (y, s)) (v (flowout φ S (y, t))) t := by
  have h := hv (flowout φ S (y, t))
  rw [← sub_self t] at h
  refine (h.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  simp [flow_flowout]

section FlowBox

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {D B : Set M} {s : ℝ}

/-- For `s > 0` the set `B` is the flow box with the cross-section `D` and the half-length `s` if
and only if there is a continuous function `v` from `B` to `[-s, s]` that the flow raises at unit
rate, within `B` as long as the value stays in `[-s, s]`, and that vanishes exactly on `D`. -/
theorem isFlowBox_iff (hs : 0 < s) : IsFlowBox φ D s B ↔
    ∃ v : M → ℝ, ContinuousOn v B ∧ MapsTo v B (Icc (-s) s) ∧ {x ∈ B | v x = 0} = D ∧
      ∀ x ∈ B, ∀ t, v x + t ∈ Icc (-s) s → φ t x ∈ B ∧ v (φ t x) = v x + t := by
  constructor
  · rintro ⟨-, he, rfl⟩
    rw [← range_domRestrict]
    set F := (univ ×ˢ Icc (-s) s).domRestrict (flowout φ D)
    let v : M → ℝ := extend F (fun k ↦ k.1.2) 0
    have hv (k) : v (F k) = k.1.2 := he.injective.extend_apply ..
    have h0 : (0 : ℝ) ∈ Icc (-s) s := ⟨by linarith, hs.le⟩
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict, ← he.toHomeomorph.comp_continuous_iff']
      exact (continuous_snd.comp continuous_subtype_val).congr fun k ↦ (hv k).symm
    · rintro _ ⟨k, rfl⟩
      rw [hv]
      exact k.2.2
    · ext x
      constructor
      · rintro ⟨⟨k, rfl⟩, hk⟩
        rw [hv] at hk
        have : F k = k.1.1 := by
          change φ k.1.2 k.1.1 = _
          rw [hk, φ.map_zero_apply]
        exact this ▸ k.1.1.2
      · intro hx
        have : F ⟨(⟨x, hx⟩, 0), trivial, h0⟩ = x := φ.map_zero_apply x
        exact ⟨⟨_, this⟩, by rw [← this, hv]⟩
    · rintro _ ⟨k, rfl⟩ t ht
      rw [hv] at ht ⊢
      have : F ⟨(k.1.1, k.1.2 + t), trivial, ht⟩ = φ t (F k) := by
        change φ (k.1.2 + t) k.1.1 = φ t (φ k.1.2 k.1.1)
        rw [add_comm, φ.map_add]
      exact ⟨⟨_, this⟩, by rw [← this, hv]⟩
  · rintro ⟨v, hv, hvs, hD, hφ⟩
    have h0 : (0 : ℝ) ∈ Icc (-s) s := ⟨by linarith, hs.le⟩
    have hval (y : D) (t : ℝ) (ht : t ∈ Icc (-s) s) :
        flowout φ D (y, t) ∈ B ∧ v (flowout φ D (y, t)) = t := by
      obtain ⟨hB, hy⟩ : y.1 ∈ {x ∈ B | v x = 0} := hD ▸ y.2
      have := hφ y hB t (by rwa [hy, zero_add])
      rwa [hy, zero_add] at this
    have hback (x : M) (hx : x ∈ B) : φ (-v x) x ∈ D := by
      have := hφ x hx (-v x) (by rwa [add_neg_cancel])
      rw [add_neg_cancel] at this
      exact hD ▸ this
    refine ⟨hs, ?_, ?_⟩
    · let F (k : ((univ : Set D) ×ˢ Icc (-s) s : Set (D × ℝ))) : B :=
        ⟨flowout φ D k, (hval k.1.1 k.1.2 k.2.2).1⟩
      let G (x : B) : ((univ : Set D) ×ˢ Icc (-s) s : Set (D × ℝ)) :=
        ⟨(⟨_, hback x x.2⟩, v x), trivial, hvs x.2⟩
      have hGF : LeftInverse G F := by
        rintro ⟨⟨y, t⟩, -, ht⟩
        have ht' := (hval y t ht).2
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) ht')
        change φ (-v (flowout φ D (y, t))) (φ t y) = y
        rw [ht', ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
      have hv' : Continuous fun x : B ↦ v x := continuousOn_iff_continuous_domRestrict.mp hv
      refine IsEmbedding.subtypeVal.comp (hGF.isEmbedding ?_ ?_)
      · exact (((φ.continuous hv'.neg continuous_subtype_val).subtype_mk _).prodMk hv').subtype_mk _
      · exact ((continuous_flowout φ D).comp continuous_subtype_val).subtype_mk _
    · refine Subset.antisymm ?_ fun x hx ↦ ?_
      · rintro _ ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
        exact (hval y t ht).1
      · refine ⟨(⟨_, hback x hx⟩, v x), ⟨trivial, hvs hx⟩, ?_⟩
        change φ (v x) (φ (-v x) x) = x
        rw [← φ.map_add, add_neg_cancel, φ.map_zero_apply]

/-- A rest point of the flow lies in no flow box. -/
theorem notMem_of_forall_eq (h : IsFlowBox φ D s B) {x : M} (hx : ∀ t, φ t x = x) : x ∉ B := by
  intro hB
  obtain ⟨v, -, hvs, -, hφ⟩ := (isFlowBox_iff h.pos).mp h
  have h₁ := (hφ x hB (s - v x) (by simpa using h.pos.le)).2
  have h₂ := (hφ x hB (-v x) (by simpa using h.pos.le)).2
  rw [hx] at h₁ h₂
  linarith [h.pos]

/-- The translation has flow boxes over every set of the first factor. -/
theorem isFlowBox_translation {X : Type*} [TopologicalSpace X] (U : Set X) (hs : 0 < s) :
    IsFlowBox (translation X) (U ×ˢ {0}) s (U ×ˢ Icc (-s) s) := by
  refine (isFlowBox_iff hs).mpr ⟨Prod.snd, continuous_snd.continuousOn, fun x hx ↦ hx.2, ?_,
    fun x hx t ht ↦ ⟨⟨hx.1, ht⟩, rfl⟩⟩
  ext x
  have : x.2 = 0 → -s ≤ x.2 ∧ x.2 ≤ s := by rintro h; constructor <;> linarith
  simp
  tauto

/-- A strip of the plane is a flow box of the translation. -/
theorem isFlowBox_strip :
    IsFlowBox (translation ℝ) (univ ×ˢ {0}) 1 (univ ×ˢ Icc (-1) 1) :=
  isFlowBox_translation univ one_pos

/-- A point at rest is no flow box of any half-length. -/
theorem not_isFlowBox_id (s : ℝ) : ¬IsFlowBox (Flow.id ℝ Unit) univ s univ :=
  fun h ↦ notMem_of_forall_eq h (fun _ ↦ rfl) (mem_univ ())

end FlowBox

end Published2.Flow.FlowoutSanity
