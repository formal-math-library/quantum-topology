import Canon.AlgebraicTopology.HomotopyLimit.Pullback
import Canon.Published2.PathFibration
import Canon.Topology.Homotopy.Cofibration.Based
import Mathlib.Topology.Connected.PathConnected

/-!
# Tests for the mapping path fibration

* The map `f` is the inclusion by constant paths followed by the end point map; the inclusion is a
  homotopy equivalence, with the projection to the source as homotopy inverse.
* The end point map is a Hurewicz fibration.  A point lies in its image exactly when a path joins it
  to the image of `f`.
* For the inclusion of a point `y₀` in `Y` the fibre over `y` is the space of paths from `y₀` to
  `y`.
* Over a discrete space every path is constant: the mapping path space of a map from a point has
  one point, and the end point map misses the other points.
* The mapping path space is the one of `ContinuousMap.MappingPathSpace`, and it is the homotopy
  pullback of `f` and the identity.
-/

namespace Published2.PathFibration.Tests

open unitInterval

universe u v w

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- The map `f` factors through its mapping path space. -/
theorem proj_comp_incl : (proj f).comp (incl f) = f :=
  rfl

/-- The projection to the source is a left inverse of the inclusion by constant paths. -/
theorem source_comp_incl : (source f).comp (incl f) = ContinuousMap.id X :=
  rfl

/-- An element of the mapping path space is a path that starts at the image of its source. -/
theorem path_zero (z : Space f) : z.1.2 0 = f (source f z) :=
  z.2

/-- Contracting each path to its starting point deforms the mapping path space onto the constant
paths. -/
theorem incl_comp_source_homotopic :
    ((incl f).comp (source f)).Homotopic (ContinuousMap.id (Space f)) := by
  let m : C((I × Space f) × I, I) := ⟨fun w ↦ w.1.1 * w.2, by fun_prop⟩
  let Φ : C((I × Space f) × I, Y) := ⟨fun w ↦ w.1.2.1.2 (m w), by
    refine continuous_eval.comp (Continuous.prodMk ?_ m.continuous)
    exact continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))⟩
  have h0 : ∀ w : I × Space f, Φ.curry w 0 = f w.2.1.1 := fun w ↦ by
    change w.2.1.2 (w.1 * 0) = f w.2.1.1
    rw [mul_zero]
    exact w.2.2
  refine ⟨{ toFun := fun w ↦ ⟨(w.2.1.1, Φ.curry w), h0 w⟩
            continuous_toFun := ?_
            map_zero_left := fun z ↦ ?_
            map_one_left := fun z ↦ ?_ }⟩
  · exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      Φ.curry.continuous).subtype_mk _
  · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_))
    change z.1.2 (0 * t) = f z.1.1
    rw [zero_mul]
    exact z.2
  · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_))
    change z.1.2 (1 * t) = z.1.2 t
    rw [one_mul]

/-- The inclusion of the source in the mapping path space is a homotopy equivalence. -/
theorem isHomotopyEquiv_incl : (incl f).IsHomotopyEquiv :=
  ⟨source f, ContinuousMap.Homotopic.refl _, incl_comp_source_homotopic f⟩

/-- The end point map of the mapping path space is a fibration: a homotopy `h` of the end points is
lifted by running each path and then the homotopy up to the time in question. -/
theorem isHFibration_proj : (proj f).IsHFibration := by
  intro Z _ e h he
  let p : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hp : Continuous p := continuous_projIcc
  let c : (Z × I) × I → ℝ := fun w ↦ (1 + w.1.2) * w.2
  have hc : Continuous c := by fun_prop
  let G : C((Z × I) × I, Y) :=
    { toFun := fun w ↦ if c w ≤ 1 then (e w.1.1).1.2 (p (c w)) else h (w.1.1, p (c w - 1))
      continuous_toFun := by
        refine Continuous.if_le ?_ ?_ hc continuous_const fun w hw ↦ ?_
        · refine continuous_eval.comp (Continuous.prodMk ?_ (hp.comp hc))
          exact continuous_snd.comp (continuous_subtype_val.comp
            (e.continuous.comp (continuous_fst.comp continuous_fst)))
        · exact h.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
            (hp.comp (hc.sub continuous_const)))
        · have h1 : p (c w) = 1 := by rw [hw]; exact Set.projIcc_right zero_le_one
          have h2 : p (c w - 1) = 0 := by rw [hw, sub_self]; exact Set.projIcc_left zero_le_one
          rw [h1, h2]
          exact (he w.1.1).symm }
  have hG0 : ∀ a : Z × I, G.curry a 0 = f (e a.1).1.1 := fun a ↦ by
    have h1 : c (a, 0) = 0 := by simp [c]
    change (if c (a, 0) ≤ 1 then (e a.1).1.2 (p (c (a, 0))) else _) = _
    rw [h1, if_pos zero_le_one]
    have h2 : p 0 = 0 := Set.projIcc_left zero_le_one
    rw [h2]
    exact (e a.1).2
  refine ⟨⟨fun a ↦ ⟨((e a.1).1.1, G.curry a), hG0 a⟩, ?_⟩, fun z ↦ ?_, fun a ↦ ?_⟩
  · exact ((continuous_fst.comp (continuous_subtype_val.comp
      (e.continuous.comp continuous_fst))).prodMk G.curry.continuous).subtype_mk _
  · refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_))
    have h1 : c ((z, 0), t) = t := by simp [c]
    change (if c ((z, 0), t) ≤ 1 then (e z).1.2 (p (c ((z, 0), t))) else _) = _
    rw [h1, if_pos t.2.2]
    exact congrArg _ (Set.projIcc_val zero_le_one t)
  · have h1 : c (a, 1) = 1 + a.2 := by simp [c]
    change (if c (a, 1) ≤ 1 then (e a.1).1.2 (p (c (a, 1))) else h (a.1, p (c (a, 1) - 1))) = h a
    rw [h1]
    split_ifs with hle
    · have h0 : (a.2 : ℝ) ≤ 0 := by linarith
      have h2 : a.2 = 0 := Subtype.ext (le_antisymm h0 a.2.2.1)
      have h3 : p (1 + a.2) = 1 := by
        rw [h2]
        exact (congrArg p (add_zero (1 : ℝ))).trans (Set.projIcc_right zero_le_one)
      rw [h3]
      exact (he a.1).symm.trans (congrArg h (Prod.ext rfl h2.symm))
    · have h3 : p (1 + a.2 - 1) = a.2 := by
        rw [add_sub_cancel_left]
        exact Set.projIcc_val zero_le_one a.2
      rw [h3]

/-- The end point map hits exactly the points that a path joins to the image of `f`. -/
theorem mem_range_proj_iff (y : Y) : y ∈ Set.range (proj f) ↔ ∃ x, Joined (f x) y :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z.1.1, ⟨⟨z.1.2, z.2, hz⟩⟩⟩,
    fun ⟨x, ⟨γ⟩⟩ ↦ ⟨⟨(x, γ.toContinuousMap), γ.source⟩, γ.target⟩⟩

/-- The fibre over `y` of the mapping path fibration of the inclusion of a point `y₀` is the space
of paths from `y₀` to `y`. -/
def fibreHomeomorph (y₀ y : Y) :
    {z : Space (ContinuousMap.const PUnit.{w + 1} y₀) // proj _ z = y} ≃ₜ Path y₀ y where
  toFun z := ⟨z.1.1.2, z.1.2, z.2⟩
  invFun γ := ⟨⟨(PUnit.unit, γ.toContinuousMap), γ.source⟩, γ.target⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun :=
    ((continuous_const.prodMk continuous_induced_dom).subtype_mk _).subtype_mk _

/-- A path in the two-point discrete space does not leave its start: the mapping path space of the
inclusion of the point `true` has one point. -/
theorem subsingleton_space_const_true :
    Subsingleton (Space (ContinuousMap.const PUnit.{1} true)) := by
  refine ⟨fun a b ↦ Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_))⟩
  have key : ∀ z : Space (ContinuousMap.const PUnit.{1} true), z.1.2 t = true := fun z ↦
    (PreconnectedSpace.constant inferInstance z.1.2.continuous).trans z.2
  rw [key a, key b]

/-- The end point map for the inclusion of the point `true` misses the other point. -/
theorem false_notMem_range_proj :
    false ∉ Set.range (proj (ContinuousMap.const PUnit.{1} true)) := by
  rintro ⟨z, hz⟩
  have h : z = incl _ PUnit.unit := subsingleton_space_const_true.elim _ _
  rw [h] at hz
  exact Bool.noConfusion hz

/-- The mapping path space and its projection to the source are those that the library has with the
covering homotopy property. -/
theorem source_eq_fst : source f = ContinuousMap.MappingPathSpace.fst f :=
  rfl

/-- The mapping path space is the homotopy pullback of `f` and the identity of the target; the two
projections of the homotopy pullback are the source and the end point. -/
theorem exists_homeomorph_homotopyPullback :
    ∃ e : ContinuousMap.HomotopyPullback f (ContinuousMap.id Y) ≃ₜ Space f,
      ∀ z, source f (e z) = z.1.2.1 ∧ proj f (e z) = z.1.2.2 :=
  ⟨{ toFun := fun z ↦ ⟨(z.1.2.1, z.1.1), z.2.1⟩
     invFun := fun z ↦ ⟨(z.1.2, z.1.1, z.1.2 1), z.2, rfl⟩
     left_inv := fun z ↦ Subtype.ext (Prod.ext rfl (Prod.ext rfl z.2.2))
     right_inv := fun _ ↦ rfl
     continuous_toFun := by fun_prop
     continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      refine (continuous_snd.comp continuous_subtype_val).prodMk
        ((continuous_fst.comp continuous_subtype_val).prodMk (proj f).continuous) },
    fun z ↦ ⟨rfl, z.2.2⟩⟩

end Published2.PathFibration.Tests
