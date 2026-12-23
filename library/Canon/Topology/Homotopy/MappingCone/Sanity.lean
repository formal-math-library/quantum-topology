import Canon.Topology.Homotopy.MappingCone
import Canon.Topology.Homotopy.MappingCone.Widening.FurtherChecks
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Equiv

namespace AdjunctionSpace.Sanity

open unitInterval

section General

variable {A X₀ X₁ : Type*} [TopologicalSpace A] [TopologicalSpace X₀] [TopologicalSpace X₁]

/-- Each point of `A` is identified with its image: `i a` in `X₁` and `f a` in `X₀` give the same
point of the attaching space. -/
theorem inr_eq_inl (i : C(A, X₁)) (f : C(A, X₀)) (a : A) :
    (inr (i a) : AdjunctionSpace i f) = inl (f a) :=
  Quot.sound (Rel.glue a)

/-- A representative of the class of a point of `X₀ ⊕ X₁`: points of the image of `i` are moved
into `X₀` along `f`, every other point stays where it is. -/
noncomputable def rep (i : C(A, X₁)) (f : C(A, X₀)) (p : X₀ ⊕ X₁) : X₀ ⊕ X₁ :=
  open scoped Classical in
  Sum.elim Sum.inl (fun y ↦ if h : ∃ a, i a = y then Sum.inl (f h.choose) else Sum.inr y) p

/-- When `i` is injective (the case of a subspace `A ⊆ X₁`), two points of `X₀ ⊕ X₁` give the
same point of the attaching space exactly when their representatives agree. -/
theorem mk_eq_mk_iff (i : C(A, X₁)) (f : C(A, X₀)) (hi : Function.Injective i)
    (p q : X₀ ⊕ X₁) :
    (Quot.mk (Rel i f) p = Quot.mk (Rel i f) q) ↔ rep i f p = rep i f q := by
  classical
  have key : ∀ a, rep i f (Sum.inr (i a)) = Sum.inl (f a) := by
    intro a
    have h : ∃ b, i b = i a := ⟨a, rfl⟩
    simp only [rep, Sum.elim_inr, dif_pos h]
    rw [hi h.choose_spec]
  have hmk : ∀ p, Quot.mk (Rel i f) p = Quot.mk (Rel i f) (rep i f p) := by
    rintro (x | y)
    · rfl
    · by_cases h : ∃ a, i a = y
      · obtain ⟨a, rfl⟩ := h
        rw [key a]
        exact Quot.sound (Rel.glue a)
      · simp only [rep, Sum.elim_inr, dif_neg h]
  constructor
  · intro h
    have hlift : ∀ s t, Rel i f s t → rep i f s = rep i f t := by
      rintro _ _ ⟨a⟩
      rw [key a]
      rfl
    exact congrArg (Quot.lift (rep i f) hlift) h
  · intro h
    rw [hmk p, hmk q, h]

/-- For a subspace `A`, the space `X₀` embeds in the attaching space: distinct points of `X₀` stay
distinct. -/
theorem inl_injective (i : C(A, X₁)) (f : C(A, X₀)) (hi : Function.Injective i) :
    Function.Injective (inl : C(X₀, AdjunctionSpace i f)) := by
  intro x x' h
  have := (mk_eq_mk_iff i f hi (Sum.inl x) (Sum.inl x')).1 h
  simpa only [rep, Sum.elim_inl, Sum.inl.injEq] using this

/-- For a subspace `A`, a point `y` of `X₁` is identified with a point `x` of `X₀` exactly when
`y` lies in `A` and is sent to `x` by the attaching map. -/
theorem inr_eq_inl_iff (i : C(A, X₁)) (f : C(A, X₀)) (hi : Function.Injective i) (y : X₁)
    (x : X₀) : (inr y : AdjunctionSpace i f) = inl x ↔ ∃ a, i a = y ∧ f a = x := by
  classical
  rw [show ((inr y : AdjunctionSpace i f) = inl x) ↔
    (Quot.mk (Rel i f) (Sum.inr y) = Quot.mk (Rel i f) (Sum.inl x)) from Iff.rfl,
    mk_eq_mk_iff i f hi]
  by_cases h : ∃ a, i a = y
  · simp only [rep, Sum.elim_inr, dif_pos h, Sum.elim_inl, Sum.inl.injEq]
    constructor
    · intro hx
      exact ⟨h.choose, h.choose_spec, hx⟩
    · rintro ⟨a, ha, rfl⟩
      rw [hi (h.choose_spec.trans ha.symm)]
  · simp only [rep, Sum.elim_inr, dif_neg h, Sum.elim_inl, reduceCtorEq, false_iff]
    rintro ⟨a, ha, -⟩
    exact h ⟨a, ha⟩

/-- For a subspace `A`, two points of `X₁` are identified exactly when they are equal or both lie
in `A` with the same image under the attaching map. In particular nothing is identified away
from `A`. -/
theorem inr_eq_inr_iff (i : C(A, X₁)) (f : C(A, X₀)) (hi : Function.Injective i) (y y' : X₁) :
    (inr y : AdjunctionSpace i f) = inr y' ↔
      y = y' ∨ ∃ a a', i a = y ∧ i a' = y' ∧ f a = f a' := by
  classical
  rw [show ((inr y : AdjunctionSpace i f) = inr y') ↔
    (Quot.mk (Rel i f) (Sum.inr y) = Quot.mk (Rel i f) (Sum.inr y')) from Iff.rfl,
    mk_eq_mk_iff i f hi]
  by_cases h : ∃ a, i a = y <;> by_cases h' : ∃ a, i a = y'
  · simp only [rep, Sum.elim_inr, dif_pos h, dif_pos h', Sum.inl.injEq]
    constructor
    · intro hx
      exact Or.inr ⟨h.choose, h'.choose, h.choose_spec, h'.choose_spec, hx⟩
    · rintro (rfl | ⟨a, a', ha, ha', hf⟩)
      · rfl
      · rw [hi (h.choose_spec.trans ha.symm), hi (h'.choose_spec.trans ha'.symm), hf]
  · simp only [rep, Sum.elim_inr, dif_pos h, dif_neg h', reduceCtorEq, false_iff]
    rintro (rfl | ⟨a, a', -, ha', -⟩)
    · exact h' h
    · exact h' ⟨a', ha'⟩
  · simp only [rep, Sum.elim_inr, dif_neg h, dif_pos h', reduceCtorEq, false_iff]
    rintro (rfl | ⟨a, a', ha, -, -⟩)
    · exact h h'
    · exact h ⟨a, ha⟩
  · simp only [rep, Sum.elim_inr, dif_neg h, dif_neg h', Sum.inr.injEq]
    constructor
    · exact Or.inl
    · rintro (rfl | ⟨a, a', ha, -, -⟩)
      · rfl
      · exact absurd ⟨a, ha⟩ h

/-- The source's setting: `A` is a subset of `X₁`, included by the subtype map, and `f` is defined
on `A`. A point `y` of `X₁` is glued to `x` in `X₀` exactly when `y ∈ A` and `f y = x`. -/
theorem subset_inr_eq_inl_iff (s : Set X₁) (f : C(s, X₀)) (y : X₁) (x : X₀) :
    (inr y : AdjunctionSpace (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X₁)) f) = inl x ↔
      ∃ h : y ∈ s, f ⟨y, h⟩ = x := by
  rw [inr_eq_inl_iff _ f Subtype.val_injective]
  constructor
  · rintro ⟨a, rfl, ha⟩
    exact ⟨a.2, ha⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨y, h⟩, rfl, hx⟩

/-- The attaching space carries the quotient of the disjoint union topology: a set is open exactly
when its traces on `X₀` and on `X₁` are open. -/
theorem isOpen_iff (i : C(A, X₁)) (f : C(A, X₀)) (U : Set (AdjunctionSpace i f)) :
    IsOpen U ↔ IsOpen ((inl : C(X₀, AdjunctionSpace i f)) ⁻¹' U) ∧
      IsOpen ((inr : C(X₁, AdjunctionSpace i f)) ⁻¹' U) := by
  rw [show IsOpen U ↔ IsOpen (Quot.mk (Rel i f) ⁻¹' U) from isOpen_coinduced, isOpen_sum_iff]
  rfl

/-- Every point of the attaching space comes from `X₀` or from `X₁`. -/
theorem exists_inl_or_inr (i : C(A, X₁)) (f : C(A, X₀)) (p : AdjunctionSpace i f) :
    (∃ x, p = inl x) ∨ ∃ y, p = inr y := by
  rcases p with ⟨x | y⟩
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

variable {Z : Type*} [TopologicalSpace Z]

/-- The induced map restricts to the given map on `X₀`. -/
theorem desc_inl (i : C(A, X₁)) (f : C(A, X₀)) (g₀ : C(X₀, Z)) (g₁ : C(X₁, Z))
    (h : ∀ a, g₁ (i a) = g₀ (f a)) (x : X₀) :
    desc g₀ g₁ h (inl x : AdjunctionSpace i f) = g₀ x :=
  rfl

/-- The induced map restricts to the given map on `X₁`. -/
theorem desc_inr (i : C(A, X₁)) (f : C(A, X₀)) (g₀ : C(X₀, Z)) (g₁ : C(X₁, Z))
    (h : ∀ a, g₁ (i a) = g₀ (f a)) (y : X₁) :
    desc g₀ g₁ h (inr y : AdjunctionSpace i f) = g₁ y :=
  rfl

/-- Universal property, uniqueness: a continuous map out of the attaching space is determined by
its restrictions to `X₀` and `X₁`, and it is the map induced by them. -/
theorem eq_desc (i : C(A, X₁)) (f : C(A, X₀)) (g : C(AdjunctionSpace i f, Z)) :
    g = desc (g.comp inl) (g.comp inr) (fun a ↦ congrArg g (inr_eq_inl i f a)) := by
  ext ⟨x | y⟩ <;> rfl

/-- Universal property, existence and uniqueness together: compatible pairs of maps on `X₀` and
`X₁` correspond bijectively to maps out of the attaching space. -/
theorem existsUnique_desc (i : C(A, X₁)) (f : C(A, X₀)) (g₀ : C(X₀, Z)) (g₁ : C(X₁, Z))
    (h : ∀ a, g₁ (i a) = g₀ (f a)) :
    ∃! g : C(AdjunctionSpace i f, Z), g.comp inl = g₀ ∧ g.comp inr = g₁ := by
  refine ⟨desc g₀ g₁ h, ⟨rfl, rfl⟩, ?_⟩
  rintro g ⟨rfl, rfl⟩
  exact eq_desc i f g

/-- Universal property, every map arises: a continuous map out of the attaching space is induced
by a compatible pair of maps, so its restrictions to `X₀` and `X₁` agree along `A`. -/
theorem exists_eq_desc (i : C(A, X₁)) (f : C(A, X₀)) (g : C(AdjunctionSpace i f, Z)) :
    ∃ (g₀ : C(X₀, Z)) (g₁ : C(X₁, Z)) (h : ∀ a, g₁ (i a) = g₀ (f a)), g = desc g₀ g₁ h :=
  ⟨g.comp inl, g.comp inr, fun a ↦ congrArg g (inr_eq_inl i f a), eq_desc i f g⟩

end General

section Relation

variable {A X₀ X₁ : Type*}

/-- The relation that is divided out relates exactly the pairs of the source: a point `i a` of
`X₁`, for `a` in `A`, to its image `f a` in `X₀`. -/
theorem rel_iff (i : A → X₁) (f : A → X₀) (p q : X₀ ⊕ X₁) :
    AdjunctionSpace.Rel i f p q ↔ ∃ a, p = Sum.inr (i a) ∧ q = Sum.inl (f a) := by
  constructor
  · rintro ⟨a⟩
    exact ⟨a, rfl, rfl⟩
  · rintro ⟨a, rfl, rfl⟩
    exact AdjunctionSpace.Rel.glue a

/-- The relation itself only goes from `X₁` to `X₀`: no point of `X₀` is related to anything, and
nothing is related to a point of `X₁`.  So it is neither reflexive nor symmetric, and the
attaching space is the quotient by the equivalence relation that it generates. -/
theorem not_rel_inl_and_not_rel_inr (i : A → X₁) (f : A → X₀) (x : X₀) (y : X₁)
    (p q : X₀ ⊕ X₁) :
    ¬ AdjunctionSpace.Rel i f (Sum.inl x) q ∧ ¬ AdjunctionSpace.Rel i f p (Sum.inr y) := by
  constructor
  · intro h
    obtain ⟨a, h1, -⟩ := (rel_iff i f _ _).1 h
    exact Sum.inl_ne_inr h1
  · intro h
    obtain ⟨a, -, h2⟩ := (rel_iff i f _ _).1 h
    exact Sum.inr_ne_inl h2

variable [TopologicalSpace A] [TopologicalSpace X₀] [TopologicalSpace X₁]

/-- The equivalence relation generated by the relation, on the points of `X₁`, for a subspace
`A`: two points of `X₁` are equivalent exactly when they are equal or both lie in `A` with the
same image under the attaching map, although the relation itself never relates two points of
`X₁`. -/
theorem eqvGen_rel_inr_inr_iff (i : C(A, X₁)) (f : C(A, X₀)) (hi : Function.Injective i)
    (y y' : X₁) :
    Relation.EqvGen (AdjunctionSpace.Rel i f) (Sum.inr y) (Sum.inr y') ↔
      y = y' ∨ ∃ a a', i a = y ∧ i a' = y' ∧ f a = f a' := by
  rw [← Quot.eq]
  exact inr_eq_inr_iff i f hi y y'

/-- The equivalence relation generated by the relation, between a point of `X₁` and a point of
`X₀`, for a subspace `A`: the point of `X₁` lies in `A` and is sent to the point of `X₀`. -/
theorem eqvGen_rel_inr_inl_iff (i : C(A, X₁)) (f : C(A, X₀)) (hi : Function.Injective i)
    (y : X₁) (x : X₀) :
    Relation.EqvGen (AdjunctionSpace.Rel i f) (Sum.inr y) (Sum.inl x) ↔
      ∃ a, i a = y ∧ f a = x := by
  rw [← Quot.eq]
  exact inr_eq_inl_iff i f hi y x

end Relation

section Count

/-- A computed value: a two-point discrete space attached to a point along one of its points has
exactly two points (three before gluing, with one pair identified). -/
theorem card_bool_attached_to_point :
    Nat.card (AdjunctionSpace (ContinuousMap.const Unit true) (ContinuousMap.id Unit)) = 2 := by
  have hlift : ∀ s t : Unit ⊕ Bool,
      Rel (ContinuousMap.const Unit true) (ContinuousMap.id Unit) s t →
        Sum.elim (fun _ ↦ true) id s = Sum.elim (fun _ ↦ true) id t := by
    rintro _ _ ⟨a⟩
    rfl
  let e : AdjunctionSpace (ContinuousMap.const Unit true) (ContinuousMap.id Unit) ≃ Bool :=
    { toFun := Quot.lift (Sum.elim (fun _ ↦ true) id) hlift
      invFun := fun b ↦ Quot.mk _ (Sum.inr b)
      left_inv := by
        rintro ⟨⟨⟩ | b⟩
        · exact Quot.sound (Rel.glue ())
        · rfl
      right_inv := fun b ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The points of the attaching space are the classes of the equivalence relation generated by
the relation `Rel`, that is, by declaring each point of `A` equivalent to its image: for a
two-point discrete space attached to a point along one of its points, the attaching space has as
many points as this equivalence relation has classes, namely two. -/
theorem card_bool_attached_to_point_eq_card_classes :
    Nat.card (AdjunctionSpace (ContinuousMap.const Unit true) (ContinuousMap.id Unit)) =
        Nat.card (Quotient (Relation.EqvGen.setoid
          (AdjunctionSpace.Rel (ContinuousMap.const Unit true) (ContinuousMap.id Unit)))) ∧
      Nat.card (Quotient (Relation.EqvGen.setoid
        (AdjunctionSpace.Rel (ContinuousMap.const Unit true) (ContinuousMap.id Unit)))) = 2 := by
  have hlift : ∀ s t : Unit ⊕ Bool,
      Relation.EqvGen (Rel (ContinuousMap.const Unit true) (ContinuousMap.id Unit)) s t →
        Sum.elim (fun _ ↦ true) id s = Sum.elim (fun _ ↦ true) id t := by
    intro s t h
    induction h with
    | rel s t h =>
      obtain ⟨a⟩ := h
      rfl
    | refl s => rfl
    | symm s t _ ih => exact ih.symm
    | trans s t u _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let e : Quotient (Relation.EqvGen.setoid
      (Rel (ContinuousMap.const Unit true) (ContinuousMap.id Unit))) ≃ Bool :=
    { toFun := Quotient.lift (Sum.elim (fun _ ↦ true) id) hlift
      invFun := fun b ↦ Quotient.mk _ (Sum.inr b)
      left_inv := by
        rintro ⟨⟨⟩ | b⟩
        · exact Quotient.sound (Relation.EqvGen.rel _ _ (Rel.glue ()))
        · rfl
      right_inv := fun b ↦ rfl }
  have h2 : Nat.card (Quotient (Relation.EqvGen.setoid
      (Rel (ContinuousMap.const Unit true) (ContinuousMap.id Unit)))) = 2 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  exact ⟨card_bool_attached_to_point.trans h2.symm, h2⟩

/-- A computed value through the induced map: a two-point discrete space is attached to a point
along one of its points; the map induced by the point `true` and the identity of `Bool` is a
bijection of the attaching space onto `Bool`. -/
theorem desc_bool_attached_to_point_bijective :
    Function.Bijective (desc (i := ContinuousMap.const Unit true) (f := ContinuousMap.id Unit)
      (ContinuousMap.const Unit true) (ContinuousMap.id Bool) fun _ ↦ rfl) := by
  constructor
  · rintro ⟨⟨⟩ | b⟩ ⟨⟨⟩ | b'⟩ h
    · rfl
    · have hb : true = b' := h
      subst hb
      exact (inr_eq_inl (ContinuousMap.const Unit true) (ContinuousMap.id Unit) ()).symm
    · have hb : b = true := h
      subst hb
      exact inr_eq_inl (ContinuousMap.const Unit true) (ContinuousMap.id Unit) ()
    · have hb : b = b' := h
      subst hb
      rfl
  · intro b
    exact ⟨inr b, rfl⟩

end Count

section Circle

/-- The boundary `{0, 1}` of the unit interval, included in the interval. -/
def boundaryIncl : C(({0, 1} : Set I), I) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The map of the boundary of the interval to a point. -/
def toPoint : C(({0, 1} : Set I), Unit) := ContinuousMap.const _ ()

/-- The winding map `t ↦ exp (2πt)` of the interval onto the circle. -/
noncomputable def wind : C(I, Circle) :=
  Circle.exp.comp ⟨fun t : I ↦ 2 * Real.pi * (t : ℝ), by fun_prop⟩

theorem wind_boundary (a : ({0, 1} : Set I)) :
    wind (boundaryIncl a) = (ContinuousMap.const Unit (1 : Circle)) (toPoint a) := by
  rcases a with ⟨t, ht | ht⟩
  · have : t = 0 := ht
    subst this
    simp [wind, boundaryIncl]
  · have : t = 1 := ht
    subst this
    simp [wind, boundaryIncl]

/-- Attaching a 1-cell to a point: the interval with its two end points glued to one point, mapped
to the circle by the winding map. -/
noncomputable def cellToCircle : C(AdjunctionSpace boundaryIncl toPoint, Circle) :=
  desc (ContinuousMap.const Unit (1 : Circle)) wind wind_boundary

theorem wind_eq_wind_iff (t t' : I) :
    wind t = wind t' ↔ t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) := by
  have hpi := Real.pi_pos
  simp only [wind, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    have h1 : (t : ℝ) = t' + m := by
      have : 2 * Real.pi * ((t : ℝ) - t' - m) = 0 := by linarith
      have h2 : (t : ℝ) - t' - m = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact h
      linarith
    have ht := t.2.1
    have ht1 := t.2.2
    have ht' := t'.2.1
    have ht1' := t'.2.2
    have hm1 : (-1 : ℝ) ≤ m := by linarith
    have hm2 : (m : ℝ) ≤ 1 := by linarith
    have hm1' : (-1 : ℤ) ≤ m := by exact_mod_cast hm1
    have hm2' : m ≤ (1 : ℤ) := by exact_mod_cast hm2
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · right; left
      push_cast at h1
      exact ⟨Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith),
        Subtype.ext (by simp only [Set.Icc.coe_one]; linarith)⟩
    · left
      push_cast at h1
      exact Subtype.ext (by linarith)
    · right; right
      push_cast at h1
      exact ⟨Subtype.ext (by simp only [Set.Icc.coe_one]; linarith),
        Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith)⟩
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩

theorem wind_surjective : Function.Surjective wind := by
  intro z
  have hpi := Real.pi_pos
  obtain ⟨θ, hθ, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (Set.mem_univ z)
  by_cases h0 : 0 ≤ θ
  · refine ⟨⟨θ / (2 * Real.pi), div_nonneg h0 (by positivity), ?_⟩, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith [hθ.2]
    · simp only [wind, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      congr 1
      field_simp
  · refine ⟨⟨θ / (2 * Real.pi) + 1, ?_, ?_⟩, ?_⟩
    · have : -1 ≤ θ / (2 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hθ.1]
      linarith
    · have : θ / (2 * Real.pi) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
    · simp only [wind, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Circle.exp_eq_exp]
      refine ⟨1, ?_⟩
      field_simp
      ring

/-- Example of the source's kind, attaching an `n`-cell with `n = 1`: the interval `D¹` attached
to a point along its boundary `S⁰ = {0, 1}` is homeomorphic to the circle, by the winding map. -/
theorem cell_homeomorph_circle :
    ∃ e : AdjunctionSpace boundaryIncl toPoint ≃ₜ Circle,
      ∀ t : I, e (inr t) = Circle.exp (2 * Real.pi * (t : ℝ)) := by
  have h01 : (inr (0 : I) : AdjunctionSpace boundaryIncl toPoint) = inl () :=
    inr_eq_inl boundaryIncl toPoint ⟨0, Or.inl rfl⟩
  have h11 : (inr (1 : I) : AdjunctionSpace boundaryIncl toPoint) = inl () :=
    inr_eq_inl boundaryIncl toPoint ⟨1, Or.inr rfl⟩
  have hinj : Function.Injective cellToCircle := by
    rintro ⟨⟨⟩ | t⟩ ⟨⟨⟩ | t'⟩ h
    · rfl
    · have h' : wind 0 = wind t' := (wind_boundary ⟨0, Or.inl rfl⟩).trans h
      rcases (wind_eq_wind_iff 0 t').1 h' with rfl | ⟨-, rfl⟩ | ⟨h0, -⟩
      · exact h01.symm
      · exact h11.symm
      · exact absurd h0 (by simp)
    · have h' : wind t = wind 0 := h.trans (wind_boundary ⟨0, Or.inl rfl⟩).symm
      rcases (wind_eq_wind_iff t 0).1 h' with rfl | ⟨-, h0⟩ | ⟨rfl, -⟩
      · exact h01
      · exact absurd h0 (by simp)
      · exact h11
    · have h' : wind t = wind t' := h
      rcases (wind_eq_wind_iff t t').1 h' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact h01.trans h11.symm
      · exact h11.trans h01.symm
  have hsurj : Function.Surjective cellToCircle := by
    intro z
    obtain ⟨t, rfl⟩ := wind_surjective z
    exact ⟨inr t, rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective cellToCircle ⟨hinj, hsurj⟩)
    cellToCircle.continuous, fun t ↦ rfl⟩

/-- In the 1-cell attached to a point, the two end points of the interval become one point. -/
theorem cell_inr_zero_eq_inr_one :
    (inr (0 : I) : AdjunctionSpace boundaryIncl toPoint) = inr 1 :=
  (inr_eq_inl boundaryIncl toPoint ⟨0, Or.inl rfl⟩).trans
    (inr_eq_inl boundaryIncl toPoint ⟨1, Or.inr rfl⟩).symm

/-- In the 1-cell attached to a point, the midpoint of the interval is not glued to the end
point: points off the boundary are not identified with anything. -/
theorem cell_inr_half_ne_inr_zero :
    (inr (⟨1 / 2, by norm_num, by norm_num⟩ : I) : AdjunctionSpace boundaryIncl toPoint) ≠
      inr 0 := by
  rw [Ne, inr_eq_inr_iff boundaryIncl toPoint Subtype.val_injective]
  rintro (h | ⟨a, a', ha, -, -⟩)
  · have := congrArg Subtype.val h
    norm_num at this
  · rcases a with ⟨t, ht | ht⟩
    · have h0 : t = 0 := ht
      subst h0
      have := congrArg Subtype.val ha
      norm_num [boundaryIncl] at this
    · have h1 : t = 1 := ht
      subst h1
      have := congrArg Subtype.val ha
      norm_num [boundaryIncl] at this

end Circle

section Cylinder

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- In the mapping cylinder the end `X × {1}` is glued to `Y` along `f`. -/
theorem cylinder_inr_one (f : C(X, Y)) (x : X) :
    (inr (x, 1) : f.AttachingMappingCylinder) = inl (f x) :=
  inr_eq_inl _ f x

/-- The projection of the mapping cylinder is the identity on `Y`: it retracts the cylinder onto
its target end. -/
theorem proj_inl (f : C(X, Y)) (y : Y) :
    ContinuousMap.AttachingMappingCylinder.proj f (inl y) = y :=
  rfl

/-- The projection of the mapping cylinder sends the point `(x, t)` of the cylinder to `f x`. -/
theorem proj_inr (f : C(X, Y)) (x : X) (t : I) :
    ContinuousMap.AttachingMappingCylinder.proj f (inr (x, t)) = f x :=
  rfl

/-- The free end `X × {0}` of the mapping cylinder is a copy of `X`: distinct points stay
distinct, also when `f` identifies them. -/
theorem cylinder_inr_zero_injective (f : C(X, Y)) :
    Function.Injective fun x : X ↦ (inr (x, 0) : f.AttachingMappingCylinder) := by
  intro x x' h
  have hi : Function.Injective (⟨fun x ↦ (x, 1), by fun_prop⟩ : C(X, X × I)) :=
    fun a b hab ↦ congrArg Prod.fst hab
  rcases (inr_eq_inr_iff _ f hi (x, 0) (x', 0)).1 h with h | ⟨a, a', ha, -, -⟩
  · exact congrArg Prod.fst h
  · have := congrArg Prod.snd ha
    simp at this

/-- The mapping cylinder built as an attaching space agrees with the library's other model of the
mapping cylinder, by a homeomorphism that matches the two ends and the projections. -/
theorem homeomorph_mappingCylinder (f : C(X, Y)) :
    ∃ e : f.AttachingMappingCylinder ≃ₜ f.MappingCylinder,
      (∀ y, e (inl y) = ContinuousMap.MappingCylinder.inclTarget f y) ∧
      (∀ x, e (inr (x, 0)) = ContinuousMap.MappingCylinder.incl f x) ∧
      ∀ c, ContinuousMap.AttachingMappingCylinder.mayRetraction f (e c) =
        ContinuousMap.AttachingMappingCylinder.proj f c := by
  obtain ⟨e, -, h₁, h₂, h₃, -⟩ :=
    ContinuousMap.AttachingMappingCylinder.exists_homeomorph_mappingCylinder_retraction f
  exact ⟨e, h₁, h₂, h₃⟩

open ContinuousMap

/-- The inclusion of the free end `X × {0}` of the mapping cylinder. -/
def freeEnd (f : C(X, Y)) : C(X, f.AttachingMappingCylinder) :=
  (inr : C(X × I, f.AttachingMappingCylinder)).comp ⟨fun x ↦ (x, 0), by fun_prop⟩

/-- The mapping cylinder factors `f`: the inclusion of the free end followed by the projection is
`f`. -/
theorem proj_comp_freeEnd (f : C(X, Y)) :
    (AttachingMappingCylinder.proj f).comp (freeEnd f) = f :=
  rfl

/-- The glued end `X × {1}` lies in `Y`: its points are fixed by the retraction onto `Y`. -/
theorem inl_proj_inr_one (f : C(X, Y)) (x : X) :
    (inl (AttachingMappingCylinder.proj f (inr (x, 1))) : f.AttachingMappingCylinder) =
      inr (x, 1) :=
  (cylinder_inr_one f x).symm

/-- The free end `X × {0}` lies off `Y`: none of its points is fixed by the retraction onto
`Y`. -/
theorem inl_proj_inr_zero_ne (f : C(X, Y)) (x : X) :
    (inl (AttachingMappingCylinder.proj f (inr (x, 0))) : f.AttachingMappingCylinder) ≠
      inr (x, 0) := by
  intro h
  have hi : Function.Injective (⟨fun x ↦ (x, 1), by fun_prop⟩ : C(X, X × I)) :=
    fun a b hab ↦ congrArg Prod.fst hab
  obtain ⟨a, ha, -⟩ := (inr_eq_inl_iff _ f hi (x, 0) (f x)).1 h.symm
  have := congrArg Prod.snd ha
  simp at this

/-- The cylinder of the identity of `X` is the product `X × I`, and its projection is the first
projection. -/
theorem exists_homeomorph_prod_of_id :
    ∃ e : (ContinuousMap.id X).AttachingMappingCylinder ≃ₜ X × I,
      (∀ p, e (inr p) = p) ∧ (∀ x, e (inl x) = (x, 1)) ∧
      ∀ c, AttachingMappingCylinder.proj (ContinuousMap.id X) c = (e c).1 := by
  let e : (ContinuousMap.id X).AttachingMappingCylinder ≃ₜ X × I :=
    { toFun := desc (⟨fun x ↦ (x, 1), by fun_prop⟩ : C(X, X × I)) (ContinuousMap.id (X × I))
        fun _ ↦ rfl
      invFun := inr
      left_inv := by
        rintro ⟨x | p⟩
        · exact cylinder_inr_one (ContinuousMap.id X) x
        · rfl
      right_inv := fun p ↦ rfl
      continuous_toFun := ContinuousMap.continuous _
      continuous_invFun := ContinuousMap.continuous _ }
  refine ⟨e, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  rintro ⟨x | p⟩ <;> rfl

/-- The cylinder of the map of `X` to a point is the cone on `X`: the glued end becomes the
vertex. -/
theorem exists_homeomorph_cone_of_const :
    ∃ e : (ContinuousMap.const X (PUnit.unit : PUnit.{u + 1})).AttachingMappingCylinder ≃ₜ
        UnreducedCone X,
      (∀ x t, e (inr (x, t)) = UnreducedCone.mk X (x, σ t)) ∧
      e (inl PUnit.unit) = UnreducedCone.vertex X := by
  let flip : C(X × I, X × I) := ⟨fun p ↦ (p.1, σ p.2), by fun_prop⟩
  let e : (ContinuousMap.const X (PUnit.unit : PUnit.{u + 1})).AttachingMappingCylinder ≃ₜ
      UnreducedCone X :=
    { toFun := desc (inl : C(PUnit.{u + 1}, UnreducedCone X)) ((UnreducedCone.mk X).comp flip)
        fun x ↦ by
          show (inr (x, σ 1) : UnreducedCone X) = inl PUnit.unit
          rw [symm_one]
          exact inr_eq_inl _ (ContinuousMap.const X (PUnit.unit : PUnit.{u + 1})) x
      invFun := desc (inl : C(PUnit.{u + 1},
          (ContinuousMap.const X (PUnit.unit : PUnit.{u + 1})).AttachingMappingCylinder))
        ((inr : C(X × I, _)).comp flip)
        fun x ↦ by
          show (inr (x, σ 0) :
            (ContinuousMap.const X (PUnit.unit : PUnit.{u + 1})).AttachingMappingCylinder) =
              inl PUnit.unit
          rw [symm_zero]
          exact cylinder_inr_one _ x
      left_inv := by
        rintro ⟨y | ⟨x, t⟩⟩
        · rfl
        · show (inr (x, σ (σ t)) :
            (ContinuousMap.const X (PUnit.unit : PUnit.{u + 1})).AttachingMappingCylinder) =
              inr (x, t)
          rw [symm_symm]
      right_inv := by
        rintro ⟨y | ⟨x, t⟩⟩
        · rfl
        · show (inr (x, σ (σ t)) : UnreducedCone X) = inr (x, t)
          rw [symm_symm]
      continuous_toFun := ContinuousMap.continuous _
      continuous_invFun := ContinuousMap.continuous _ }
  exact ⟨e, fun _ _ ↦ rfl, rfl⟩

/-- The push of the cylinder coordinate towards the glued end: `((x, t), s) ↦ (x, max t s)`. -/
def push (X : Type u) [TopologicalSpace X] : C((X × I) × I, X × I) :=
  ⟨fun p ↦ (p.1.1, max p.1.2 p.2), by fun_prop⟩

/-- The deformation of the mapping cylinder into `Y`, as a map into paths: a point of `Y` stays
put and `(x, t)` runs along `s ↦ (x, max t s)`. -/
noncomputable def retractPaths (f : C(X, Y)) :
    C(f.AttachingMappingCylinder, C(I, f.AttachingMappingCylinder)) :=
  desc
    ((inl : C(Y, f.AttachingMappingCylinder)).comp ⟨Prod.fst, continuous_fst⟩ : C(Y × I, _)).curry
    (((inr : C(X × I, f.AttachingMappingCylinder)).comp (push X)).curry) fun x ↦ by
      ext s
      show (inr (x, max 1 s) : f.AttachingMappingCylinder) = inl (f x)
      rw [max_eq_left (le_one' : s ≤ 1)]
      exact cylinder_inr_one f x

/-- The projection is a strong deformation retraction of the mapping cylinder onto `Y`: the
identity of the cylinder is homotopic to the retraction onto `Y`, by a homotopy that fixes every
point of `Y`. -/
theorem exists_homotopy_id_inl_comp_proj (f : C(X, Y)) :
    ∃ H : ContinuousMap.Homotopy (ContinuousMap.id f.AttachingMappingCylinder)
        ((inl : C(Y, f.AttachingMappingCylinder)).comp (AttachingMappingCylinder.proj f)),
      ∀ (s : I) (y : Y), H (s, inl y) = inl y := by
  refine ⟨{ toContinuousMap := (retractPaths f).uncurry.comp ⟨Prod.swap, continuous_swap⟩
            map_zero_left := ?_
            map_one_left := ?_ }, fun s y ↦ rfl⟩
  · rintro ⟨y | ⟨x, t⟩⟩
    · rfl
    · show (inr (x, max t 0) : f.AttachingMappingCylinder) = inr (x, t)
      rw [max_eq_left (nonneg' : 0 ≤ t)]
  · rintro ⟨y | ⟨x, t⟩⟩
    · rfl
    · show (inr (x, max t 1) : f.AttachingMappingCylinder) = inl (f x)
      rw [max_eq_right (le_one' : t ≤ 1)]
      exact cylinder_inr_one f x

/-- The projection of the mapping cylinder is a homotopy equivalence, with the inclusion of `Y`
as homotopy inverse. -/
theorem exists_homotopyEquiv_proj (f : C(X, Y)) :
    ∃ e : f.AttachingMappingCylinder ≃ₕ Y,
      e.toFun = AttachingMappingCylinder.proj f ∧ e.invFun = inl := by
  obtain ⟨H, -⟩ := exists_homotopy_id_inl_comp_proj f
  exact ⟨{ toFun := AttachingMappingCylinder.proj f
           invFun := inl
           left_inv := ⟨H.symm⟩
           right_inv := ContinuousMap.Homotopic.refl _ }, rfl, rfl⟩

/-- The mapping cylinder replaces `f` by an inclusion, up to homotopy equivalence: `f` is a
homotopy equivalence exactly when the inclusion of the free end `X × {0}` into the cylinder is
one. -/
theorem homotopyEquiv_iff_freeEnd (f : C(X, Y)) :
    (∃ e : X ≃ₕ Y, e.toFun = f) ↔ ∃ e : X ≃ₕ f.AttachingMappingCylinder, e.toFun = freeEnd f := by
  obtain ⟨p, hp, hp'⟩ := exists_homotopyEquiv_proj f
  obtain ⟨H, -⟩ := exists_homotopy_id_inl_comp_proj f
  have hfree : (freeEnd f).Homotopic ((inl : C(Y, f.AttachingMappingCylinder)).comp f) :=
    ContinuousMap.Homotopic.comp ⟨H⟩ (ContinuousMap.Homotopic.refl (freeEnd f))
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨{ toFun := freeEnd e.toFun
              invFun := e.invFun.comp (AttachingMappingCylinder.proj e.toFun)
              left_inv := e.left_inv
              right_inv := ?_ }, rfl⟩
    have h1 : ((freeEnd e.toFun).comp
          (e.invFun.comp (AttachingMappingCylinder.proj e.toFun))).Homotopic
        (((inl : C(Y, e.toFun.AttachingMappingCylinder)).comp e.toFun).comp
          (e.invFun.comp (AttachingMappingCylinder.proj e.toFun))) :=
      ContinuousMap.Homotopic.comp hfree (ContinuousMap.Homotopic.refl _)
    have h2 : (((inl : C(Y, e.toFun.AttachingMappingCylinder)).comp e.toFun).comp
          (e.invFun.comp (AttachingMappingCylinder.proj e.toFun))).Homotopic
        ((inl : C(Y, e.toFun.AttachingMappingCylinder)).comp
          (AttachingMappingCylinder.proj e.toFun)) := by
      exact ContinuousMap.Homotopic.comp
        (ContinuousMap.Homotopic.refl (inl : C(Y, e.toFun.AttachingMappingCylinder)))
        (ContinuousMap.Homotopic.comp e.right_inv
          (ContinuousMap.Homotopic.refl (AttachingMappingCylinder.proj e.toFun)))
    exact (h1.trans h2).trans ⟨H.symm⟩
  · rintro ⟨e, he⟩
    exact ⟨e.trans p, by
      show p.toFun.comp e.toFun = f
      rw [he, hp]
      rfl⟩

end Cylinder

end AdjunctionSpace.Sanity
