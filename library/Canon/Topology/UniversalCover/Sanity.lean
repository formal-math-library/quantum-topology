/-
Sanity checks for universal coverings.
-/
import Canon.Topology.UniversalCover
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Sanity checks for `IsUniversalCovering`

Examples: the real line over the circle, the exponential maps onto the unit circle and onto the
punctured plane, the identity of a simply connected space such as the 2-sphere.  Properties: the
image is the path component of the base point, so the map is onto a path-connected base; any
point of the total space may serve as base point; a universal covering exists over a
path-connected, locally path-connected, semilocally simply connected space; it factors uniquely
through every pointed covering of the base, so that evaluation at the base point identifies the
maps over the base into a covering space with the fibre of that covering space; two universal
coverings of a locally path-connected pointed space are related by a unique homeomorphism over
the base matching the base points; the covering transformations act simply transitively on the
fibre over the base point, their orbits are the fibres, and they form a group anti-isomorphic
to the fundamental group of the base; the fibre over the base point is in bijection with that
group.  Non-examples: the identity and the double covering of the circle, the power maps of the
punctured plane, the map winding the unit interval once around the circle, and a base point
that is not mapped to the base point.
-/

namespace IsUniversalCovering

open scoped Topology

universe u

variable {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  {p : E → X} {p' : E' → X} {e₀ : E} {e₀' : E'} {x₀ : X}

/-! ### Immediate consequences of the definition -/

/-- A universal covering is a covering map. -/
theorem isCoveringMap (h : IsUniversalCovering p e₀ x₀) : IsCoveringMap p :=
  h.1

/-- The total space of a universal covering is simply connected. -/
theorem simplyConnectedSpace (h : IsUniversalCovering p e₀ x₀) : SimplyConnectedSpace E :=
  h.2.1

/-- A universal covering maps the base point to the base point. -/
theorem map_base (h : IsUniversalCovering p e₀ x₀) : p e₀ = x₀ :=
  h.2.2

/-- Any point of the total space may serve as base point: a universal covering of `(X, x₀)` is
also a universal covering of `(X, p e₁)` with base point `e₁`. -/
theorem of_basePoint (h : IsUniversalCovering p e₀ x₀) (e₁ : E) :
    IsUniversalCovering p e₁ (p e₁) :=
  ⟨h.1, h.2.1, rfl⟩

/-- The image of a universal covering of `(X, x₀)` is the path component of `x₀`. -/
theorem range_eq_pathComponent (h : IsUniversalCovering p e₀ x₀) :
    Set.range p = pathComponent x₀ := by
  have := h.2.1
  rw [← h.2.2]
  exact h.1.range_eq_pathComponent e₀

/-- A universal covering of a path-connected space is onto. -/
theorem surjective [PathConnectedSpace X] (h : IsUniversalCovering p e₀ x₀) :
    Function.Surjective p :=
  haveI := h.2.1
  h.1.surjective_of_pathConnectedSpace

/-! ### Examples -/

/-- A homeomorphism from a simply connected space is a universal covering. -/
theorem of_homeomorph [SimplyConnectedSpace E] (e : E ≃ₜ X) (e₀ : E) :
    IsUniversalCovering e e₀ (e e₀) :=
  ⟨e.isCoveringMap, inferInstance, rfl⟩

/-- The identity map of a space is a universal covering exactly when the space is simply
connected. -/
theorem id_iff (x : X) : IsUniversalCovering (id : X → X) x x ↔ SimplyConnectedSpace X :=
  ⟨fun h => h.2.1, fun _ => of_homeomorph (Homeomorph.refl X) x⟩

/-- The 2-sphere is its own universal covering space. -/
theorem id_sphere_two (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsUniversalCovering (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x x :=
  (id_iff x).2 (EuclideanSpace.simplyConnectedSpace_sphere le_rfl)

/-- The quotient map from the real line onto the circle `ℝ / ℤ a` is a universal covering. -/
theorem addCircle_coe (a t : ℝ) : IsUniversalCovering ((↑) : ℝ → AddCircle a) t (t : AddCircle a) :=
  ⟨AddCircle.isCoveringMap_coe a, inferInstance, rfl⟩

/-- The exponential map from the real line onto the unit circle is a universal covering. -/
theorem circle_exp (t : ℝ) : IsUniversalCovering Circle.exp t (Circle.exp t) :=
  ⟨Circle.isCoveringMap_exp, inferInstance, rfl⟩

/-- The exponential map from the complex plane onto the punctured plane is a universal covering
of the punctured plane with base point `1`. -/
theorem complex_exp :
    IsUniversalCovering
      (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {w : ℂ // w ≠ 0})) 0
      ⟨1, one_ne_zero⟩ :=
  ⟨Complex.isCoveringMap_exp, inferInstance, Subtype.ext Complex.exp_zero⟩

/-- The inclusion of a point in the discrete space with two points is a universal covering of
that pointed space: over a base that is not path-connected a universal covering is not onto. -/
theorem const_unit_bool : IsUniversalCovering (fun _ : Unit => true) () true :=
  ⟨IsCoveringMap.of_discreteTopology _, inferInstance, rfl⟩

/-! ### The universal property, uniqueness, and the fibres -/

/-- Existence: a path-connected and locally path-connected space in which every point has a
neighbourhood whose loops based at the point are null-homotopic in the whole space has a
universal covering at each base point. -/
theorem exists_of_semilocallySimplyConnected {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x))
    (x₀ : X) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X) (e₀ : E), IsUniversalCovering p e₀ x₀ := by
  obtain ⟨E, tE, p, hp, hsurj, hsc⟩ :=
    (SemilocallySimplyConnected.of_loops hX).exists_isCoveringMap_simplyConnectedSpace
  obtain ⟨e₀, he₀⟩ := hsurj x₀
  exact ⟨E, tE, p, e₀, hp, hsc, he₀⟩

/-- The universal property: a universal covering of `(X, x₀)` factors uniquely through every
covering map `q : Y → X`, once a point `y₀` over `x₀` is prescribed as the image of the base
point. -/
theorem existsUnique_lift (h : IsUniversalCovering p e₀ x₀) [LocallyPathConnectedSpace E]
    {Y : Type*} [TopologicalSpace Y] {q : Y → X} (hq : IsCoveringMap q) (y₀ : Y)
    (h₀ : q y₀ = x₀) : ∃! f : C(E, Y), f e₀ = y₀ ∧ q ∘ f = p :=
  haveI := h.2.1
  hq.existsUnique_continuousMap_lifts ⟨p, h.1.continuous⟩ e₀ y₀ (h₀.trans h.2.2.symm)

/-- The universal covering space of a locally path-connected pointed space is unique up to a
unique isomorphism. -/
theorem existsUnique_homeomorph [LocallyPathConnectedSpace X] (h : IsUniversalCovering p e₀ x₀)
    (h' : IsUniversalCovering p' e₀' x₀) : ∃! φ : E ≃ₜ E', p' ∘ φ = p ∧ φ e₀ = e₀' := by
  have := h.2.1
  have := h'.2.1
  have := h.1.locallyPathConnectedSpace
  have := h'.1.locallyPathConnectedSpace
  obtain ⟨φ, hφ, hφ₀⟩ :=
    h.1.exists_homeomorph_of_simplyConnected h'.1 e₀ e₀' (h.2.2.trans h'.2.2.symm)
  refine ⟨φ, ⟨hφ, hφ₀⟩, fun ψ hψ => Homeomorph.ext fun a => ?_⟩
  exact congrFun (h'.1.eq_of_comp_eq ψ.continuous φ.continuous (hψ.1.trans hφ.symm) e₀
    (hψ.2.trans hφ₀.symm)) a

/-- The total space does not depend on the base points: two universal coverings of a
path-connected, locally path-connected space, at any base points, are homeomorphic over the
base. -/
theorem exists_homeomorph [PathConnectedSpace X] [LocallyPathConnectedSpace X] {x₁ : X}
    (h : IsUniversalCovering p e₀ x₀) (h' : IsUniversalCovering p' e₀' x₁) :
    ∃ φ : E ≃ₜ E', p' ∘ φ = p := by
  obtain ⟨e₁', he₁'⟩ := h'.surjective x₀
  obtain ⟨φ, ⟨hφ, -⟩, -⟩ := h.existsUnique_homeomorph (e₀' := e₁') ⟨h'.1, h'.2.1, he₁'⟩
  exact ⟨φ, hφ⟩

/-- The fibre functor is represented by the universal covering space: for a covering space `Y`
of `X`, evaluation at the base point is a bijection from the maps `E → Y` over `X` onto the
fibre of `Y` over `x₀`. -/
theorem bijOn_eval (h : IsUniversalCovering p e₀ x₀) [LocallyPathConnectedSpace E]
    {Y : Type*} [TopologicalSpace Y] {q : Y → X} (hq : IsCoveringMap q) :
    Set.BijOn (fun f : C(E, Y) => f e₀) {f | q ∘ f = p} (q ⁻¹' {x₀}) := by
  refine ⟨fun f hf => (congrFun hf e₀).trans h.2.2, fun f hf g hg hfg => ?_, fun y hy => ?_⟩
  · obtain ⟨k, -, hk⟩ := h.existsUnique_lift hq (f e₀) ((congrFun hf e₀).trans h.2.2)
    exact (hk f ⟨rfl, hf⟩).trans (hk g ⟨hfg.symm, hg⟩).symm
  · obtain ⟨k, ⟨hk₀, hk⟩, -⟩ := h.existsUnique_lift hq y hy
    exact ⟨k, hk, hk₀⟩

/-- The covering transformations of a universal covering of a locally path-connected pointed
space act simply transitively on the fibre over the base point. -/
theorem existsUnique_deck [LocallyPathConnectedSpace X] (h : IsUniversalCovering p e₀ x₀)
    {e₁ : E} (h₁ : p e₁ = x₀) : ∃! φ : E ≃ₜ E, p ∘ φ = p ∧ φ e₀ = e₁ :=
  h.existsUnique_homeomorph ⟨h.1, h.2.1, h₁⟩

/-- Two points of the total space of a universal covering of a locally path-connected space
have the same image exactly when a covering transformation carries one to the other: a
path-connected base is the space of orbits of the covering transformations. -/
theorem map_eq_iff_exists_deck [LocallyPathConnectedSpace X] (h : IsUniversalCovering p e₀ x₀)
    (a b : E) : p a = p b ↔ ∃ φ : E ≃ₜ E, p ∘ φ = p ∧ φ a = b := by
  constructor
  · intro hab
    obtain ⟨φ, hφ, -⟩ :=
      (h.of_basePoint a).existsUnique_homeomorph (e₀' := b) ⟨h.1, h.2.1, hab.symm⟩
    exact ⟨φ, hφ⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact (congrFun hφ a).symm

/-- The covering transformations of a universal covering of a locally path-connected pointed
space `(X, x₀)` form a group anti-isomorphic to the fundamental group of `X` at `x₀`: a covering
transformation `φ` goes to the class of the image under `p` of any path from `e₀` to `φ e₀`.
The opposite group appears because the product `a * b` of loop classes is `b` followed by `a`,
while `φ * ψ` is `φ ∘ ψ`; with loops multiplied in the order of travel this is an isomorphism. -/
theorem exists_deck_mulEquiv_fundamentalGroup [LocallyPathConnectedSpace X]
    (h : IsUniversalCovering p e₀ x₀) :
    ∃ (D : Subgroup (E ≃ₜ E)) (Φ : D ≃* (FundamentalGroup X x₀)ᵐᵒᵖ),
      (∀ φ : E ≃ₜ E, φ ∈ D ↔ p ∘ φ = p) ∧
      ∀ (φ : D) (γ : Path e₀ ((φ : E ≃ₜ E) e₀)) (ℓ : Path x₀ x₀),
        (∀ t, ℓ t = p (γ t)) → (Φ φ).unop = FundamentalGroup.fromPath ⟦ℓ⟧ := by
  obtain ⟨hcov, hsc, rfl⟩ := h
  have := hcov.locallyPathConnectedSpace
  exact hcov.exists_deck_mulEquiv_fundamentalGroup e₀

/-- The fibre of a universal covering of `(X, x₀)` over `x₀` is in bijection with the
fundamental group of `X` at `x₀`: the class of the image under `p` of a path from `e₀` to a
point `e₁` of the fibre corresponds to `e₁`. -/
theorem exists_fundamentalGroup_equiv_fiber (h : IsUniversalCovering p e₀ x₀) :
    ∃ Ψ : FundamentalGroup X x₀ ≃ p ⁻¹' {x₀},
      ∀ (e₁ : E) (γ : Path e₀ e₁) (ℓ : Path x₀ x₀), (∀ t, ℓ t = p (γ t)) →
        (Ψ (FundamentalGroup.fromPath ⟦ℓ⟧) : E) = e₁ :=
  haveI := h.2.1
  ⟨Equiv.ofBijective _ (h.1.monodromy_bijective_of_simplyConnected ⟨e₀, h.2.2⟩),
    fun _ γ ℓ hℓ => h.1.monodromy_mk_eq_of_forall_eq ⟨e₀, h.2.2⟩ γ ℓ hℓ⟩

/-! ### Non-examples -/

/-- The identity of the circle is a covering map onto the circle, but not a universal covering:
the circle is not simply connected. -/
theorem not_id_addCircle (a : ℝ) [Fact (0 < a)] (x : AddCircle a) :
    ¬ IsUniversalCovering (id : AddCircle a → AddCircle a) x x := fun h =>
  AddCircle.not_simplyConnectedSpace a h.2.1

/-- The double covering of the circle is not a universal covering. -/
theorem not_two_nsmul_addCircle (a : ℝ) [Fact (0 < a)] (x : AddCircle a) :
    ¬ IsUniversalCovering (fun x : AddCircle a => 2 • x) x (2 • x) := fun h =>
  AddCircle.not_simplyConnectedSpace a h.2.1

/-- The punctured plane is not simply connected: the fibre of the exponential map over `1`
has more than one point. -/
theorem not_simplyConnectedSpace_puncturedPlane : ¬ SimplyConnectedSpace {w : ℂ // w ≠ 0} := by
  intro hsc
  obtain ⟨e, -⟩ := complex_exp.exists_fundamentalGroup_equiv_fiber
  have hsub := e.symm.subsingleton
  have h1 : (⟨0, Subtype.ext Complex.exp_zero⟩ :
      (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {w : ℂ // w ≠ 0})) ⁻¹'
        {⟨1, one_ne_zero⟩}) = ⟨2 * Real.pi * Complex.I, Subtype.ext Complex.exp_two_pi_mul_I⟩ :=
    hsub.elim _ _
  have h2 : (0 : ℂ) = 2 * Real.pi * Complex.I := congrArg Subtype.val h1
  simp [Real.pi_ne_zero] at h2

/-- The `n`-th power map of the punctured plane, a covering map for `n ≥ 1`, is not a universal
covering. -/
theorem not_pow_puncturedPlane (n : ℕ) (z : {w : ℂ // w ≠ 0}) :
    ¬ IsUniversalCovering
      (fun z : {w : ℂ // w ≠ 0} => (⟨(z : ℂ) ^ n, pow_ne_zero n z.2⟩ : {w : ℂ // w ≠ 0})) z
      ⟨(z : ℂ) ^ n, pow_ne_zero n z.2⟩ :=
  fun h => not_simplyConnectedSpace_puncturedPlane h.2.1

/-- The quotient map from the real line onto the circle, with base point `0`, is not a universal
covering of the circle with base point `1 / 2`: the base point must go to the base point. -/
theorem not_addCircle_coe_of_ne :
    ¬ IsUniversalCovering ((↑) : ℝ → AddCircle (1 : ℝ)) 0 ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  intro h
  have h1 : ((0 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := h.2.2
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨n, hn⟩ := h1
  rw [zsmul_eq_mul, mul_one, sub_zero] at hn
  have h2 : (0 : ℝ) < n := by rw [hn]; norm_num
  have h3 : (n : ℝ) < 1 := by rw [hn]; norm_num
  have h4 : 0 < n := by exact_mod_cast h2
  have h5 : n < 1 := by exact_mod_cast h3
  omega

/-- The map winding the unit interval once around the circle is continuous and onto, and the
unit interval is simply connected, but it is not a covering map, hence not a universal
covering: its fibres are finite while the fundamental group of the circle is infinite. -/
theorem not_unitInterval_addCircle (t₀ : unitInterval) :
    ¬ IsUniversalCovering (fun t : unitInterval => ((t : ℝ) : AddCircle (1 : ℝ))) t₀
      ((t₀ : ℝ) : AddCircle (1 : ℝ)) := fun h => by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨e, -⟩ :=
    (h.of_basePoint ⟨1 / 2, by norm_num, by norm_num⟩).exists_fundamentalGroup_equiv_fiber
  obtain ⟨x, hx⟩ : ∃ x : AddCircle (1 : ℝ), x = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := ⟨_, rfl⟩
  change FundamentalGroup (AddCircle (1 : ℝ)) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≃
    (fun t : unitInterval => ((t : ℝ) : AddCircle (1 : ℝ))) ⁻¹'
      {((1 / 2 : ℝ) : AddCircle (1 : ℝ))} at e
  rw [← hx] at e
  have hfib : ∀ a : unitInterval, ((a : ℝ) : AddCircle (1 : ℝ)) = x → (a : ℝ) = 1 / 2 := by
    intro a ha
    rw [hx, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at ha
    obtain ⟨n, hn⟩ := ha
    rw [zsmul_eq_mul, mul_one] at hn
    have h1 : (n : ℝ) < 1 := by linarith [a.2.2]
    have h2 : (-1 : ℝ) < n := by linarith [a.2.1]
    have h3 : n < 1 := by exact_mod_cast h1
    have h4 : -1 < n := by exact_mod_cast h2
    have h5 : n = 0 := by omega
    rw [h5] at hn
    simp only [Int.cast_zero] at hn
    linarith
  have hsub : Subsingleton ((fun t : unitInterval => ((t : ℝ) : AddCircle (1 : ℝ))) ⁻¹' {x}) :=
    ⟨fun a b => Subtype.ext (Subtype.ext ((hfib a.1 a.2).trans (hfib b.1 b.2).symm))⟩
  have hsub' : Subsingleton (FundamentalGroup (AddCircle (1 : ℝ)) x) := e.subsingleton
  have h6 := (AddCircle.fundamentalGroupEquiv (1 : ℝ) x).symm.injective
    (hsub'.elim ((AddCircle.fundamentalGroupEquiv (1 : ℝ) x).symm (Multiplicative.ofAdd 1))
      ((AddCircle.fundamentalGroupEquiv (1 : ℝ) x).symm (Multiplicative.ofAdd 0)))
  exact one_ne_zero (Multiplicative.ofAdd.injective h6)

end IsUniversalCovering
