/-
Tests for `Canon.Surface.SimpleElements`.
-/
import Canon.Surface.SimpleElements
import Canon.Surface.SimpleElement.Sanity

/-!
# Tests for the set of simple elements

* The notion of the source: an element lies in the set exactly when it is not the identity and
  the closed curve of one of its loops is homotopic, as a map of the circle, to an embedded
  circle; equivalently when it lies in the conjugacy class of an embedded circle.
* General properties: the identity is not in the set; the set is carried to itself by inversion
  and conjugation, and the change of base point and homeomorphisms carry the sets to each other;
  it is empty in a simply connected space.
* The base point need not lie on a simple closed curve (the circle with a whisker).
* The circle: the set consists of the two generators.
* The torus: the set consists of the elements with coprime winding numbers; a power `g ^ k` of
  one of its elements lies in it only for `k = ±1`, and every element of the group is a power of
  one of its elements.
* The plane with two punctures: a figure eight is not the identity, is not a proper power, and
  is not in the set.
* Closed surfaces: on the standard surface of genus `g`, so in genus two and more, the loop
  around a hole is in the set; a closed surface has a simple element exactly when its genus is
  positive.
-/

namespace Surface.SimpleElementsSanity

open Topology FundamentalGroup Surface.SimpleElementSanity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The notion of the source -/

/-- Membership is the predicate `Surface.IsSimpleElement`. -/
theorem mem_simpleElements_iff_isSimpleElement {x₀ : X} (g : FundamentalGroup X x₀) :
    g ∈ simpleElements x₀ ↔ IsSimpleElement g :=
  Iff.rfl

/-- The words of the source: `g` is simple when `g ≠ 1` and a loop `p` representing `g`, seen as
the closed curve `ℓ` with `p t = ℓ (exp (2πit))`, is homotopic through closed curves, with no
condition on base points, to a simple closed curve `γ`, an embedding of the circle. -/
theorem mem_simpleElements_iff_exists_homotopic {x₀ : X} (g : FundamentalGroup X x₀) :
    g ∈ simpleElements x₀ ↔ g ≠ 1 ∧ ∃ (p : Path x₀ x₀) (ℓ γ : C(Circle, X)),
      g = fromPath (Path.Homotopic.Quotient.mk p) ∧
        (∀ t : unitInterval, p t = ℓ (Circle.exp (2 * Real.pi * t))) ∧ ℓ.Homotopic γ ∧
        IsEmbedding γ :=
  Iff.rfl

/-- An element is simple exactly when it is not the identity and lies in the conjugacy class of
the fundamental group determined by an embedded circle. -/
theorem mem_simpleElements_iff_representsLoop {x₀ : X} (g : FundamentalGroup X x₀) :
    g ∈ simpleElements x₀ ↔ g ≠ 1 ∧ ∃ γ : C(Circle, X), IsEmbedding γ ∧ RepresentsLoop g γ :=
  isSimpleElement_iff_representsLoop g

/-- The simple elements are the classes of the simple closed curves, subsets of the space, that
are not contractible: each simple element is represented by a parametrisation of such a
curve. -/
theorem exists_isSimpleClosedCurve_of_mem_simpleElements {x₀ : X} {g : FundamentalGroup X x₀}
    (h : g ∈ simpleElements x₀) :
    ∃ γ : C(Circle, X), RepresentsLoop g γ ∧ IsSimpleClosedCurve (Set.range γ) ∧
      ¬ IsContractibleCurve (Set.range γ) :=
  exists_isSimpleClosedCurve_of_isSimpleElement h

/-- In a path-connected space every simple closed curve that is not contractible is the curve of
a simple element, at every base point. -/
theorem exists_mem_simpleElements_of_isSimpleClosedCurve [PathConnectedSpace X] (x₀ : X)
    {C : Set X} (hC : IsSimpleClosedCurve C) (hC' : ¬ IsContractibleCurve C) :
    ∃ g ∈ simpleElements x₀, ∃ γ : C(Circle, X), RepresentsLoop g γ ∧ Set.range γ = C := by
  obtain ⟨g, γ, hg, hγ, hr⟩ := exists_isSimpleElement_of_isSimpleClosedCurve x₀ hC hC'
  exact ⟨g, hg, γ, hγ, hr⟩

/-! ### General properties -/

/-- The identity is not a simple element. -/
theorem one_notMem_simpleElements (x₀ : X) : (1 : FundamentalGroup X x₀) ∉ simpleElements x₀ :=
  not_isSimpleElement_one x₀

/-- The set of simple elements is carried to itself by inversion. -/
theorem inv_mem_simpleElements_iff {x₀ : X} (g : FundamentalGroup X x₀) :
    g⁻¹ ∈ simpleElements x₀ ↔ g ∈ simpleElements x₀ :=
  isSimpleElement_inv_iff g

/-- The set of simple elements is carried to itself by every conjugation: it is a union of
conjugacy classes. -/
theorem conj_mem_simpleElements_iff {x₀ : X} (a g : FundamentalGroup X x₀) :
    a * g * a⁻¹ ∈ simpleElements x₀ ↔ g ∈ simpleElements x₀ :=
  isSimpleElement_conj_iff a g

/-- The change of base point along a path carries the simple elements at one base point onto
the simple elements at the other. -/
theorem image_mulEquivOfPath_simpleElements {x₀ x₁ : X} (p : Path x₀ x₁) :
    fundamentalGroupMulEquivOfPath p '' simpleElements x₀ = simpleElements x₁ := by
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact (isSimpleElement_mulEquivOfPath_iff p h).2 hh
  · intro hg
    refine ⟨(fundamentalGroupMulEquivOfPath p).symm g, ?_, MulEquiv.apply_symm_apply _ g⟩
    have h1 := isSimpleElement_mulEquivOfPath_iff p ((fundamentalGroupMulEquivOfPath p).symm g)
    rw [MulEquiv.apply_symm_apply] at h1
    exact h1.1 hg

/-- A homeomorphism preserves and reflects simple elements. -/
theorem map_homeomorph_mem_simpleElements_iff (e : X ≃ₜ Y) {x₀ : X} (g : FundamentalGroup X x₀) :
    FundamentalGroup.map (e : C(X, Y)) x₀ g ∈ simpleElements (e x₀) ↔ g ∈ simpleElements x₀ :=
  isSimpleElement_map_homeomorph_iff e g

/-- A simply connected space has no simple element. -/
theorem simpleElements_eq_empty_of_simplyConnectedSpace [SimplyConnectedSpace X] (x₀ : X) :
    simpleElements x₀ = ∅ :=
  Set.eq_empty_of_forall_notMem fun g => not_isSimpleElement_of_simplyConnectedSpace g

/-- The plane has no simple element, although it has simple closed curves: they are all
contractible. -/
theorem simpleElements_complex_eq_empty : simpleElements (0 : ℂ) = ∅ :=
  simpleElements_eq_empty_of_simplyConnectedSpace 0

/-! ### Base points off the curve -/

/-- The simple closed curve need not pass through the base point.  In the circle with a whisker,
the unit circle of the plane with the segment from `1` to `2` attached, no embedded circle passes
through the tip `2` of the whisker; still the fundamental group based at the tip has a simple
element. -/
theorem exists_mem_simpleElements_circle_with_whisker :
    ∃ (x₀ : {z : ℂ | ‖z‖ = 1 ∨ z.im = 0 ∧ 1 ≤ z.re ∧ z.re ≤ 2})
      (g : FundamentalGroup {z : ℂ | ‖z‖ = 1 ∨ z.im = 0 ∧ 1 ≤ z.re ∧ z.re ≤ 2} x₀),
      (x₀ : ℂ) = 2 ∧ g ∈ simpleElements x₀ :=
  let ⟨x₀, g, h1, h2, _⟩ := exists_isSimpleElement_circle_with_whisker
  ⟨x₀, g, h1, h2⟩

/-! ### The circle -/

/-- On the circle the simple elements are the two generators of the fundamental group, the
elements of winding number `1` and `-1`. -/
theorem mem_simpleElements_circle_iff {z : Circle} (g : FundamentalGroup Circle z) :
    g ∈ simpleElements z ↔ Circle.fundamentalGroupEquiv z g = Multiplicative.ofAdd 1 ∨
      Circle.fundamentalGroupEquiv z g = Multiplicative.ofAdd (-1) :=
  isSimpleElement_circle_iff g

/-- The class of the loop that runs `k` times around the circle is simple exactly when `k = 1`
or `k = -1`. -/
theorem circle_loop_mem_simpleElements_iff (a : ℝ) (k : ℤ) :
    fromPath (Path.Homotopic.Quotient.mk (Circle.loop a k)) ∈ simpleElements (Circle.exp a) ↔
      k = 1 ∨ k = -1 :=
  isSimpleElement_circle_loop_iff a k

/-- The class of the loop running twice around the circle is not simple, although it is not the
identity and is the square of a simple element. -/
theorem circle_loop_two_notMem_simpleElements :
    fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 2)) ∉ simpleElements (Circle.exp 0) :=
  not_isSimpleElement_circle_loop_two

/-- The circle has exactly two simple elements. -/
theorem ncard_simpleElements_circle (z : Circle) : (simpleElements z).ncard = 2 := by
  have h : simpleElements z = {(Circle.fundamentalGroupEquiv z).symm (Multiplicative.ofAdd 1),
      (Circle.fundamentalGroupEquiv z).symm (Multiplicative.ofAdd (-1))} := by
    ext g
    rw [mem_simpleElements_circle_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      MulEquiv.eq_symm_apply, MulEquiv.eq_symm_apply]
  rw [h, Set.ncard_pair]
  intro h1
  exact absurd (Multiplicative.ofAdd.injective ((Circle.fundamentalGroupEquiv z).symm.injective h1))
    (by decide)

/-! ### The torus -/

/-- On the torus `Circle × Circle` the simple elements are the elements whose winding numbers
around the two circle factors are coprime. -/
theorem mem_simpleElements_torus_iff {x₀ : Circle × Circle}
    (g : FundamentalGroup (Circle × Circle) x₀) :
    g ∈ simpleElements x₀ ↔ IsCoprime
      (Multiplicative.toAdd (Circle.fundamentalGroupEquiv x₀.1
        (FundamentalGroup.map ContinuousMap.fst x₀ g)))
      (Multiplicative.toAdd (Circle.fundamentalGroupEquiv x₀.2
        (FundamentalGroup.map ContinuousMap.snd x₀ g))) :=
  isSimpleElement_torus_iff g

/-- The class of the closed curve `z ↦ (z ^ 2, 1)` on the torus, which runs twice around the
meridian, is not simple. -/
theorem torus_meridian_twice_notMem_simpleElements :
    fromPath (Path.Homotopic.Quotient.mk (circleLoop
      (⟨fun z : Circle => (z ^ (2 : ℤ), z ^ (0 : ℤ)), Torus.continuous_slopeMap 2 0⟩ :
        C(Circle, Circle × Circle)))) ∉
      simpleElements ((1 : Circle) ^ (2 : ℤ), (1 : Circle) ^ (0 : ℤ)) :=
  not_isSimpleElement_torus_meridian_twice

/-- On the torus, the power `g ^ k` of a simple element `g` is simple only for `k = 1` and
`k = -1`: the set of simple elements is not closed under powers. -/
theorem zpow_mem_simpleElements_torus_iff {x₀ : Circle × Circle}
    {g : FundamentalGroup (Circle × Circle) x₀} (h : g ∈ simpleElements x₀) (k : ℤ) :
    g ^ k ∈ simpleElements x₀ ↔ k = 1 ∨ k = -1 :=
  isSimpleElement_torus_zpow_iff h k

/-- Every element of the fundamental group of the torus is a power of a simple element. -/
theorem exists_mem_simpleElements_pow_eq_torus {x₀ : Circle × Circle}
    (g : FundamentalGroup (Circle × Circle) x₀) :
    ∃ s ∈ simpleElements x₀, ∃ k : ℕ, g = s ^ k := by
  obtain ⟨s, k, hs, hk⟩ := exists_isSimpleElement_pow_eq_torus g
  exact ⟨s, hs, k, hk⟩

/-! ### The plane with two punctures -/

/-- The fundamental group of the plane with two punctures has an element that is not the
identity, is not a proper power, and still is not simple: a figure eight around the two
punctures. -/
theorem exists_notMem_simpleElements_twice_punctured_plane (x₀ : {z : ℂ // z ≠ -1 ∧ z ≠ 1}) :
    ∃ g : FundamentalGroup {z : ℂ // z ≠ -1 ∧ z ≠ 1} x₀, g ≠ 1 ∧
      (∀ (h : FundamentalGroup {z : ℂ // z ≠ -1 ∧ z ≠ 1} x₀) (k : ℕ), g = h ^ k → k = 1) ∧
        g ∉ simpleElements x₀ :=
  exists_not_isSimpleElement_twice_punctured_plane x₀

/-! ### Closed surfaces -/

/-- On the standard closed surface of genus `g`, in particular in genus two and more, the class
of the loop around the `i`-th hole is a simple element. -/
theorem standard_hole_mem_simpleElements (g : ℕ) (i : Fin g) :
    fromPath (Path.Homotopic.Quotient.mk (circleLoop (holeLoop g i))) ∈
      simpleElements (holeLoop g i 1) :=
  isSimpleElement_standard_hole g i

/-- A closed orientable surface has a simple element exactly when its genus is positive. -/
theorem exists_simpleElements_nonempty_iff_of_isOfType {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : IsOfType S g 0 0) : (∃ x₀ : S, (simpleElements x₀).Nonempty) ↔ 0 < g := by
  constructor
  · rintro ⟨x₀, s, hs⟩
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · exact absurd hs (not_isSimpleElement_of_isOfType_zero h s)
    · exact hg
  · intro hg
    obtain ⟨x₀, s, hs⟩ := exists_isSimpleElement_of_isOfType hg h
    exact ⟨x₀, s, hs⟩

end Surface.SimpleElementsSanity
