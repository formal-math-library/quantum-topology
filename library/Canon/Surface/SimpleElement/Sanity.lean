/-
Tests for `Canon.Surface.SimpleElement`.
-/
import Canon.Surface.SimpleElement
import Canon.Surface.Curve
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.Surface.SimpleLoopTorus
import Canon.Lemmas.Surface.SimpleLoopTwoPoints
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Topology.CircleWhisker

/-!
# Tests for simple elements of the fundamental group

* Conjugacy classes: an element is simple exactly when it is non-trivial and lies in the
  conjugacy class determined by an embedded circle (`FundamentalGroup.RepresentsLoop`).
* Base points off the curve: in the circle with a whisker, based at the tip of the whisker, there
  is a simple element although no embedded circle passes through the base point.
* General properties: the identity is not simple; invariance under inversion, conjugation, change
  of base point and homeomorphisms; simply connected spaces, the plane among them, have no simple
  element.
* Simple closed curves: the simple elements are the classes of the simple closed curves that are
  not contractible.
* The circle: the simple elements are exactly the two generators.
* The torus: the simple elements are exactly the elements with coprime winding numbers; a proper
  power is never simple, and every element is a power of a simple element.
* The plane with two punctures: a closed curve whose class is simple does not wind in opposite
  directions around the two punctures; a figure eight is a non-trivial element, not a proper
  power, that is not simple.
* Closed surfaces: the surface of genus `g` has simple elements exactly when `g > 0`.
-/

namespace Surface.SimpleElementSanity

open Topology FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Conjugacy classes of closed curves -/

/-- An element is simple exactly when it is non-trivial and lies in the conjugacy class of the
fundamental group determined by an embedded circle: the change of base point along some path
from the base point to the circle carries it to the class of the loop around the circle. -/
theorem isSimpleElement_iff_representsLoop {x₀ : X} (g : FundamentalGroup X x₀) :
    IsSimpleElement g ↔ g ≠ 1 ∧ ∃ γ : C(Circle, X), IsEmbedding γ ∧ RepresentsLoop g γ := by
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨p, ℓ, γ, hg, hp, hℓ, hγ⟩
    exact ⟨γ, hγ, representsLoop_iff_exists_homotopic.2 ⟨p, ℓ, hg, hp, hℓ⟩⟩
  · rintro ⟨γ, hγ, hg⟩
    obtain ⟨p, ℓ, hg', hp, hℓ⟩ := representsLoop_iff_exists_homotopic.1 hg
    exact ⟨p, ℓ, γ, hg', hp, hℓ, hγ⟩

/-- The class of a closed curve that is freely homotopic to an embedded circle, but not to a
constant curve, is simple. -/
theorem isSimpleElement_of_homotopic {ℓ γ : C(Circle, X)} (h : ℓ.Homotopic γ)
    (hγ : IsEmbedding γ) (hn : ¬ ℓ.Nullhomotopic) :
    IsSimpleElement (fromPath (Path.Homotopic.Quotient.mk (circleLoop ℓ))) :=
  ⟨fun h1 => hn ((representsLoop_circleClass ℓ).eq_one_iff_nullhomotopic.1 h1), circleLoop ℓ, ℓ, γ,
    rfl, fun _ => rfl, h, hγ⟩

/-- The class of a based loop whose closed curve is an embedded circle that is not homotopic to
a constant curve is simple. -/
theorem isSimpleElement_of_isEmbedding {γ : C(Circle, X)} (hγ : IsEmbedding γ)
    (hn : ¬ γ.Nullhomotopic) :
    IsSimpleElement (fromPath (Path.Homotopic.Quotient.mk (circleLoop γ))) :=
  isSimpleElement_of_homotopic (ContinuousMap.Homotopic.refl γ) hγ hn

/-! ### General properties -/

/-- The identity element is never simple. -/
theorem not_isSimpleElement_one (x₀ : X) : ¬ IsSimpleElement (1 : FundamentalGroup X x₀) :=
  fun h => h.1 rfl

/-- An element is simple exactly when it is represented, up to free homotopy, by an embedded
circle that is not null-homotopic. -/
theorem isSimpleElement_iff_not_nullhomotopic {x₀ : X} (g : FundamentalGroup X x₀) :
    IsSimpleElement g ↔
      ∃ γ : C(Circle, X), IsEmbedding γ ∧ ¬ γ.Nullhomotopic ∧ RepresentsLoop g γ := by
  rw [isSimpleElement_iff_representsLoop]
  constructor
  · rintro ⟨hne, γ, hγ, hg⟩
    exact ⟨γ, hγ, fun hn => hne (hg.eq_one_iff_nullhomotopic.2 hn), hg⟩
  · rintro ⟨γ, hγ, hn, hg⟩
    exact ⟨fun h1 => hn (hg.eq_one_iff_nullhomotopic.1 h1), γ, hγ, hg⟩

/-- Conjugates of simple elements are simple. -/
theorem isSimpleElement_conj {x₀ : X} {g : FundamentalGroup X x₀} (h : IsSimpleElement g)
    (a : FundamentalGroup X x₀) : IsSimpleElement (a * g * a⁻¹) := by
  obtain ⟨hne, γ, hγ, hg⟩ := (isSimpleElement_iff_representsLoop g).1 h
  refine (isSimpleElement_iff_representsLoop _).2 ⟨fun h1 => hne ?_, γ, hγ, hg.conj a⟩
  rw [mul_inv_eq_one] at h1
  exact mul_left_cancel (h1.trans (mul_one a).symm)

/-- Being simple is invariant under conjugation. -/
theorem isSimpleElement_conj_iff {x₀ : X} (a g : FundamentalGroup X x₀) :
    IsSimpleElement (a * g * a⁻¹) ↔ IsSimpleElement g := by
  refine ⟨fun h => ?_, fun h => isSimpleElement_conj h a⟩
  have h1 := isSimpleElement_conj h a⁻¹
  have h2 : a⁻¹ * (a * g * a⁻¹) * a⁻¹⁻¹ = g := by group
  rwa [h2] at h1

/-- The inverse of a simple element is simple: the embedded circle is run backwards. -/
theorem isSimpleElement_inv {x₀ : X} {g : FundamentalGroup X x₀} (h : IsSimpleElement g) :
    IsSimpleElement g⁻¹ := by
  obtain ⟨hne, γ, hγ, hg⟩ := (isSimpleElement_iff_representsLoop g).1 h
  exact (isSimpleElement_iff_representsLoop _).2
    ⟨inv_ne_one.2 hne, γ.comp ⟨fun z : Circle => z⁻¹, continuous_inv⟩,
      hγ.comp (Homeomorph.inv Circle).isEmbedding, hg.inv fun _ => rfl⟩

/-- Being simple is invariant under inversion. -/
theorem isSimpleElement_inv_iff {x₀ : X} (g : FundamentalGroup X x₀) :
    IsSimpleElement g⁻¹ ↔ IsSimpleElement g :=
  ⟨fun h => by simpa using isSimpleElement_inv h, isSimpleElement_inv⟩

/-- Being simple does not depend on the base point: it is invariant under the change of base
point along any path. -/
theorem isSimpleElement_mulEquivOfPath_iff {x₀ x₁ : X} (p : Path x₀ x₁)
    (g : FundamentalGroup X x₀) :
    IsSimpleElement (fundamentalGroupMulEquivOfPath p g) ↔ IsSimpleElement g := by
  rw [isSimpleElement_iff_representsLoop, isSimpleElement_iff_representsLoop,
    (fundamentalGroupMulEquivOfPath p).map_ne_one_iff]
  exact and_congr Iff.rfl
    (exists_congr fun γ => and_congr Iff.rfl (representsLoop_mulEquivOfPath_iff p))

/-- A homeomorphism preserves and reflects simple elements. -/
theorem isSimpleElement_map_homeomorph_iff (e : X ≃ₜ Y) {x₀ : X} (g : FundamentalGroup X x₀) :
    IsSimpleElement (FundamentalGroup.map (e : C(X, Y)) x₀ g) ↔ IsSimpleElement g := by
  have hne : FundamentalGroup.map (e : C(X, Y)) x₀ g ≠ 1 ↔ g ≠ 1 :=
    not_congr ((map_eq_one_iff _ (map_homeomorph_bijective e x₀).1))
  rw [isSimpleElement_iff_representsLoop, isSimpleElement_iff_representsLoop]
  constructor
  · rintro ⟨h1, γ', hγ', hg'⟩
    have e' : (e : C(X, Y)).comp ((e.symm : C(Y, X)).comp γ') = γ' := by
      ext z
      simp
    rw [← e'] at hg'
    exact ⟨hne.1 h1, (e.symm : C(Y, X)).comp γ', e.symm.isEmbedding.comp hγ',
      (representsLoop_map_homeomorph_iff e).1 hg'⟩
  · rintro ⟨h1, γ, hγ, hg⟩
    exact ⟨hne.2 h1, (e : C(X, Y)).comp γ, e.isEmbedding.comp hγ, hg.map _⟩

/-- A simply connected space has no simple elements. -/
theorem not_isSimpleElement_of_simplyConnectedSpace [SimplyConnectedSpace X] {x₀ : X}
    (g : FundamentalGroup X x₀) : ¬ IsSimpleElement g :=
  fun h => h.1 (Subsingleton.elim _ _)

/-- The plane has no simple element: each of its closed curves is null-homotopic. -/
theorem not_isSimpleElement_complex (g : FundamentalGroup ℂ 0) : ¬ IsSimpleElement g :=
  not_isSimpleElement_of_simplyConnectedSpace g

/-! ### Base points off the curve -/

/-- The simple closed curve need not pass through the base point.  In the circle with a whisker,
the unit circle of the plane with the segment from `1` to `2` attached, no embedded circle passes
through the tip `2` of the whisker; still the fundamental group based at the tip has a simple
element, the class of the loop that runs along the whisker, around the circle and back. -/
theorem exists_isSimpleElement_circle_with_whisker :
    ∃ (x₀ : {z : ℂ | ‖z‖ = 1 ∨ z.im = 0 ∧ 1 ≤ z.re ∧ z.re ≤ 2})
      (g : FundamentalGroup {z : ℂ | ‖z‖ = 1 ∨ z.im = 0 ∧ 1 ≤ z.re ∧ z.re ≤ 2} x₀),
      (x₀ : ℂ) = 2 ∧ IsSimpleElement g ∧
        ∀ γ : C(Circle, {z : ℂ | ‖z‖ = 1 ∨ z.im = 0 ∧ 1 ≤ z.re ∧ z.re ≤ 2}),
          IsEmbedding γ → x₀ ∉ Set.range γ :=
  ⟨CircleWhisker.tip,
    (fundamentalGroupMulEquivOfPath CircleWhisker.whisker).symm
      (circleClass CircleWhisker.circleMap), rfl,
    (isSimpleElement_iff_not_nullhomotopic _).2 ⟨CircleWhisker.circleMap,
      CircleWhisker.isEmbedding_circleMap, CircleWhisker.not_nullhomotopic_circleMap,
      representsLoop_symm_circleClass _⟩,
    fun γ hγ => CircleWhisker.tip_notMem_range_of_injective γ hγ.injective⟩

/-! ### Simple closed curves -/

/-- The free homotopy class of a simple element contains a simple closed curve that is not
contractible. -/
theorem exists_isSimpleClosedCurve_of_isSimpleElement {x₀ : X} {g : FundamentalGroup X x₀}
    (h : IsSimpleElement g) :
    ∃ γ : C(Circle, X), RepresentsLoop g γ ∧ IsSimpleClosedCurve (Set.range γ) ∧
      ¬ IsContractibleCurve (Set.range γ) := by
  obtain ⟨hne, γ, hγ, hg⟩ := (isSimpleElement_iff_representsLoop g).1 h
  refine ⟨γ, hg, ⟨γ, hγ, rfl⟩, ?_⟩
  rintro ⟨γ', hγ', hr, hn⟩
  exact hne (hg.eq_one_iff_nullhomotopic.2 (Circle.nullhomotopic_of_range_eq hγ' hγ hr hn))

/-- In a path-connected space, every simple closed curve that is not contractible is the curve
of a simple element, at every base point. -/
theorem exists_isSimpleElement_of_isSimpleClosedCurve [PathConnectedSpace X] (x₀ : X)
    {C : Set X} (hC : IsSimpleClosedCurve C) (hC' : ¬ IsContractibleCurve C) :
    ∃ (g : FundamentalGroup X x₀) (γ : C(Circle, X)),
      IsSimpleElement g ∧ RepresentsLoop g γ ∧ Set.range γ = C := by
  obtain ⟨γ, hγ, rfl⟩ := hC
  obtain ⟨g, hg⟩ := exists_representsLoop x₀ (⟨γ, hγ.continuous⟩ : C(Circle, X))
  refine ⟨g, ⟨γ, hγ.continuous⟩, (isSimpleElement_iff_representsLoop g).2
    ⟨fun h1 => hC' ?_, ⟨γ, hγ.continuous⟩, hγ, hg⟩, hg, rfl⟩
  exact ⟨⟨γ, hγ.continuous⟩, hγ, rfl, hg.eq_one_iff_nullhomotopic.1 h1⟩

/-! ### The circle -/

/-- On the circle, the simple elements are exactly the two generators of the fundamental group:
the elements of winding number `1` or `-1`. -/
theorem isSimpleElement_circle_iff {z : Circle} (g : FundamentalGroup Circle z) :
    IsSimpleElement g ↔ Circle.fundamentalGroupEquiv z g = Multiplicative.ofAdd 1 ∨
      Circle.fundamentalGroupEquiv z g = Multiplicative.ofAdd (-1) := by
  have hne : ∀ d : ℤ, d ≠ 0 → Circle.fundamentalGroupEquiv z g = Multiplicative.ofAdd d →
      g ≠ 1 := by
    rintro d hd h rfl
    rw [map_one] at h
    exact hd (Multiplicative.ofAdd.injective h).symm
  rw [isSimpleElement_iff_representsLoop]
  constructor
  · rintro ⟨-, γ, hγ, hg⟩
    rw [(Circle.representsLoop_iff γ g).1 hg]
    rcases Circle.degree_eq_one_or_neg_one_of_injective γ hγ.injective with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  · rintro (h | h)
    · refine ⟨hne 1 one_ne_zero h, ContinuousMap.id Circle, IsEmbedding.id, ?_⟩
      rw [Circle.representsLoop_iff, Circle.degree_id, h]
    · refine ⟨hne (-1) (by decide) h, ⟨fun w : Circle => w ^ (-1 : ℤ), continuous_zpow _⟩, ?_, ?_⟩
      · have : (fun w : Circle => w ^ (-1 : ℤ)) = fun w => w⁻¹ := by
          funext w
          exact zpow_neg_one w
        show IsEmbedding fun w : Circle => w ^ (-1 : ℤ)
        rw [this]
        exact (Homeomorph.inv Circle).isEmbedding
      · rw [Circle.representsLoop_iff, Circle.degree_zpow, h]

/-- The class of the loop that runs `k` times around the circle is simple exactly when
`k = 1` or `k = -1`. -/
theorem isSimpleElement_circle_loop_iff (a : ℝ) (k : ℤ) :
    IsSimpleElement (fromPath (Path.Homotopic.Quotient.mk (Circle.loop a k))) ↔
      k = 1 ∨ k = -1 := by
  rw [isSimpleElement_circle_iff, Circle.fundamentalGroupEquiv_loop]
  exact or_congr Multiplicative.ofAdd.injective.eq_iff Multiplicative.ofAdd.injective.eq_iff

/-- The class of the loop running once around the circle is simple. -/
theorem isSimpleElement_circle_loop_one :
    IsSimpleElement (fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1))) :=
  (isSimpleElement_circle_loop_iff 0 1).2 (Or.inl rfl)

/-- The class of the loop running twice around the circle is not simple, although it is a
power of a simple element. -/
theorem not_isSimpleElement_circle_loop_two :
    ¬ IsSimpleElement (fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 2))) := by
  rw [isSimpleElement_circle_loop_iff]
  decide

/-- The class of the constant loop of the circle is not simple. -/
theorem not_isSimpleElement_circle_loop_zero :
    ¬ IsSimpleElement (fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 0))) := by
  rw [isSimpleElement_circle_loop_iff]
  decide

/-- On the circle, the square of a simple element is a non-trivial element that is not
simple. -/
theorem not_isSimpleElement_sq_of_isSimpleElement_circle {z : Circle}
    {g : FundamentalGroup Circle z} (h : IsSimpleElement g) :
    g ^ 2 ≠ 1 ∧ ¬ IsSimpleElement (g ^ 2) := by
  rw [isSimpleElement_circle_iff] at h
  have key : ∀ d : ℤ, Circle.fundamentalGroupEquiv z g = Multiplicative.ofAdd d →
      Circle.fundamentalGroupEquiv z (g ^ 2) = Multiplicative.ofAdd (2 * d) := by
    intro d hd
    rw [map_pow, hd, ← ofAdd_nsmul]
    simp
  constructor
  · rintro h1
    have h0 := congrArg (Circle.fundamentalGroupEquiv z) h1
    rw [map_one] at h0
    rcases h with h | h
    · rw [key 1 h] at h0
      exact absurd (Multiplicative.ofAdd.injective h0) (by decide)
    · rw [key (-1) h] at h0
      exact absurd (Multiplicative.ofAdd.injective h0) (by decide)
  · rw [isSimpleElement_circle_iff]
    rcases h with h | h
    · rw [key 1 h]
      rintro (h2 | h2) <;> exact absurd (Multiplicative.ofAdd.injective h2) (by decide)
    · rw [key (-1) h]
      rintro (h2 | h2) <;> exact absurd (Multiplicative.ofAdd.injective h2) (by decide)

/-! ### The torus -/

/-- On the torus `Circle × Circle`, an element whose winding numbers `p`, `q` around the two
circle factors are coprime is simple: it is represented by the curve `z ↦ (z ^ p, z ^ q)`. -/
theorem isSimpleElement_torus_of_isCoprime {x₀ : Circle × Circle}
    (g : FundamentalGroup (Circle × Circle) x₀) {p q : ℤ} (hpq : IsCoprime p q)
    (hp : Circle.fundamentalGroupEquiv x₀.1 (FundamentalGroup.map ContinuousMap.fst x₀ g) =
      Multiplicative.ofAdd p)
    (hq : Circle.fundamentalGroupEquiv x₀.2 (FundamentalGroup.map ContinuousMap.snd x₀ g) =
      Multiplicative.ofAdd q) : IsSimpleElement g := by
  have hrep : RepresentsLoop g
      (⟨fun z : Circle => (z ^ p, z ^ q), Torus.continuous_slopeMap p q⟩ :
        C(Circle, Circle × Circle)) := by
    rw [Torus.representsLoop_iff, Torus.loopClass_slopeMap]
    exact ⟨hp, hq⟩
  refine (isSimpleElement_iff_not_nullhomotopic g).2
    ⟨_, Torus.isEmbedding_slopeMap hpq, Torus.not_nullhomotopic_slopeMap ?_, hrep⟩
  by_contra h
  rw [not_or, not_not, not_not] at h
  obtain ⟨rfl, rfl⟩ := h
  exact not_isCoprime_zero_zero hpq

/-- On the torus `Circle × Circle`, an element of the fundamental group is simple exactly when
its winding numbers around the two circle factors are coprime.  The direction from left to right
says that an embedded circle on the torus that is not null-homotopic has a primitive class. -/
theorem isSimpleElement_torus_iff {x₀ : Circle × Circle}
    (g : FundamentalGroup (Circle × Circle) x₀) :
    IsSimpleElement g ↔ IsCoprime
      (Multiplicative.toAdd (Circle.fundamentalGroupEquiv x₀.1
        (FundamentalGroup.map ContinuousMap.fst x₀ g)))
      (Multiplicative.toAdd (Circle.fundamentalGroupEquiv x₀.2
        (FundamentalGroup.map ContinuousMap.snd x₀ g))) := by
  constructor
  · intro h
    obtain ⟨hne, γ, hγ, hg⟩ := (isSimpleElement_iff_representsLoop g).1 h
    obtain ⟨h1, h2⟩ := (Torus.representsLoop_iff γ g).1 hg
    rw [h1, h2]
    refine Surface.SimpleLoop.isCoprime_loopClass_of_injective γ hγ.injective fun h0 => hne ?_
    exact hg.eq_one_iff_nullhomotopic.2 (Torus.loopClass_eq_zero_iff.1 h0)
  · intro h
    exact isSimpleElement_torus_of_isCoprime g h rfl rfl

/-- The class of the closed curve `z ↦ (z ^ p, z ^ q)` on the torus is simple exactly when `p`
and `q` are coprime. -/
theorem isSimpleElement_torus_slope_iff (p q : ℤ) :
    IsSimpleElement (fromPath (Path.Homotopic.Quotient.mk (circleLoop
      (⟨fun z : Circle => (z ^ p, z ^ q), Torus.continuous_slopeMap p q⟩ :
        C(Circle, Circle × Circle))))) ↔ IsCoprime p q := by
  obtain ⟨h1, h2⟩ := (Torus.representsLoop_iff _ _).1 (representsLoop_circleClass
    (⟨fun z : Circle => (z ^ p, z ^ q), Torus.continuous_slopeMap p q⟩ :
      C(Circle, Circle × Circle)))
  rw [Torus.loopClass_slopeMap] at h1 h2
  rw [isSimpleElement_torus_iff]
  unfold circleClass at h1 h2
  rw [h1, h2]
  rfl

/-- The meridian class of the torus, the class of `z ↦ (z, 1)`, is simple. -/
theorem isSimpleElement_torus_meridian :
    IsSimpleElement (fromPath (Path.Homotopic.Quotient.mk (circleLoop
      (⟨fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)), Torus.continuous_slopeMap 1 0⟩ :
        C(Circle, Circle × Circle))))) :=
  (isSimpleElement_torus_slope_iff 1 0).2 isCoprime_one_left

/-- The class of the closed curve `z ↦ (z ^ 2, 1)` on the torus, which runs twice around the
meridian, is not simple: no embedded circle on the torus is freely homotopic to it. -/
theorem not_isSimpleElement_torus_meridian_twice :
    ¬ IsSimpleElement (fromPath (Path.Homotopic.Quotient.mk (circleLoop
      (⟨fun z : Circle => (z ^ (2 : ℤ), z ^ (0 : ℤ)), Torus.continuous_slopeMap 2 0⟩ :
        C(Circle, Circle × Circle))))) := by
  rw [isSimpleElement_torus_slope_iff, Int.isCoprime_iff_gcd_eq_one]
  decide

/-- On the torus, the power `g ^ k` of a simple element `g` is simple only for `k = 1` and
`k = -1`: a proper power of a simple element is not simple. -/
theorem isSimpleElement_torus_zpow_iff {x₀ : Circle × Circle}
    {g : FundamentalGroup (Circle × Circle) x₀} (h : IsSimpleElement g) (k : ℤ) :
    IsSimpleElement (g ^ k) ↔ k = 1 ∨ k = -1 := by
  let φ₁ : FundamentalGroup (Circle × Circle) x₀ →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv x₀.1).toMonoidHom.comp
      (FundamentalGroup.map ContinuousMap.fst x₀)
  let φ₂ : FundamentalGroup (Circle × Circle) x₀ →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv x₀.2).toMonoidHom.comp
      (FundamentalGroup.map ContinuousMap.snd x₀)
  have key : ∀ s : FundamentalGroup (Circle × Circle) x₀, IsSimpleElement s ↔
      IsCoprime (Multiplicative.toAdd (φ₁ s)) (Multiplicative.toAdd (φ₂ s)) :=
    isSimpleElement_torus_iff
  constructor
  · intro hk
    have e1 : Multiplicative.toAdd (φ₁ (g ^ k)) = k * Multiplicative.toAdd (φ₁ g) := by
      rw [map_zpow φ₁ g k, toAdd_zpow, smul_eq_mul]
    have e2 : Multiplicative.toAdd (φ₂ (g ^ k)) = k * Multiplicative.toAdd (φ₂ g) := by
      rw [map_zpow φ₂ g k, toAdd_zpow, smul_eq_mul]
    rw [key, e1, e2] at hk
    have hkk : IsCoprime k k := hk.of_mul_left_left.of_mul_right_left
    exact Int.isUnit_iff.1 (isCoprime_self.1 hkk)
  · rintro (rfl | rfl)
    · rwa [zpow_one]
    · rw [zpow_neg_one]
      exact isSimpleElement_inv h

/-- On the torus, the square of a simple element is a non-trivial element that is not simple. -/
theorem not_isSimpleElement_sq_of_isSimpleElement_torus {x₀ : Circle × Circle}
    {g : FundamentalGroup (Circle × Circle) x₀} (h : IsSimpleElement g) :
    g ^ 2 ≠ 1 ∧ ¬ IsSimpleElement (g ^ 2) := by
  have h2 : ¬ IsSimpleElement (g ^ (2 : ℤ)) := by
    rw [isSimpleElement_torus_zpow_iff h]
    decide
  have h3 : ¬ IsSimpleElement (g ^ (3 : ℤ)) := by
    rw [isSimpleElement_torus_zpow_iff h]
    decide
  rw [zpow_ofNat] at h2 h3
  refine ⟨fun h1 => h3 ?_, h2⟩
  have e : g ^ 3 = g := by rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, h1, one_mul]
  rwa [e]

/-- On the torus, a proper power is never simple, whatever element is raised to the power. -/
theorem not_isSimpleElement_pow_torus {x₀ : Circle × Circle}
    (g : FundamentalGroup (Circle × Circle) x₀) {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsSimpleElement (g ^ k) := by
  obtain ⟨p, q, hp, hq⟩ := Torus.exists_winding g
  obtain ⟨hp', hq'⟩ := Torus.winding_pow g hp hq k
  rw [isSimpleElement_torus_iff, hp', hq']
  intro h
  have hu : IsUnit (k : ℤ) := h.isUnit_of_dvd' (dvd_mul_right _ _) (dvd_mul_right _ _)
  rcases Int.isUnit_iff.1 hu with h1 | h1 <;> omega

/-- Every element of the fundamental group of the torus is a power of a simple element. -/
theorem exists_isSimpleElement_pow_eq_torus {x₀ : Circle × Circle}
    (g : FundamentalGroup (Circle × Circle) x₀) :
    ∃ (s : FundamentalGroup (Circle × Circle) x₀) (k : ℕ), IsSimpleElement s ∧ g = s ^ k := by
  obtain ⟨p, q, hp, hq⟩ := Torus.exists_winding g
  by_cases h0 : p = 0 ∧ q = 0
  · obtain ⟨s, hs1, hs2⟩ := Torus.exists_winding_eq x₀ 1 0
    refine ⟨s, 0, isSimpleElement_torus_of_isCoprime s isCoprime_one_left hs1 hs2, ?_⟩
    obtain ⟨hp', hq'⟩ := Torus.winding_pow s hs1 hs2 0
    refine Torus.eq_of_winding_eq (hp.trans ?_) (hq.trans ?_)
    · rw [hp', h0.1]
      simp
    · rw [hq', h0.2]
      simp
  · have hpos : 0 < Int.gcd p q := Int.gcd_pos_iff.2 (by tauto)
    obtain ⟨p', q', hcop, hp1, hq1⟩ := Int.exists_gcd_one hpos
    obtain ⟨s, hs1, hs2⟩ := Torus.exists_winding_eq x₀ p' q'
    refine ⟨s, Int.gcd p q, isSimpleElement_torus_of_isCoprime s
      (Int.isCoprime_iff_gcd_eq_one.2 hcop) hs1 hs2, ?_⟩
    obtain ⟨hp', hq'⟩ := Torus.winding_pow s hs1 hs2 (Int.gcd p q)
    refine Torus.eq_of_winding_eq (hp.trans ?_) (hq.trans ?_)
    · rw [hp', mul_comm, ← hp1]
    · rw [hq', mul_comm, ← hq1]

/-! ### The plane with two punctures -/

/-- In the plane without the points `-1` and `1`, a closed curve whose class is simple winds
around the two punctures by numbers that differ by at most one; the winding number around a
point is the degree of the direction map from that point.  In particular the curve does not wind
around the two punctures in opposite directions. -/
theorem natAbs_winding_sub_le_one_of_isSimpleElement (ℓ : C(Circle, {z : ℂ // z ≠ -1 ∧ z ≠ 1}))
    (h : IsSimpleElement (fromPath (Path.Homotopic.Quotient.mk (circleLoop ℓ)))) :
    (Circle.degree ((Surface.Disc.directionFrom (-1) ⟨Subtype.val, continuous_subtype_val⟩
        fun y => y.2.1).comp ℓ) -
      Circle.degree ((Surface.Disc.directionFrom 1 ⟨Subtype.val, continuous_subtype_val⟩
        fun y => y.2.2).comp ℓ)).natAbs ≤ 1 := by
  obtain ⟨-, γ, hγ, hg⟩ := (isSimpleElement_iff_representsLoop _).1 h
  exact Surface.SimpleLoop.natAbs_degree_sub_degree_le_one_of_representsLoop _
    Subtype.val_injective _ _ hγ.injective hg (representsLoop_circleClass ℓ)

/-- In the plane without `-1` and `1`, an element represented by the round circle of radius one
about the puncture `-1` is simple. -/
theorem isSimpleElement_of_representsLoop_circle_about_puncture
    {x₀ : {z : ℂ // z ≠ -1 ∧ z ≠ 1}} {a : FundamentalGroup {z : ℂ // z ≠ -1 ∧ z ≠ 1} x₀}
    {α : C(Circle, {z : ℂ // z ≠ -1 ∧ z ≠ 1})} (hα : ∀ z, (α z : ℂ) = z - 1)
    (ha : RepresentsLoop a α) : IsSimpleElement a :=
  (isSimpleElement_iff_representsLoop a).2
    ⟨Surface.SimpleLoop.ne_one_of_representsLoop_of_coe_eq_sub_one hα ha, α,
      Surface.SimpleLoop.isEmbedding_of_coe_eq_sub_one hα, ha⟩

/-- A figure eight is not simple.  In the plane without `-1` and `1`, let `a` and `b` be
represented by the round circles of radius one about `-1` and about `1`, both run
counterclockwise.  Then `a * b⁻¹`, which winds once around one puncture and once in the opposite
direction around the other, is not simple. -/
theorem not_isSimpleElement_figure_eight {x₀ : {z : ℂ // z ≠ -1 ∧ z ≠ 1}}
    {a b : FundamentalGroup {z : ℂ // z ≠ -1 ∧ z ≠ 1} x₀}
    {α β : C(Circle, {z : ℂ // z ≠ -1 ∧ z ≠ 1})} (hα : ∀ z, (α z : ℂ) = z - 1)
    (hβ : ∀ z, (β z : ℂ) = z + 1) (ha : RepresentsLoop a α) (hb : RepresentsLoop b β) :
    ¬ IsSimpleElement (a * b⁻¹) := by
  intro h
  obtain ⟨-, γ, hγ, hg⟩ := (isSimpleElement_iff_representsLoop _).1 h
  exact Surface.SimpleLoop.not_representsLoop_figure_eight hα hβ ha hb hγ.injective hg

/-- The fundamental group of the plane with two punctures has an element that is not the
identity, is not a proper power, and still is not simple: a figure eight around the two
punctures. -/
theorem exists_not_isSimpleElement_twice_punctured_plane (x₀ : {z : ℂ // z ≠ -1 ∧ z ≠ 1}) :
    ∃ g : FundamentalGroup {z : ℂ // z ≠ -1 ∧ z ≠ 1} x₀, g ≠ 1 ∧
      (∀ (h : FundamentalGroup {z : ℂ // z ≠ -1 ∧ z ≠ 1} x₀) (k : ℕ), g = h ^ k → k = 1) ∧
        ¬ IsSimpleElement g := by
  have hconn := Surface.SimpleLoop.pathConnectedSpace_twicePuncturedPlane
  obtain ⟨a, ha⟩ := exists_representsLoop x₀ Surface.SimpleLoop.leftCircle
  obtain ⟨b, hb⟩ := exists_representsLoop x₀ Surface.SimpleLoop.rightCircle
  have hpow := Surface.SimpleLoop.eq_one_of_figure_eight_eq_pow
    Surface.SimpleLoop.coe_leftCircle Surface.SimpleLoop.coe_rightCircle ha hb
  refine ⟨a * b⁻¹, fun h1 => ?_, hpow, not_isSimpleElement_figure_eight
    Surface.SimpleLoop.coe_leftCircle Surface.SimpleLoop.coe_rightCircle ha hb⟩
  exact absurd (hpow 1 0 (by rw [h1, pow_zero])) (by decide)

/-! ### Closed surfaces -/

/-- On the standard closed surface of genus `g`, the class of the loop around the `i`-th hole is
a simple element. -/
theorem isSimpleElement_standard_hole (g : ℕ) (i : Fin g) :
    IsSimpleElement (fromPath (Path.Homotopic.Quotient.mk (circleLoop (holeLoop g i)))) :=
  (isSimpleElement_iff_not_nullhomotopic _).2
    ⟨holeLoop g i, isEmbedding_holeLoop g i, not_nullhomotopic_holeLoop g i,
      representsLoop_circleClass (holeLoop g i)⟩

/-- Every closed orientable surface of positive genus has a simple element. -/
theorem exists_isSimpleElement_of_isOfType {S : Type*} [TopologicalSpace S] {g : ℕ} (hg : 0 < g)
    (h : IsOfType S g 0 0) : ∃ (x₀ : S) (s : FundamentalGroup S x₀), IsSimpleElement s := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_standard
  have hs := isSimpleElement_standard_hole g ⟨0, hg⟩
  exact ⟨_, _, (isSimpleElement_map_homeomorph_iff e.symm _).2 hs⟩

/-- A closed surface of genus zero, a sphere, has no simple element. -/
theorem not_isSimpleElement_of_isOfType_zero {S : Type*} [TopologicalSpace S]
    (h : IsOfType S 0 0 0) {x₀ : S} (s : FundamentalGroup S x₀) : ¬ IsSimpleElement s := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_standard
  intro hs
  have h1 := (isSimpleElement_map_homeomorph_iff (e.trans (Homeomorph.setCongr standard_zero)) s).2
    hs
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact not_isSimpleElement_of_simplyConnectedSpace _ h1

end Surface.SimpleElementSanity
