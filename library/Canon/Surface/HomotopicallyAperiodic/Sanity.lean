/-
Tests for peripheral elements of the fundamental group and for homotopically aperiodic
homeomorphisms.
-/
import Canon.Surface.HomotopicallyAperiodic
import Canon.Lemmas.Surface.HomotopicallyAperiodic.CatMap

/-!
# Tests for `Homeomorph.IsHomotopicallyAperiodic` and its peripheral elements

Peripheral elements: they are the elements whose closed curves are freely homotopic into a
closed punctured disc; the property is invariant under conjugation, changes of base point and
homeomorphisms; a compact space has none.  In the punctured plane every element is peripheral,
and the class of the unit circle is not trivial.  In the punctured torus the small closed curve
round the puncture gives peripheral elements, a peripheral element has winding number zero under
the first coordinate, and the closed curve `z ↦ (z, -1)` gives elements that are neither trivial
nor peripheral.

Homotopically aperiodic homeomorphisms: the condition says that no positive power carries a
closed curve that is neither null-homotopic nor freely homotopic into a punctured disc to a
closed curve freely homotopic to it, and on a path-connected space it can be read at one base
point; on a compact space the peripheral clause is empty.  The property passes to positive powers
and inverses, and is invariant under conjugation and homotopy.  A homeomorphism of finite order
fails it as soon as some element is neither trivial nor peripheral: the inversion of the circle,
the identity of the torus, the identity of the punctured torus.  A shear of the torus fails it
too.  The cat map of the torus is homotopically aperiodic, and so is every homeomorphism of the
punctured plane.

Punctured surfaces with both clauses at work.  On the disjoint union of the torus and the
punctured plane, the cat map together with the identity of the punctured plane is homotopically
aperiodic, although all its powers fix the closed curve round the puncture, which is not
null-homotopic: that curve is peripheral.  The cat map restricted to the punctured torus, the
standard pseudo-Anosov map of the surface of genus one with one puncture, is homotopically
aperiodic: its powers act on the free fundamental group through `a ↦ a a b`, `b ↦ a b`, whose
only periodic conjugacy classes are the powers of the peripheral commutator.
-/

namespace FundamentalGroup

open Topology Metric
open Homeomorph.IsHomotopicallyAperiodic (IsPeripheral)

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- Property. An element is peripheral exactly when the closed curves that it represents are
freely homotopic to a closed curve in one punctured disc that is closed in the space. -/
theorem isPeripheral_iff_closedCurves {x : S} (γ : FundamentalGroup S x) :
    IsPeripheral γ ↔ ∃ f : ↥(closedBall (0 : ℂ) 1 \ {0}) → S, IsClosedEmbedding f ∧
      ∀ c : C(Circle, S), RepresentsLoop γ c →
        ∃ c' : C(Circle, S), (∀ z, c' z ∈ Set.range f) ∧ c.Homotopic c' :=
  isPeripheral_iff_forall_homotopic γ

/-- Property. Conjugate elements are peripheral together. -/
theorem isPeripheral_congr_of_isConj {x : S} {γ γ' : FundamentalGroup S x} (h : IsConj γ γ') :
    IsPeripheral γ ↔ IsPeripheral γ' :=
  ⟨fun hp => hp.of_isConj h, fun hp => hp.of_isConj h.symm⟩

/-- Property. A change of base point along any path preserves and reflects peripheral
elements. -/
theorem isPeripheral_basePoint_iff {x y : S} (p : Path x y) (γ : FundamentalGroup S x) :
    IsPeripheral (fundamentalGroupMulEquivOfPath p γ) ↔ IsPeripheral γ :=
  isPeripheral_mulEquivOfPath_iff p

/-- Property. A homeomorphism preserves and reflects peripheral elements. -/
theorem isPeripheral_homeomorph_iff (e : S ≃ₜ S') {x : S} (γ : FundamentalGroup S x) :
    IsPeripheral (map (e : C(S, S')) x γ) ↔ IsPeripheral γ :=
  isPeripheral_map_homeomorph_iff e

/-- Non-example. A compact space, for instance a closed surface, has no peripheral element: it
has no closed punctured disc. -/
theorem not_isPeripheral_of_compact [CompactSpace S] {x : S} (γ : FundamentalGroup S x) :
    ¬ IsPeripheral γ :=
  not_isPeripheral_of_compactSpace γ

/-- Example. In the punctured plane every element of the fundamental group is peripheral: every
closed curve can be pushed radially into the unit disc round the puncture. -/
theorem isPeripheral_of_puncturedPlane {x : {z : ℂ // z ≠ 0}}
    (γ : FundamentalGroup {z : ℂ // z ≠ 0} x) : IsPeripheral γ :=
  isPeripheral_puncturedPlane γ

/-- Example. The elements of the fundamental group of the punctured plane that represent the unit
circle are peripheral and not trivial. -/
theorem ne_one_and_isPeripheral_unit_circle (c : C(Circle, {z : ℂ // z ≠ 0}))
    (hc : ∀ z : Circle, (c z : ℂ) = z) {x : {z : ℂ // z ≠ 0}}
    (γ : FundamentalGroup {z : ℂ // z ≠ 0} x) (hr : RepresentsLoop γ c) :
    γ ≠ 1 ∧ IsPeripheral γ := by
  refine ⟨fun h1 => ?_, isPeripheral_puncturedPlane γ⟩
  have hcl : c = unitCirclePlane := ContinuousMap.ext fun z => Subtype.ext (hc z)
  subst hcl
  exact circleClass_unitCirclePlane_ne_one
    ((representsLoop_circleClass _).eq_one_iff_nullhomotopic.2
      (hr.eq_one_iff_nullhomotopic.1 h1))

/-- Example. In the punctured torus, the torus without the point `(1, 1) = (exp 0, exp 0)`, the
elements that represent the small closed curve `z ↦ (exp (re z), exp (im z))` round the puncture
are peripheral. -/
theorem isPeripheral_cusp_puncturedTorus (c : C(Circle, Surface.puncturedTorus))
    (hc : ∀ z : Circle, (c z : Circle × Circle) = (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im))
    {x : Surface.puncturedTorus} (γ : FundamentalGroup Surface.puncturedTorus x)
    (hr : RepresentsLoop γ c) : IsPeripheral γ := by
  refine Surface.puncturedTorus.isPeripheral_of_representsLoop_cuspDisc (fun z => ?_) hr
  exact ⟨⟨z, by simp [Circle.norm_coe], by simp⟩, Subtype.ext (hc z).symm⟩

/-- Property. In the punctured torus a peripheral element has winding number zero under the first
coordinate: it dies in the first homology of the torus. -/
theorem winding_fst_eq_one_of_isPeripheral (F : C(Surface.puncturedTorus, Circle))
    (hF : ∀ p : Surface.puncturedTorus, F p = (p : Circle × Circle).1)
    {x : Surface.puncturedTorus} {γ : FundamentalGroup Surface.puncturedTorus x}
    (h : IsPeripheral γ) : Circle.fundamentalGroupEquiv (F x) (map F x γ) = 1 := by
  have hF' : F = Surface.puncturedTorus.fstMap := ContinuousMap.ext hF
  subst hF'
  exact Surface.puncturedTorus.fundamentalGroupEquiv_map_fstMap_eq_one_of_isPeripheral h

/-- Non-example. In the punctured torus the elements that represent the closed curve
`z ↦ (z, -1)` are neither trivial nor peripheral. -/
theorem ne_one_and_not_isPeripheral_longitude (c : C(Circle, Surface.puncturedTorus))
    (hc : ∀ z : Circle, (c z : Circle × Circle) = (z, -1)) {x : Surface.puncturedTorus}
    (γ : FundamentalGroup Surface.puncturedTorus x) (hr : RepresentsLoop γ c) :
    γ ≠ 1 ∧ ¬ IsPeripheral γ :=
  Surface.puncturedTorus.ne_one_and_not_isPeripheral_of_representsLoop hc hr

end FundamentalGroup

namespace Homeomorph

open Topology Metric FundamentalGroup
open Homeomorph.IsHomotopicallyAperiodic (IsPeripheral)

variable {S : Type*} [TopologicalSpace S]

/-- Property. The meaning on closed curves, free of base points and connecting paths: `φ` is
homotopically aperiodic exactly when, for every `n > 0`, the closed curve `φⁿ ∘ c` is not freely
homotopic to `c`, for every closed curve `c` that is neither null-homotopic nor freely homotopic
to a closed curve in a punctured disc closed in the space. -/
theorem isHomotopicallyAperiodic_iff_closedCurves (φ : S ≃ₜ S) :
    φ.IsHomotopicallyAperiodic ↔ ∀ n : ℕ, 0 < n → ∀ c : C(Circle, S), ¬ c.Nullhomotopic →
      (¬ ∃ f : ↥(closedBall (0 : ℂ) 1 \ {0}) → S, IsClosedEmbedding f ∧
        ∃ c' : C(Circle, S), (∀ z, c' z ∈ Set.range f) ∧ c.Homotopic c') →
      ¬ (((φ ^ n : S ≃ₜ S) : C(S, S)).comp c).Homotopic c :=
  isHomotopicallyAperiodic_iff_forall_circle φ

/-- Property. The wording of the source, with one fundamental group: on a path-connected space,
`φ` is homotopically aperiodic exactly when, for every `n > 0` and every element `γ` of the
fundamental group at a given base point `x₀` which is neither trivial nor peripheral, `γ` is not
conjugate to `φⁿ_*(γ)`, formed with any path from `φⁿ(x₀)` to `x₀`. -/
theorem isHomotopicallyAperiodic_iff_one_basePoint [PathConnectedSpace S] (φ : S ≃ₜ S) (x₀ : S) :
    φ.IsHomotopicallyAperiodic ↔ ∀ n : ℕ, 0 < n → ∀ γ : FundamentalGroup S x₀, γ ≠ 1 →
      ¬ IsPeripheral γ → ∀ p : Path ((φ ^ n) x₀) x₀,
        ¬ IsConj γ (fundamentalGroupMulEquivOfPath p
          (map ((φ ^ n : S ≃ₜ S) : C(S, S)) x₀ γ)) :=
  isHomotopicallyAperiodic_iff_basePoint φ x₀

/-- Property. On a compact space, for instance a closed surface, the condition is on all
non-trivial elements: no positive power fixes the conjugacy class of a non-trivial element. -/
theorem isHomotopicallyAperiodic_iff_of_compact [CompactSpace S] (φ : S ≃ₜ S) :
    φ.IsHomotopicallyAperiodic ↔ ∀ n : ℕ, 0 < n → ∀ (x : S) (γ : FundamentalGroup S x), γ ≠ 1 →
      ∀ p : Path ((φ ^ n) x) x, ¬ IsConj γ (fundamentalGroupMulEquivOfPath p
        (map ((φ ^ n : S ≃ₜ S) : C(S, S)) x γ)) :=
  isHomotopicallyAperiodic_iff_of_compactSpace φ

/-- Property. The positive powers of a homotopically aperiodic homeomorphism are homotopically
aperiodic. -/
theorem isHomotopicallyAperiodic_pow_of_pos {φ : S ≃ₜ S} (h : φ.IsHomotopicallyAperiodic)
    {k : ℕ} (hk : 0 < k) : (φ ^ k).IsHomotopicallyAperiodic :=
  h.pow hk

/-- Property. A homeomorphism and its inverse are homotopically aperiodic together. -/
theorem isHomotopicallyAperiodic_inv_iff (φ : S ≃ₜ S) :
    φ⁻¹.IsHomotopicallyAperiodic ↔ φ.IsHomotopicallyAperiodic :=
  ⟨fun h => inv_inv φ ▸ h.inv, fun h => h.inv⟩

/-- Property. A homeomorphism and its conjugates in the group of homeomorphisms are homotopically
aperiodic together. -/
theorem isHomotopicallyAperiodic_conj_iff_self (φ ψ : S ≃ₜ S) :
    (ψ * φ * ψ⁻¹).IsHomotopicallyAperiodic ↔ φ.IsHomotopicallyAperiodic :=
  isHomotopicallyAperiodic_conj_iff φ ψ

/-- Property. The notion is homotopical: homeomorphisms that are homotopic as maps, for instance
isotopic ones, are homotopically aperiodic together. -/
theorem isHomotopicallyAperiodic_iff_of_homotopic {φ φ' : S ≃ₜ S}
    (h : (φ : C(S, S)).Homotopic (φ' : C(S, S))) :
    φ.IsHomotopicallyAperiodic ↔ φ'.IsHomotopicallyAperiodic :=
  isHomotopicallyAperiodic_congr h

/-- Non-example. A periodic homeomorphism is not homotopically aperiodic, as soon as some element
of a fundamental group is neither trivial nor peripheral. -/
theorem not_isHomotopicallyAperiodic_of_finite_order {φ : S ≃ₜ S} {k : ℕ} (hk : 0 < k)
    (hφ : φ ^ k = 1) {x : S} {γ : FundamentalGroup S x} (hne : γ ≠ 1)
    (hnper : ¬ IsPeripheral γ) : ¬ φ.IsHomotopicallyAperiodic :=
  not_isHomotopicallyAperiodic_of_pow_eq_one hk hφ hne hnper

/-- Non-example. The inversion of the circle is not homotopically aperiodic, although it fixes
the conjugacy class of no non-trivial element: its square is the identity. -/
theorem not_isHomotopicallyAperiodic_circle_inversion :
    ¬ (Homeomorph.inv Circle).IsHomotopicallyAperiodic :=
  not_isHomotopicallyAperiodic_inv_circle

/-- Example. The cat map `(a, b) ↦ (a² b, a b)` of the torus is homotopically aperiodic: its
powers act on the fundamental group `ℤ²` through the powers of the matrix with rows `(2, 1)` and
`(1, 1)`, which fix no non-zero vector. -/
theorem exists_isHomotopicallyAperiodic_catMap :
    ∃ φ : Circle × Circle ≃ₜ Circle × Circle,
      (∀ a b : Circle, φ (a, b) = (a ^ 2 * b, a * b)) ∧ φ.IsHomotopicallyAperiodic :=
  ⟨Torus.catMap, fun _ _ => rfl, isHomotopicallyAperiodic_catMap⟩

/-- Non-example. The identity of the torus is not homotopically aperiodic. -/
theorem not_isHomotopicallyAperiodic_id_torus :
    ¬ (1 : Circle × Circle ≃ₜ Circle × Circle).IsHomotopicallyAperiodic :=
  not_isHomotopicallyAperiodic_one_torus

/-- Non-example. A shear `(a, b) ↦ (a, a b)` of the torus, which has infinite order on the
fundamental group, is not homotopically aperiodic: it fixes the class of the second factor. -/
theorem not_isHomotopicallyAperiodic_shear (φ : Circle × Circle ≃ₜ Circle × Circle)
    (hφ : ∀ a b : Circle, φ (a, b) = (a, a * b)) : ¬ φ.IsHomotopicallyAperiodic :=
  not_isHomotopicallyAperiodic_of_forall_shear hφ

/-- Non-example. The identity of the punctured torus is not homotopically aperiodic: the class of
the closed curve `z ↦ (z, -1)` is neither trivial nor peripheral. -/
theorem not_isHomotopicallyAperiodic_id_puncturedTorus :
    ¬ (1 : Surface.puncturedTorus ≃ₜ Surface.puncturedTorus).IsHomotopicallyAperiodic :=
  not_isHomotopicallyAperiodic_one_puncturedTorus

/-- Example. Every homeomorphism of the punctured plane, the identity included, is homotopically
aperiodic: every element of its fundamental group is peripheral. -/
theorem isHomotopicallyAperiodic_of_puncturedPlane
    (φ : {z : ℂ // z ≠ 0} ≃ₜ {z : ℂ // z ≠ 0}) : φ.IsHomotopicallyAperiodic :=
  isHomotopicallyAperiodic_puncturedPlane φ

/-- Example. A punctured surface with both clauses at work: on the disjoint union of the torus
and the punctured plane, the homeomorphism that is the cat map on the torus and the identity on
the punctured plane is homotopically aperiodic.  All its powers fix the closed curve `z ↦ z`
round the puncture, which is not null-homotopic: that curve is peripheral. -/
theorem exists_isHomotopicallyAperiodic_catMap_sum_puncturedPlane :
    ∃ φ : (Circle × Circle) ⊕ {z : ℂ // z ≠ 0} ≃ₜ (Circle × Circle) ⊕ {z : ℂ // z ≠ 0},
      (∀ a b : Circle, φ (Sum.inl (a, b)) = Sum.inl (a ^ 2 * b, a * b)) ∧
      (∀ w : {z : ℂ // z ≠ 0}, φ (Sum.inr w) = Sum.inr w) ∧ φ.IsHomotopicallyAperiodic ∧
      ∃ c : C(Circle, (Circle × Circle) ⊕ {z : ℂ // z ≠ 0}),
        (∀ z : Circle, ∃ w : {z : ℂ // z ≠ 0}, c z = Sum.inr w ∧ (w : ℂ) = z) ∧
        ¬ c.Nullhomotopic ∧ ∀ n : ℕ, ((φ ^ n : (Circle × Circle) ⊕ {z : ℂ // z ≠ 0} ≃ₜ
          (Circle × Circle) ⊕ {z : ℂ // z ≠ 0}) : C((Circle × Circle) ⊕ {z : ℂ // z ≠ 0},
            (Circle × Circle) ⊕ {z : ℂ // z ≠ 0})).comp c = c := by
  refine ⟨Torus.catMap.sumCongr 1, fun _ _ => rfl, fun _ => rfl,
    isHomotopicallyAperiodic_catMap_sumCongr 1,
    (⟨Sum.inr, continuous_inr⟩ : C({z : ℂ // z ≠ 0}, (Circle × Circle) ⊕ {z : ℂ // z ≠ 0})).comp
      unitCirclePlane, fun z => ⟨unitCirclePlane z, rfl, rfl⟩,
    not_nullhomotopic_inr_unitCirclePlane, fun n => ContinuousMap.ext fun z => ?_⟩
  show ((Torus.catMap.sumCongr 1) ^ n) (Sum.inr (unitCirclePlane z)) = Sum.inr (unitCirclePlane z)
  rw [sumCongr_pow, one_pow]
  rfl

/-- Example. The cat map `(a, b) ↦ (a² b, a b)` of the punctured torus, a connected surface of
Euler characteristic `-1` with non-trivial peripheral and non-peripheral elements, is homotopically
aperiodic. -/
theorem exists_isHomotopicallyAperiodic_catMap_puncturedTorus :
    ∃ φ : Surface.puncturedTorus ≃ₜ Surface.puncturedTorus,
      (∀ p : Surface.puncturedTorus, (φ p : Circle × Circle) =
        ((p : Circle × Circle).1 ^ 2 * (p : Circle × Circle).2,
          (p : Circle × Circle).1 * (p : Circle × Circle).2)) ∧ φ.IsHomotopicallyAperiodic :=
  ⟨Surface.puncturedTorus.catMap, fun _ => rfl,
    Surface.puncturedTorus.isHomotopicallyAperiodic_catMap⟩

/-- Property. The cat map `(a, b) ↦ (a² b, a b)` restricted to the punctured torus: none of its
positive powers carries a closed curve that is not null-homotopic in the torus to a closed curve
freely homotopic to it.  Hence it is homotopically aperiodic exactly when its positive powers
move the closed curves that are null-homotopic in the torus and neither null-homotopic nor
freely homotopic into a punctured disc closed in the punctured torus. -/
theorem exists_catMap_puncturedTorus_isHomotopicallyAperiodic_iff
    (ι : C(Surface.puncturedTorus, Circle × Circle)) (hι : ∀ p : Surface.puncturedTorus, ι p = p) :
    ∃ φ : Surface.puncturedTorus ≃ₜ Surface.puncturedTorus,
      (∀ p : Surface.puncturedTorus, (φ p : Circle × Circle) =
        ((p : Circle × Circle).1 ^ 2 * (p : Circle × Circle).2,
          (p : Circle × Circle).1 * (p : Circle × Circle).2)) ∧
      (∀ n : ℕ, 0 < n → ∀ c : C(Circle, Surface.puncturedTorus), ¬ (ι.comp c).Nullhomotopic →
        ¬ (((φ ^ n : Surface.puncturedTorus ≃ₜ Surface.puncturedTorus) :
          C(Surface.puncturedTorus, Surface.puncturedTorus)).comp c).Homotopic c) ∧
      (φ.IsHomotopicallyAperiodic ↔ ∀ n : ℕ, 0 < n → ∀ c : C(Circle, Surface.puncturedTorus),
        (ι.comp c).Nullhomotopic → ¬ c.Nullhomotopic →
        (¬ ∃ f : ↥(closedBall (0 : ℂ) 1 \ {0}) → Surface.puncturedTorus, IsClosedEmbedding f ∧
          ∃ c' : C(Circle, Surface.puncturedTorus), (∀ z, c' z ∈ Set.range f) ∧
            c.Homotopic c') →
        ¬ (((φ ^ n : Surface.puncturedTorus ≃ₜ Surface.puncturedTorus) :
          C(Surface.puncturedTorus, Surface.puncturedTorus)).comp c).Homotopic c) := by
  have hι' : ι = Surface.puncturedTorus.incl := ContinuousMap.ext hι
  subst hι'
  exact ⟨Surface.puncturedTorus.catMap, fun _ => rfl,
    fun _ hn c hc => Surface.puncturedTorus.not_homotopic_catMap_pow_comp hn c hc,
    Surface.puncturedTorus.isHomotopicallyAperiodic_catMap_iff⟩

end Homeomorph
