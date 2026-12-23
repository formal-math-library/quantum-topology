/-
Tests for flat structures given by local gauges.
-/
import Canon.Lemmas.Links2.LocalGauges.Bundle
import Canon.Lemmas.Links2.LocalGauges.Circle
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Published2.LocalGauges

/-!
# Tests for flat structures given by local gauges

* Examples: a function on the whole space (pure gauge); the flat connection `a dθ` on the circle,
  which has no flat section for `a ≠ 0`.
* Not an example: on the real line the functions `0` and `t` are not gauges of one flat structure.
* The source's setting: the flat structures given by local gauges are the principal bundles with
  discrete structure group and a point chosen in every fibre, and the flat sections are the
  continuous sections of the bundle.
* Properties: flat sections of a connected space differ by a constant factor on the left; every
  gauge is a flat section over its member of the cover; parallel sections exist along every path
  with every initial value and are unique; products and powers of flat sections.
-/

namespace Published2.LocalGauges.Tests

open Set Topology unitInterval MulOpposite FiniteGauge

universe u v w

variable {ι : Type w} {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- Pure gauge: every function `g` to the group is the gauge of a flat structure with one member
in the cover, and the flat sections are the products of a locally constant function and `g`. -/
theorem exists_gauge_eq (g : X → G) :
    ∃ A : LocalGauges Unit X G, A.baseSet () = univ ∧ (∀ x, A.gauge () x = g x) ∧
      ∀ s : X → G, A.IsFlatSection s ↔ ∃ c : X → G, IsLocallyConstant c ∧ s = c * g := by
  refine ⟨{ baseSet := fun _ => univ
            isOpen_baseSet := fun _ => isOpen_univ
            exists_mem_baseSet := fun _ => ⟨(), trivial⟩
            gauge := fun _ x => g x
            isLocallyConstant := fun _ _ => by
              simp only [mul_inv_cancel]
              exact IsLocallyConstant.const 1 }, rfl, fun _ => rfl, fun s => ⟨fun h => ?_, ?_⟩⟩
  · refine ⟨s * g⁻¹, ?_, by simp⟩
    exact (h ()).comp_continuous (f := fun x : X => (⟨x, trivial⟩ : (univ : Set X)))
      (by fun_prop)
  · rintro ⟨c, hc, rfl⟩ _
    simp only [Pi.mul_apply, mul_inv_cancel_right]
    exact hc.comp_continuous continuous_subtype_val

/-- The flat connection `a dθ` on the circle `ℝ / ℤ` with values in the real numbers: on the
complement of a point the gauge is `a` times a lift to the line.  For `a ≠ 0` it has no flat
section. -/
theorem exists_circle (a : ℝ) :
    ∃ A : LocalGauges ℝ (AddCircle (1 : ℝ)) (Multiplicative ℝ),
      (∀ r : ℝ, A.baseSet r = {(r : AddCircle (1 : ℝ))}ᶜ) ∧
      (∀ (r : ℝ) (x : A.baseSet r), ∃ t ∈ Ico r (r + 1), (t : AddCircle (1 : ℝ)) = x ∧
        A.gauge r x = Multiplicative.ofAdd (a * t)) ∧
      (a ≠ 0 → ¬ ∃ s, A.IsFlatSection s) := by
  have hD : ∀ t : ℝ, Multiplicative.ofAdd (a * (t + 1)) =
      Multiplicative.ofAdd a * Multiplicative.ofAdd (a * t) := fun t => by
    rw [← ofAdd_add]
    congr 1
    ring
  refine ⟨circle (fun t => Multiplicative.ofAdd (a * t)) (Multiplicative.ofAdd a) hD,
    fun _ => rfl, fun r x => ⟨AddCircle.equivIco 1 r x, (AddCircle.equivIco 1 r x).2,
      AddCircle.coe_equivIco, rfl⟩, ?_⟩
  rintro ha ⟨s, hs⟩
  have h1 := circle_isParallel hD (AddCircle.loop 1 0 1) ⟨fun t => 0 + (1 : ℤ) * t * 1, by fun_prop⟩
    fun t => rfl
  have h2 : (circle _ _ hD).IsParallel (AddCircle.loop 1 0 1) fun t => s (AddCircle.loop 1 0 1 t) :=
    fun i => (hs i).comp_continuous
      (f := fun t : AddCircle.loop 1 0 1 ⁻¹' (circle _ _ hD).baseSet i =>
        (⟨AddCircle.loop 1 0 1 t, t.2⟩ : (circle _ _ hD).baseSet i)) (by fun_prop)
  have h := h2.inv_mul_eq h1 (.refl _)
  rw [Path.source, Path.target, inv_mul_cancel] at h
  have h' : (0 : ℝ) = -(a * (0 + (1 : ℤ) * (0 : I) * 1)) + a * (0 + (1 : ℤ) * (1 : I) * 1) := h
  simp at h'
  exact ha h'.symm

/-- On the real line, the functions `0` and `t` are not gauges of one flat structure: their
difference is not locally constant. -/
theorem not_exists_zero_id :
    ¬ ∃ A : LocalGauges Bool ℝ (Multiplicative ℝ), (∀ i, A.baseSet i = univ) ∧
      (∀ x, A.gauge true x = Multiplicative.ofAdd (x : ℝ)) ∧ ∀ x, A.gauge false x = 1 := by
  rintro ⟨A, hA, h1, h0⟩
  have h := (A.isLocallyConstant true false).comp_continuous
    (f := fun x : ℝ => (⟨x, by simp [hA]⟩ : ↥(A.baseSet true ∩ A.baseSet false))) (by fun_prop)
  have h' := h.apply_eq_of_preconnectedSpace 0 1
  simp only [Function.comp_apply, h1, h0, inv_one, mul_one] at h'
  exact zero_ne_one (α := ℝ) (congrArg Multiplicative.toAdd h')

/-- Every local gauge is a flat section over its member of the cover. -/
theorem isFlatSection_gauge (A : LocalGauges ι X G) (i : ι) :
    (A.pullback ⟨((↑) : A.baseSet i → X), continuous_subtype_val⟩).IsFlatSection (A.gauge i) :=
  fun j => by
    have h := (A.isLocallyConstant i j).comp_continuous
      (f := fun x : ((↑) : A.baseSet i → X) ⁻¹' A.baseSet j => ⟨x, x.1.2, x.2⟩) (by fun_prop)
    exact h

/-- On a connected space the flat sections are the constant multiples of one of them, with the
constants on the left. -/
theorem isFlatSection_iff_exists_const_mul [PreconnectedSpace X] [Nonempty X]
    {A : LocalGauges ι X G} {s : X → G} (hs : A.IsFlatSection s) (s' : X → G) :
    A.IsFlatSection s' ↔ ∃ c, ∀ x, s' x = c * s x :=
  ⟨hs.exists_eq_const_mul, fun ⟨c, hc⟩ => (funext hc : s' = fun x => c * s x) ▸ hs.const_mul c⟩

/-- The flat sections are pulled back along continuous maps. -/
theorem isFlatSection_pullback {Y : Type*} [TopologicalSpace Y] {A : LocalGauges ι X G}
    {s : X → G} (hs : A.IsFlatSection s) (f : C(Y, X)) : (A.pullback f).IsFlatSection (s ∘ f) :=
  hs.comp f

/-- Along every path there is exactly one parallel section with a given value at the start. -/
theorem existsUnique_isParallel (A : LocalGauges ι X G) {x y : X} (γ : Path x y) (g : G) :
    ∃! s : I → G, A.IsParallel γ s ∧ s 0 = g := by
  obtain ⟨s, hs⟩ := A.exists_isParallel γ
  refine ⟨fun t => g * (s 0)⁻¹ * s t, ⟨hs.const_mul _, by simp⟩, ?_⟩
  rintro s' ⟨hs', rfl⟩
  obtain ⟨c, hc⟩ := hs.exists_eq_const_mul hs'
  funext t
  simp [hc]

/-- For pure gauge `g` the parallel sections along a path `γ` are the functions `c * g (γ t)` for
constants `c`. -/
theorem isParallel_iff_of_isFlatSection {A : LocalGauges ι X G} {g : X → G}
    (hg : A.IsFlatSection g) {x y : X} (γ : Path x y) (s : I → G) :
    A.IsParallel γ s ↔ ∃ c, ∀ t, s t = c * g (γ t) :=
  isFlatSection_iff_exists_const_mul (hg.comp γ.toContinuousMap) s

/-- Every flat structure given by local gauges `g` is a principal bundle with discrete structure
group and a point `S x` chosen in every fibre: the points `S x · (g x)⁻¹` form continuous local
sections, and the flat sections `s` are the functions for which the points `S x · (s x)⁻¹` form a
continuous section. -/
theorem exists_principalBundle (A : LocalGauges ι X G) :
    ∃ (P : PrincipalBundleB G X) (S : ∀ x, P.proj ⁻¹' {x}),
      (∀ i, Continuous fun x : A.baseSet i => op (A.gauge i x)⁻¹ • (S x : P.TotalSpace)) ∧
      ∀ s : X → G, A.IsFlatSection s ↔ Continuous fun x => op (s x)⁻¹ • (S x : P.TotalSpace) := by
  obtain ⟨P, S, h⟩ := A.exists_bundle
  exact ⟨P, S, h, fun s => isFlatSection_pullback_iff_continuous (.id X) s h⟩

/-- Every principal bundle with discrete structure group and a point `S x` chosen in every fibre
is given by local gauges `g`: the points `S x · (g x)⁻¹` form continuous local sections, and the
flat sections `s` are the functions for which the points `S x · (s x)⁻¹` form a continuous
section. -/
theorem exists_of_principalBundle (P : PrincipalBundleB G X) (S : ∀ x, P.proj ⁻¹' {x}) :
    ∃ A : LocalGauges X X G,
      (∀ i, Continuous fun x : A.baseSet i => op (A.gauge i x)⁻¹ • (S x : P.TotalSpace)) ∧
      ∀ s : X → G, A.IsFlatSection s ↔ Continuous fun x => op (s x)⁻¹ • (S x : P.TotalSpace) := by
  obtain ⟨A, h⟩ := exists_of_bundle P S
  exact ⟨A, h, fun s => isFlatSection_pullback_iff_continuous (.id X) s h⟩

section Comm

variable {κ : Type*} {H : Type v} [CommGroup H]

/-- The product of flat sections is a flat section of the product. -/
theorem isFlatSection_mul {A : LocalGauges ι X H} {B : LocalGauges κ X H} {s s' : X → H}
    (hs : A.IsFlatSection s) (hs' : B.IsFlatSection s') : (A.mul B).IsFlatSection (s * s') :=
  hs.mul hs'

/-- The power of a flat section is a flat section of the power. -/
theorem isFlatSection_zpow {A : LocalGauges ι X H} {s : X → H} (hs : A.IsFlatSection s) (n : ℤ) :
    (A.zpow n).IsFlatSection (s ^ n) :=
  hs.zpow n

/-- The product of a flat structure and its power with exponent `-1` is trivial: the constant
function `1` is a flat section. -/
theorem isFlatSection_mul_zpow_neg_one (A : LocalGauges ι X H) :
    (A.mul (A.zpow (-1))).IsFlatSection 1 := fun i => by
  have h := (A.isLocallyConstant i.2 i.1).comp_continuous
    (f := fun x : ↥(A.baseSet i.1 ∩ A.baseSet i.2) => ⟨x, x.2.2, x.2.1⟩) (by fun_prop)
  refine (congrArg IsLocallyConstant (funext fun x => ?_)).mpr h
  change 1 * (A.gauge i.1 ⟨x, x.2.1⟩ * A.gauge i.2 ⟨x, x.2.2⟩ ^ (-1 : ℤ))⁻¹ =
    A.gauge i.2 ⟨x, x.2.2⟩ * (A.gauge i.1 ⟨x, x.2.1⟩)⁻¹
  rw [zpow_neg_one, one_mul, mul_inv, inv_inv, mul_comm]

end Comm

end Published2.LocalGauges.Tests
