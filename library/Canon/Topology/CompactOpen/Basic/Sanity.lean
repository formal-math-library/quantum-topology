import Canon.Topology.CompactOpen.Basic
import Canon.Topology.Homotopy.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Canon.Aliases.SpaceC

universe u v w

open CategoryTheory Topology TopologicalSpace unitInterval Metric

namespace CompactOpenBasic.Sanity

/-- In `ℝⁿ` every neighbourhood `U` of a point `x` contains a closed ball `B(x, r)`, `r > 0`,
which is a compact neighbourhood of `x`; so `ℝⁿ` is locally compact, with closed balls as the
compact neighbourhoods.
Catalogue: ht-def-locally-compact-space. -/
theorem locallyCompactSpace_euclidean_closedBall (n : ℕ) :
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ U ∈ 𝓝 x, ∃ r > 0,
      closedBall x r ∈ 𝓝 x ∧ closedBall x r ⊆ U ∧ IsCompact (closedBall x r)) ∧
    LocallyCompactSpace (EuclideanSpace ℝ (Fin n)) := by
  have h : ∀ x : EuclideanSpace ℝ (Fin n), ∀ U ∈ 𝓝 x, ∃ r > 0,
      closedBall x r ∈ 𝓝 x ∧ closedBall x r ⊆ U ∧ IsCompact (closedBall x r) := by
    intro x U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨ε / 2, half_pos hε, closedBall_mem_nhds x (half_pos hε),
      (closedBall_subset_ball (half_lt_self hε)).trans hεU, isCompact_closedBall x _⟩
  refine ⟨h, ⟨fun x U hU => ?_⟩⟩
  obtain ⟨r, -, h₁, h₂, h₃⟩ := h x U hU
  exact ⟨closedBall x r, h₁, h₂, h₃⟩

section homotopyAt

variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- For a Mathlib homotopy `F : I × X → Y`, the homotopy at time `t` of the field's
`F.onCylinder : X × I → Y` is Mathlib's time-`t` map `F.curry t`.
Catalogue: ht-not-homotopy-at-time-t. -/
theorem homotopyAt_onCylinder {f₀ f₁ : C(X, Y)} (F : ContinuousMap.Homotopy f₀ f₁) (t : I) :
    F.onCylinder.homotopyAt t = F.curry t := by
  ext x
  rfl

/-- The homotopy at time `0` of a homotopy from `f₀` to `f₁` is `f₀`.
Catalogue: ht-not-homotopy-at-time-t. -/
theorem homotopyAt_onCylinder_zero {f₀ f₁ : C(X, Y)} (F : ContinuousMap.Homotopy f₀ f₁) :
    F.onCylinder.homotopyAt 0 = f₀ := by
  ext x
  exact F.apply_zero x

/-- The homotopy at time `1` of a homotopy from `f₀` to `f₁` is `f₁`.
Catalogue: ht-not-homotopy-at-time-t. -/
theorem homotopyAt_onCylinder_one {f₀ f₁ : C(X, Y)} (F : ContinuousMap.Homotopy f₀ f₁) :
    F.onCylinder.homotopyAt 1 = f₁ := by
  ext x
  exact F.apply_one x

end homotopyAt

/-- Evaluation at a point is continuous on the mapping space `map(X, Y)`. -/
theorem continuous_eval_mappingSpace (X Y : TopCat.{w}) (x : X) :
    Continuous (fun φ : TopCat.mappingSpace.{u, w} X Y => (show C(X, Y) from φ) x) := by
  let : TopologicalSpace C(X, Y) := ContinuousMap.compHausOpen.{u} X Y
  let f : C(CompHaus.of PUnit.{u + 1}, X) := ContinuousMap.const _ x
  have hpre : Continuous[ContinuousMap.compHausOpen.{u} X Y, ContinuousMap.compactOpen]
      (fun φ : C(X, Y) => φ.comp f) :=
    continuous_iInf_dom (i := CompHaus.of PUnit.{u + 1}) (continuous_iInf_dom (i := f)
      continuous_induced_dom)
  have hev : Continuous (fun φ : C(X, Y) => φ x) :=
    (continuous_eval_const PUnit.unit).comp hpre
  exact continuous_from_compactlyGenerated (fun φ : C(X, Y) => φ x) fun _ g => hev.comp g.continuous

/-- `Map(X, ∅; Y, B)` contains every continuous map `X → Y`.
Catalogue: ht-not-based-mapping-space. -/
theorem relMappingSpace_empty_surjective (X Y : TopCat.{w}) (B : Set Y) (f : C(X, Y)) :
    ∃ φ : TopCat.relMappingSpace.{u, w} X Y ∅ B, (φ.1 : C(X, Y)) = f :=
  ⟨show {φ : TopCat.mappingSpace.{u, w} X Y // Set.MapsTo (show C(X, Y) from φ) ∅ B} from
    ⟨f, Set.mapsTo_empty _ _⟩, rfl⟩

/-- The constant map at a point `b ∈ B` lies in `Map(X, A; Y, B)`.
Catalogue: ht-not-based-mapping-space. -/
theorem const_mem_relMappingSpace (X Y : TopCat.{w}) (A : Set X) (B : Set Y) (b : Y)
    (hb : b ∈ B) :
    ∃ φ : TopCat.relMappingSpace.{u, w} X Y A B, (φ.1 : C(X, Y)) = ContinuousMap.const X b :=
  ⟨show {φ : TopCat.mappingSpace.{u, w} X Y // Set.MapsTo (show C(X, Y) from φ) A B} from
    ⟨ContinuousMap.const X b, fun _ _ => hb⟩, rfl⟩

/-- `Map(X, A; Y, ∅)` is empty when `A` is nonempty.
Catalogue: ht-not-based-mapping-space. -/
theorem isEmpty_relMappingSpace_empty (X Y : TopCat.{w}) (A : Set X) (hA : A.Nonempty) :
    IsEmpty (TopCat.relMappingSpace.{u, w} X Y A ∅) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨a, ha⟩ := hA
  exact Set.notMem_empty _ (φ.2 ha)

/-- Evaluation at a point `x ∈ X` is continuous on `Map(X, A; Y, B)`.
Catalogue: ht-not-based-mapping-space. -/
theorem continuous_eval_relMappingSpace (X Y : TopCat.{w}) (A : Set X) (B : Set Y) (x : X) :
    Continuous (fun φ : TopCat.relMappingSpace.{u, w} X Y A B => (show C(X, Y) from φ.1) x) := by
  have h : Continuous (fun φ : {φ : TopCat.mappingSpace.{u, w} X Y //
      Set.MapsTo (show C(X, Y) from φ) A B} => (show C(X, Y) from φ.1) x) :=
    (continuous_eval_mappingSpace.{u, w} X Y x).comp continuous_subtype_val
  exact continuous_from_compactlyGenerated (fun φ : {φ : TopCat.mappingSpace.{u, w} X Y //
      Set.MapsTo (show C(X, Y) from φ) A B} => (show C(X, Y) from φ.1) x)
    fun _ g => h.comp g.continuous

/-- The points of `Map(X, x₀; Y, y₀)` are exactly the maps `f` with `f(x₀) = y₀`.
Catalogue: ht-not-based-mapping-space. -/
theorem exists_basedMappingSpace_iff (X : TopCat.{w}) (x₀ : X) (Y : TopCat.{w}) (y₀ : Y)
    (f : C(X, Y)) :
    (∃ φ : TopCat.basedMappingSpace.{u, w} X x₀ Y y₀, (φ.1 : C(X, Y)) = f) ↔ f x₀ = y₀ := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact φ.2 rfl
  · intro h
    refine ⟨show {φ : TopCat.mappingSpace.{u, w} X Y //
      Set.MapsTo (show C(X, Y) from φ) {x₀} {y₀}} from ⟨f, fun x hx => ?_⟩, rfl⟩
    rw [Set.mem_singleton_iff.1 hx]
    exact h

/-- Negation `Bool → Bool` does not fix the basepoint `false`, so it is not a point of
`Map(Bool, false; Bool, false)`, while the identity is.
Catalogue: ht-not-based-mapping-space. -/
theorem not_mem_basedMappingSpace_bool :
    (∃ φ : TopCat.basedMappingSpace.{0, 0} (TopCat.of Bool) false (TopCat.of Bool) false,
        (φ.1 : C(Bool, Bool)) = ContinuousMap.id Bool) ∧
      ¬ ∃ φ : TopCat.basedMappingSpace.{0, 0} (TopCat.of Bool) false (TopCat.of Bool) false,
        (φ.1 : C(Bool, Bool)) = ⟨not, continuous_of_discreteTopology⟩ := by
  refine ⟨(exists_basedMappingSpace_iff _ _ _ _ _).2 rfl, fun h => ?_⟩
  have := (exists_basedMappingSpace_iff _ _ _ _ _).1 h
  exact Bool.noConfusion this

end CompactOpenBasic.Sanity

namespace AliasAgreement.SpaceC
open Set Topology
open scoped MatrixGroups

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-not-unit-interval. -/
theorem unitInterval_agreement (x : ℝ) : x ∈ unitInterval ↔ 0 ≤ x ∧ x ≤ 1 := by
  first
  | exact Aliases.SpaceC.unitInterval_agreement
      (x := x)
  | exact Aliases.SpaceC.unitInterval_agreement
      (x := x) ..
  | (apply Aliases.SpaceC.unitInterval_agreement <;> assumption)

end AliasAgreement.SpaceC
