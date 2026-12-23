/-
Basics: the stratified spaces of the form `ℝ^k × C(L)`.
-/
import Canon.Topology.Stratified.CZero
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Basics

The local models of stratified spaces are the products `ℝ^k × C(L)` of a Euclidean space with the
open cone of a compact `C⁰` stratified space `L`. Their least stratum is `ℝ^k × {∗}`, the cone
locus.

## Main definitions

* `Topology.StratifiedSpace.euclideanCone k L`: the stratified space `ℝ^k × C(L)`.
* `IsCZeroBasic X`: the space `X` is a basic, that is, isomorphic to some `ℝ^k × C(L)`.
-/

open Topology

universe u

noncomputable section

/-- The product `ℝ^k × C(L)` of a Euclidean space with the open cone of a compact stratified space
`L` over the poset `P`, stratified over `P^⊳` through the cone coordinate. -/
def Topology.StratifiedSpace.euclideanCone (k : ℕ) (L : StratifiedSpace.{u})
    [CompactSpace L.carrier] : StratifiedSpace.{u} where
  carrier := EuclideanSpace ℝ (Fin k) × OpenCone L.carrier
  poset := WithBot L.poset
  strat := ⟨fun z => L.openConeStrat z.2, L.continuous_openConeStrat.comp continuous_snd⟩
  continuous_toUpperSet := L.continuous_toUpperSet_openConeStrat.comp continuous_snd

/-- A **basic** in the `C⁰` sense: a stratified space isomorphic to `ℝ^k × C(L)` for a natural
number `k` and a compact `C⁰` stratified space `L`. An isomorphism is a homeomorphism lying over an
isomorphism of the posets. No atlas is part of the notion.

See more: ayala-francis-tanaka-stratified p.7
Convention: the `C⁰` stratified space `ℝ^i × C(Z)` that the source also refers to as a basic, with no atlas on `Z`; `C(Z)` is `ℝ≥0 × Z` with the zero level collapsed. -/
def IsCZeroBasic (X : StratifiedSpace.{u}) : Prop :=
  ∃ (k : ℕ) (L : StratifiedSpace.{u}) (_ : CompactSpace L.carrier), IsCZeroStratified L ∧
    ∃ (φ : X.carrier ≃ₜ (L.euclideanCone k).carrier) (e : X.poset ≃o (L.euclideanCone k).poset),
      ∀ x, (L.euclideanCone k).strat (φ x) =
        WithUpper.toUpper (e (WithUpper.ofUpper (X.strat x)))

end
