import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Sums over the connected components

A sum over the components of a topological invariant of each is additive over a clopen set and its
complement, and is itself an invariant.

## Main results

* `Canon.finsum_connectedComponents_eq_add`
* `Canon.finsum_connectedComponents_congr`
-/

noncomputable section

open Set Function Topology

namespace Canon

universe u v

variable {X : Type u} [TopologicalSpace X] {M : Type*} [AddCommMonoid M]

/-- A sum over components of a topological invariant is additive over a clopen set and its
complement. -/
theorem finsum_connectedComponents_eq_add [Finite (ConnectedComponents X)]
    (f : ∀ (Z : Type u) [TopologicalSpace Z], M)
    (hf : ∀ (Z Z' : Type u) [TopologicalSpace Z] [TopologicalSpace Z'], Z ≃ₜ Z' → f Z = f Z')
    {A : Set X} (hA : IsClopen A) :
    ∑ᶠ c : ConnectedComponents X, f (ConnectedComponents.mk ⁻¹' {c} : Set X) =
      (∑ᶠ c : ConnectedComponents A, f (ConnectedComponents.mk ⁻¹' {c} : Set A)) +
        ∑ᶠ c : ConnectedComponents (Aᶜ : Set X),
          f (ConnectedComponents.mk ⁻¹' {c} : Set (Aᶜ : Set X)) := by
  let U : Bool → Set X := fun b => bif b then A else Aᶜ
  have hU : ∀ b, IsClopen (U b) := fun b => by cases b <;> simp [U, hA, hA.compl]
  have hd : Pairwise (Disjoint on U) := by
    intro a b hab
    cases a <;> cases b <;> simp_all [U, onFun, disjoint_compl_left, disjoint_compl_right]
  classical
  have hun : ⋃ b, U b = univ := eq_univ_of_forall fun x => mem_iUnion.2
    (if hx : x ∈ A then ⟨true, hx⟩ else ⟨false, hx⟩)
  let φ := (ConnectedComponents.equivOfIsClopen hU hd hun).symm
  have hfin : Finite (Σ b, ConnectedComponents (U b)) := Finite.of_equiv _ φ.symm
  have : ∀ b, Finite (ConnectedComponents (U b)) := fun b =>
    Finite.of_injective (Sigma.mk (β := fun b => ConnectedComponents (U b)) b) sigma_mk_injective
  have key : ∀ b (c : ConnectedComponents (U b)),
      f (ConnectedComponents.mk ⁻¹' {φ ⟨b, c⟩} : Set X) =
        f (ConnectedComponents.mk ⁻¹' {c} : Set (U b)) := fun b c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [show φ ⟨b, (x : ConnectedComponents (U b))⟩ = ((x : X) : ConnectedComponents X) from rfl,
      connectedComponents_preimage_singleton, connectedComponents_preimage_singleton]
    refine (hf _ _ ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr ?_))).symm
    rw [← connectedComponentIn_eq_image x.2, (hU b).connectedComponentIn_eq x.2]
  have := fun b => Fintype.ofFinite (ConnectedComponents (U b))
  have := Fintype.ofFinite (ConnectedComponents X)
  rw [finsum_eq_sum_of_fintype, ← φ.sum_comp, Fintype.sum_sigma, Fintype.sum_bool]
  simp only [key]
  exact congrArg₂ (· + ·) (finsum_eq_sum_of_fintype _).symm (finsum_eq_sum_of_fintype _).symm

/-- A sum over components of a topological invariant is one. -/
theorem finsum_connectedComponents_congr (f : ∀ (Z : Type u) [TopologicalSpace Z], M)
    (g : ∀ (Z : Type v) [TopologicalSpace Z], M)
    (hf : ∀ (Z : Type u) (Z' : Type v) [TopologicalSpace Z] [TopologicalSpace Z'],
      Z ≃ₜ Z' → f Z = g Z')
    {Y : Type v} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ∑ᶠ c : ConnectedComponents X, f (ConnectedComponents.mk ⁻¹' {c} : Set X) =
      ∑ᶠ c : ConnectedComponents Y, g (ConnectedComponents.mk ⁻¹' {c} : Set Y) := by
  let φ : ConnectedComponents X ≃ ConnectedComponents Y :=
    { toFun := e.continuous.connectedComponentsMap
      invFun := e.symm.continuous.connectedComponentsMap
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        simp [Continuous.connectedComponentsMap, Continuous.connectedComponentsLift_apply_coe]
      right_inv := fun c => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        simp [Continuous.connectedComponentsMap, Continuous.connectedComponentsLift_apply_coe] }
  refine finsum_eq_of_bijective φ φ.bijective fun c => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have himage : e '' connectedComponent x = connectedComponent (e x) := by
    refine (e.continuous.image_connectedComponent_subset x).antisymm fun y hy => ?_
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simpa using e.symm.continuous.image_connectedComponent_subset (e x) ⟨y, hy, rfl⟩
  rw [show φ (x : ConnectedComponents X) = ((e x : Y) : ConnectedComponents Y) from by
      simp [φ, Continuous.connectedComponentsMap, Continuous.connectedComponentsLift_apply_coe],
    connectedComponents_preimage_singleton, connectedComponents_preimage_singleton]
  exact hf _ _ ((e.image (connectedComponent x)).trans (Homeomorph.setCongr himage))

end Canon

end
