import Canon.Other.Proofs.Lemmas.StateSum.Multilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The simplicial invariant without multiplicities

When every state space of a triangle is at most a line, the simplicial invariant is the product
of the values of the tetrahedra on any vectors spanning these lines, divided by the products of
each vector with its dual vector; it vanishes when one of the spaces is zero. With one choice of
vectors for every triple of labels this is the form of a spin network sum.

## Main results

* `Canon.StateSum.simplicialInvariant_eq_prod_div`
* `Canon.StateSum.simplicialInvariant_eq_zero`
* `Canon.StateSum.simplicialInvariant_eq_of_vertices`
-/

open CategoryTheory MonoidalCategory Module

namespace Canon.StateSum

universe w v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C]
  {V : Type t} [DecidableEq V] [Fintype V] (M : OrientedSingularManifold V)

section Labelling

variable (l : M.Simplex 1 → C)

/-- The pairing of the states and dual states of a triangle. -/
noncomputable abbrev facePairing (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    [IsFiniteSemisimpleSpherical k C] (s : M.Simplex 2) :
    faceSpace M l s →ₗ[k] dualFaceSpace M l s →ₗ[k] k :=
  homTracePairing k (l (s.edge 0 2 (by decide)))
    (l (s.edge 1 2 (by decide)) ⊗ l (s.edge 0 1 (by decide)))

/-- A labelling with a triangle without states has invariant zero. -/
theorem simplicialInvariant_eq_zero (s : M.Simplex 2)
    (h : finrank k (faceSpace M l s) = 0) : simplicialInvariant k M l = 0 := by
  rw [simplicialInvariant, pairingContraction]
  refine Finset.sum_eq_zero fun i _ => absurd ((i s).isLt.trans_eq h) (Nat.not_lt_zero _)

open Classical in
/-- With a line of states at every triangle the invariant is the product of the values of the
tetrahedra on spanning vectors, over the product of their pairings. -/
theorem simplicialInvariant_eq_prod_div (x : ∀ s, faceSpace M l s)
    (y : ∀ s, dualFaceSpace M l s)
    (hrank : ∀ s, finrank k (faceSpace M l s) = 1)
    (hxy : ∀ s, facePairing M l k s (x s) (y s) ≠ 0) :
    simplicialInvariant k M l =
      (∏ τ, tetrahedronValue k M l x y τ) /
        ∏ s, facePairing M l k s (x s) (y s) := by
  let c : M.Simplex 2 → k := fun s => (facePairing M l k s (x s) (y s))⁻¹
  have hne : ∀ s, c s • x s ≠ 0 := fun s => smul_ne_zero (inv_ne_zero (hxy s)) fun hs =>
    hxy s (by rw [hs, map_zero, LinearMap.zero_apply])
  let b : ∀ s, Basis PUnit.{1} k (faceSpace M l s) := fun s =>
    FiniteDimensional.basisSingleton PUnit.{1} (hrank s) (c s • x s) (hne s)
  have hb : ∀ s j, b s j = c s • x s := fun s j =>
    FiniteDimensional.basisSingleton_apply _ _ _ _ j
  have hy : ∀ s, y s = pairingDualBasis (facePairing M l k s)
      (homTracePairing_flip_bijective k _ _) (b s) PUnit.unit := fun s =>
    eq_pairingDualBasis _ _ _ _ _ fun i => by
      rw [hb, map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ (hxy s), if_pos rfl]
  rw [simplicialInvariant_eq_sum k M l b, Fintype.sum_unique]
  simp only [hb, ← hy]
  change totalValueMultilinear k M l (fun s => c s • x s) y = _
  rw [MultilinearMap.map_smul_univ, smul_apply, smul_eq_mul, Finset.prod_inv_distrib,
    div_eq_mul_inv, mul_comm]
  rfl

end Labelling

open Classical in
/-- With one pair of vectors for every triple of labels, pairing to `θ`, with the values `tet` on
the tetrahedra of both orientations, the invariant is the product of `tet` over that of `θ` when
every triangle is admissible, and zero otherwise. -/
theorem simplicialInvariant_eq_of_vertices {ι : Type*} (J : ι → C) (P : ι → ι → ι → Prop)
    (θ : ι → ι → ι → k) (tet : ι → ι → ι → ι → ι → ι → k)
    (x : ∀ a b c, triangleSpace (J a) (J b) (J c))
    (y : ∀ a b c, dualTriangleSpace (J a) (J b) (J c))
    (hzero : ∀ a b c, ¬ P a b c → finrank k (triangleSpace (J a) (J b) (J c)) = 0)
    (hrank : ∀ a b c, P a b c → finrank k (triangleSpace (J a) (J b) (J c)) = 1)
    (hθ : ∀ a b c, P a b c →
      homTracePairing k (J b) (J a ⊗ J c) (x a b c) (y a b c) = θ a b c ∧ θ a b c ≠ 0)
    (hpos : ∀ a b c d e f, P d f b → P c b a → P d e c → P e f a →
      tetrahedronPos k (x d f b) (x c b a) (y d e c) (y e f a) = tet a b c d e f)
    (hneg : ∀ a b c d e f, P d f b → P c b a → P d e c → P e f a →
      tetrahedronNeg k (x d e c) (x e f a) (y d f b) (y c b a) = tet a b c d e f)
    (j : M.Simplex 1 → ι) :
    simplicialInvariant k M (fun e => J (j e)) =
      if ∀ s : M.Simplex 2, P (j (s.edge 1 2 (by decide))) (j (s.edge 0 2 (by decide)))
          (j (s.edge 0 1 (by decide))) then
        (∏ τ : M.Simplex 3, tet (j (τ.edge 0 1 (by decide))) (j (τ.edge 0 2 (by decide)))
            (j (τ.edge 1 2 (by decide))) (j (τ.edge 2 3 (by decide)))
            (j (τ.edge 1 3 (by decide))) (j (τ.edge 0 3 (by decide)))) /
          ∏ s : M.Simplex 2, θ (j (s.edge 1 2 (by decide))) (j (s.edge 0 2 (by decide)))
            (j (s.edge 0 1 (by decide)))
      else 0 := by
  split_ifs with h
  · rw [simplicialInvariant_eq_prod_div M _ (fun s => x _ _ _) (fun s => y _ _ _)
      (fun s => hrank _ _ _ (h s)) fun s => ((hθ _ _ _ (h s)).1).symm ▸ (hθ _ _ _ (h s)).2]
    refine congrArg₂ (· / ·) (Finset.prod_congr rfl fun τ _ => ?_)
      (Finset.prod_congr rfl fun s _ => (hθ _ _ _ (h s)).1)
    unfold tetrahedronValue
    split_ifs
    · exact hpos _ _ _ _ _ _ (h (τ.face 1)) (h (τ.face 3)) (h (τ.face 0)) (h (τ.face 2))
    · exact hneg _ _ _ _ _ _ (h (τ.face 1)) (h (τ.face 3)) (h (τ.face 0)) (h (τ.face 2))
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact simplicialInvariant_eq_zero M _ s (hzero _ _ _ hs)

end Canon.StateSum
