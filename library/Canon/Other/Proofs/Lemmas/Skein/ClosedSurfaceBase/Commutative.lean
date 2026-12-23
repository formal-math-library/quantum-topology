import Canon.Other.Proofs.Lemmas.Skein.Homotopy.UnionProduct
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# Skein algebras at a parameter equal to its inverse

When `A = A⁻¹`, in particular at `A = ±1`, crossings may be changed freely, so the stacking product
is the union product of the skein module of the thickened surface and is commutative.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon.SkeinAlgebra

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}

/-- The skein algebra of a surface is commutative when the parameter is its own inverse. -/
theorem mul_comm_of_eq_inv (hE : finrank ℝ E = 2) (hA : (A : R) = ↑A⁻¹)
    (a b : SkeinAlgebra o R A) : a * b = b * a := by
  obtain ⟨μ, hμ, hcomm, -⟩ := exists_isUnionProduct (R := R) (A := A) (thickeningOrientation o)
    (by rw [finrank_prod, hE, finrank_self]) hA
  have hraise : ∀ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      (L.map contMDiff_raise raise_injective injective_mfderiv_raise).IsIsotopic L := fun L => by
    convert FramedLink.isIsotopic_map_vmap upperHalf L using 3
    exact raise_eq_vmap
  have hlower : ∀ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      (L.map contMDiff_lower lower_injective injective_mfderiv_lower).IsIsotopic L := fun L => by
    convert FramedLink.isIsotopic_map_vmap lowerHalf L using 3
    exact lower_eq_vmap
  have hmul : ∀ L K : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      mk o R A L * mk o R A K =
        μ (SkeinModule.mk (thickeningOrientation o) R A L)
          (SkeinModule.mk (thickeningOrientation o) R A K) := fun L K => by
    rw [mk_mul_mk, ← SkeinModule.mk_eq_mk_of_isIsotopic (hraise L),
      ← SkeinModule.mk_eq_mk_of_isIsotopic (hlower K)]
    exact (hμ _ _ _ (FramedLink.isDisjointUnion_union _ _ _)).symm
  induction a using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd x y hx hy => rw [add_mul, mul_add, hx, hy]
  | hmk r L =>
  induction b using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd x y hx hy => rw [mul_add, add_mul, hx, hy]
  | hmk s K =>
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm, hmul, hmul, hcomm]

/-- The skein algebra of a surface at the parameters `1` and `-1` is commutative. -/
theorem mul_comm_of_eq_one_or_neg_one (hE : finrank ℝ E = 2) {ε : Rˣ} (hε : ε = 1 ∨ ε = -1)
    (a b : SkeinAlgebra o R ε) : a * b = b * a :=
  mul_comm_of_eq_inv hE (by rcases hε with rfl | rfl <;> simp) a b

end Canon.SkeinAlgebra
