import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.GluingPi
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.Adjacency
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.CornerMatrix
import Canon.Other.Proofs.Skein.ChekhovFock.Algebra

/-!
# Tensor products over the faces and the balanced algebra

The skew adjacency form of a triangulation is the sum of the forms of its faces, and also of the
forms of any pieces with the same faces. So the quantum torus of a triangulation embeds in the
tensor product of those of its faces or pieces. A tensor product of monomials that give each edge
the same exponent from both sides and have even sums on the faces comes from one balanced
monomial, so sums of such tensors, such as state sums, come from the balanced algebra.
-/

noncomputable section

open scoped TensorProduct
open Matrix Canon.BasedQuantumTorus

namespace Canon.TriangleGluing

variable {R : Type*} [CommRing R] {E F : Type*} (G : TriangleGluing E F) (ω : Rˣ)

/-- The skew adjacency form is a sum over the corners of the faces. -/
theorem dotProduct_skewAdjacency_mulVec [Fintype E] [Fintype F] (a b : E → ℤ) :
    a ⬝ᵥ G.skewAdjacency *ᵥ b =
      ∑ f, ∑ m, (a (G.side f (m + 1)) * b (G.side f m) -
        a (G.side f m) * b (G.side f (m + 1))) := by
  classical
  simp only [dotProduct, mulVec, skewAdjacency_eq_sum, faceSkew, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, h]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  conv_lhs => enter [2, h]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_and, Finset.sum_ite_eq]

/-- The skew adjacency form is the sum of the forms of single triangles, one for each face. -/
theorem dotProduct_skewAdjacency_mulVec_eq_sum_faceMatrix [Fintype E] [Fintype F]
    (a b : E → ℤ) :
    a ⬝ᵥ G.skewAdjacency *ᵥ b =
      ∑ f, (a ∘ G.side f) ⬝ᵥ QuantumTrace.faceMatrix *ᵥ (b ∘ G.side f) := by
  rw [dotProduct_skewAdjacency_mulVec]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [QuantumTrace.faceMatrix_form, Fin.sum_univ_three, Fin.isValue]
  ring

/-- The twists of the triangles multiply to that of the triangulation. -/
theorem prod_zpow_faceMatrix [Fintype E] [Fintype F] (a b : E → ℤ) :
    ∏ f, ω ^ ((a ∘ G.side f) ⬝ᵥ QuantumTrace.faceMatrix *ᵥ (b ∘ G.side f)) =
      ω ^ (a ⬝ᵥ G.skewAdjacency *ᵥ b) := by
  rw [dotProduct_skewAdjacency_mulVec_eq_sum_faceMatrix]
  exact (map_sum (zmultiplesHom _ (Additive.ofMul ω)) _ _).symm

/-- A balanced monomial lies in the balanced algebra. -/
theorem monomial_mem_balancedAlgebra [Fintype E] {a : E → ℤ} (ha : G.IsBalanced a) :
    monomial ω G.skewAdjacency a ∈ G.balancedAlgebra ω :=
  Submodule.subset_span (R := R) (Set.mem_image_of_mem _ ha)

section Pieces

variable {n : Type*} {κ : n → Type*} {Φ : n → Type*} {H : ∀ k, TriangleGluing (κ k) (Φ k)}
  {π : ∀ k, κ k → E} (φ : (Σ k, Φ k) ≃ F)

/-- Exponents are balanced when they are so on pieces with the same faces. -/
theorem isBalanced_of_pieces (hπ : ∀ k f, IsRotation (π k ∘ (H k).side f) (G.side (φ ⟨k, f⟩)))
    {a : E → ℤ} (ha : ∀ k, (H k).IsBalanced (a ∘ π k)) : G.IsBalanced a := by
  intro f
  obtain ⟨⟨k, t⟩, rfl⟩ := φ.surjective f
  have h := (hπ k t).sum_eq fun _ y => a y
  simp only [Fin.sum_univ_three, Function.comp_apply] at h
  rw [← h]
  exact ha k t

variable [Fintype E] [Fintype F] [Fintype n] [∀ k, Fintype (κ k)] [∀ k, Fintype (Φ k)]

/-- The skew adjacency form is the sum of the forms of pieces with the same faces, each face
possibly with its sides renamed and rotated. -/
theorem dotProduct_skewAdjacency_mulVec_eq_sum_pieces
    (hπ : ∀ k f, IsRotation (π k ∘ (H k).side f) (G.side (φ ⟨k, f⟩))) (a b : E → ℤ) :
    a ⬝ᵥ G.skewAdjacency *ᵥ b =
      ∑ k, (a ∘ π k) ⬝ᵥ (H k).skewAdjacency *ᵥ (b ∘ π k) := by
  simp only [dotProduct_skewAdjacency_mulVec]
  rw [← φ.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
  exact ((hπ k t).sum_eq fun x y => a x * b y - a y * b x).symm

/-- The twists of pieces with the same faces multiply to that of the triangulation. -/
theorem prod_zpow_pieces
    (hπ : ∀ k f, IsRotation (π k ∘ (H k).side f) (G.side (φ ⟨k, f⟩))) (a b : E → ℤ) :
    ∏ k, ω ^ ((a ∘ π k) ⬝ᵥ (H k).skewAdjacency *ᵥ (b ∘ π k)) =
      ω ^ (a ⬝ᵥ G.skewAdjacency *ᵥ b) := by
  rw [G.dotProduct_skewAdjacency_mulVec_eq_sum_pieces φ hπ]
  exact (map_sum (zmultiplesHom _ (Additive.ofMul ω)) _ _).symm

omit [Fintype F] [∀ k, Fintype (Φ k)] in
/-- A tensor product over pieces of multiples of balanced monomials comes from the balanced
algebra when their exponents agree on the edges over the same edge. -/
theorem tprod_mem_map_balancedAlgebra
    (hπ : ∀ k f, IsRotation (π k ∘ (H k).side f) (G.side (φ ⟨k, f⟩))) {b : ∀ k, κ k → ℤ}
    (hb : ∀ k k' e e', π k e = π k' e' → b k e = b k' e')
    (hbal : ∀ k, (H k).IsBalanced (b k))
    {x : ∀ k, (H k).ChekhovFockAlgebra ω}
    (hx : ∀ k, x k ∈ Submodule.span R {monomial ω (H k).skewAdjacency (b k)}) :
    PiTensorProduct.tprod R x ∈ (G.balancedAlgebra ω).toSubmodule.map
      (gluingMapPi ω G.skewAdjacency ω (fun k => (H k).skewAdjacency) π) :=
  tprod_mem_map_gluingMapPi hb
    (fun _ ha => G.monomial_mem_balancedAlgebra ω
      (G.isBalanced_of_pieces φ hπ fun k => (ha k).symm ▸ hbal k)) hx

end Pieces

end Canon.TriangleGluing
