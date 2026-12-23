import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.InnerFlip
import Canon.Other.Proofs.Skein.ChekhovFock.QuantumFlip

/-!
# The quantum flip of Lê from that of Chekhov and Fock

Lê's skew field on the interior edges at `q` is the subfield of the interior edges in the
Chekhov–Fock skew field of all edges at `q ^ 2`, and a quantum flip there restricts to his.
-/

namespace Canon.TriangleGluing

open BasedQuantumTorus

variable {E E' F F' : Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ}

omit [IsDomain R] in
/-- A product of binomials is carried along by an algebra map. -/
theorem map_xMutationProd {A B : Type*} [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (κ : Rˣ) (n : ℕ) (x : A) :
    f (xMutationProd κ n x) = xMutationProd κ n (f x) := by
  simp [xMutationProd, map_list_prod, List.map_map, Function.comp_def]

omit [IsDomain R] in
/-- The factor of a quantum flip is carried along by an algebra map. -/
theorem map_quantumFlipFactor {A B : Type*} [DivisionRing A] [DivisionRing B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (κ : Rˣ) (s : ℤ) (x : A) :
    f (quantumFlipFactor κ s x) = quantumFlipFactor κ s (f x) := by
  simp only [quantumFlipFactor]
  split_ifs <;> simp [map_inv₀, map_xMutationProd]

omit [IsDomain R] in
/-- The parameter of the Chekhov–Fock algebra that contains Lê's algebra at `q`. -/
theorem sq_eq_inv_inv_sq (q : Rˣ) : q ^ 2 = ((q ^ 2)⁻¹)⁻¹ :=
  (inv_inv _).symm

/-- Lê's inclusion sends his variable of an interior edge to the variable of that edge. -/
theorem innerInclusion_innerFractionGen (G : TriangleGluing E F) (a : G.interiorEdges) :
    G.innerInclusion (sq_eq_inv_inv_sq q) (G.innerFractionGen q a) = G.fractionGen (q ^ 2) a :=
  innerInclusion_gen G _ a

/-- A map of Lê's fields that lies under a quantum flip at `q ^ 2` is a quantum flip of his. -/
theorem IsQuantumFlipMap.isInnerQuantumFlipMap {G : TriangleGluing E F}
    {G' : TriangleGluing E' F'} {e : E' ≃ E} {i : E}
    {Φ : FractionRing (q ^ 2) G'.skewAdjacency →ₐ[R] FractionRing (q ^ 2) G.skewAdjacency}
    (hΦ : IsQuantumFlipMap G G' (q ^ 2) e i Φ)
    {Θ : G'.InnerChekhovFockField q →ₐ[R] G.InnerChekhovFockField q}
    (hΘ : ∀ z, G.innerInclusion (sq_eq_inv_inv_sq q) (Θ z) =
      Φ (G'.innerInclusion (sq_eq_inv_inv_sq q) z)) :
    IsInnerQuantumFlipMap G G' q e i Θ := by
  refine ⟨hΦ.isFlip, fun a c ha hc => ?_, fun a b c hab hc hb => ?_,
    fun a b c hab hc hb hnf => ?_⟩
  · apply G.innerInclusion_injective (sq_eq_inv_inv_sq q)
    rw [hΘ, innerInclusion_innerFractionGen, map_inv₀, innerInclusion_innerFractionGen, hc,
      ← hΦ.map_diagonal, show (a : E') = e.symm i by simp [← ha]]
  · apply G.innerInclusion_injective (sq_eq_inv_inv_sq q)
    rw [hΘ, innerInclusion_innerFractionGen, map_mul, innerInclusion_innerFractionGen,
      innerInclusion_innerFractionGen, hc, ← hΦ.map_folded b hb,
      show (a : E') = e.symm b by simp [← hab]]
  · apply G.innerInclusion_injective (sq_eq_inv_inv_sq q)
    rw [hΘ, innerInclusion_innerFractionGen, map_mul, map_quantumFlipFactor,
      innerInclusion_innerFractionGen, innerInclusion_innerFractionGen, hc,
      ← hΦ.map_of_ne b hb hnf, show (a : E') = e.symm b by simp [← hab]]

end Canon.TriangleGluing
