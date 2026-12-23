import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.CoordinateUniqueness
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.InnerFamily

/-!
# Coordinate changes from a potential

If the skew fields of the Chekhov–Fock algebras of all ideal triangulations are identified with one
algebra, compatibly with re-indexings and with every diagonal exchange, then comparing through that
algebra gives the families of coordinate changes of Hiatt, Bonahon–Wong, Lê and Bonahon–Liu.

## Main results

* `Canon.IdealTriangulation.exists_coordinateChange_of_potential`
* `Canon.IdealTriangulation.exists_innerCoordinateChange_of_potential`
* `Canon.IdealTriangulation.existsUnique_coordinateChange_of_potential`
-/

noncomputable section

namespace Canon.IdealTriangulation

open BasedQuantumTorus TriangleGluing

variable {S : MarkedSurface} {R : Type} [CommRing R] [IsDomain R] {q : Rˣ}
variable {A : Type*} [Semiring A] [Algebra R A]
variable (Ψ : ∀ T : IdealTriangulation S, FractionRing q T.gluing.skewAdjacency ≃ₐ[R] A)

/-- The comparison of two triangulations through the common algebra. -/
def compare (T T' : IdealTriangulation S) :
    FractionRing q T'.gluing.skewAdjacency ≃ₐ[R] FractionRing q T.gluing.skewAdjacency :=
  (Ψ T').trans (Ψ T).symm

/-- Comparisons compose. -/
theorem compare_trans (T T' T'' : IdealTriangulation S) :
    compare Ψ T T'' = (compare Ψ T' T'').trans (compare Ψ T T') := by
  ext x
  simp [compare]

variable (hre : ∀ (T T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges),
    IsReindexing T T' σ →
      ∀ a, Ψ T' (T'.gluing.fractionGen q a) = Ψ T (T.gluing.fractionGen q (σ a)))

include hre in
/-- Comparisons rename the generators under re-indexing. -/
theorem compare_of_isReindexing (T T' : IdealTriangulation S)
    (σ : Fin T'.numEdges ≃ Fin T.numEdges) (hσ : IsReindexing T T' σ) (a : Fin T'.numEdges) :
    compare Ψ T T' (T'.gluing.fractionGen q a) = T.gluing.fractionGen q (σ a) := by
  simp [compare, hre T T' σ hσ]

variable (hflip : ∀ (T T' : IdealTriangulation S) (i : Fin T.numEdges)
    (h : T'.numEdges = T.numEdges), IsFlip T T' i →
      IsDiagonalExchangeMap T.gluing T'.gluing q (finCongr h) i (compare Ψ T T').toAlgHom)

include hre hflip in
/-- A compatible identification with one algebra gives a composing family that renames generators
under re-indexings and is the quantum flip map on squares without equal adjacent sides. -/
theorem exists_coordinateChange_of_potential :
    ∃ Φ : ∀ T T' : IdealTriangulation S,
        FractionRing q T'.gluing.skewAdjacency ≃ₐ[R] FractionRing q T.gluing.skewAdjacency,
      (∀ T T' T'', Φ T T'' = (Φ T' T'').trans (Φ T T')) ∧
      (∀ (T T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges),
        IsReindexing T T' σ → ∀ i,
          Φ T T' (toFractionRing q _ (gen q T'.gluing.skewAdjacency i)) =
            toFractionRing q _ (gen q T.gluing.skewAdjacency (σ i))) ∧
      ∀ (T T' : IdealTriangulation S) (i : Fin T.numEdges) (h : T'.numEdges = T.numEdges),
        IsFlip T T' i →
          (∀ j k l m, T.gluing.IsSquare i j k l m → j ≠ k ∧ k ≠ l ∧ l ≠ m ∧ m ≠ j) →
            IsQuantumFlipMap T.gluing T'.gluing q (finCongr h) i (Φ T T').toAlgHom :=
  ⟨compare Ψ, compare_trans Ψ, compare_of_isReindexing Ψ hre,
    fun T T' i h hf _ => (hflip T T' i h hf).isQuantumFlipMap⟩

include hre hflip in
/-- The same identification gives the one family of Bonahon and Liu, provided that any two
triangulations are joined by re-indexings and diagonal exchanges. -/
theorem existsUnique_coordinateChange_of_potential
    (hgl : ∀ (T T' : IdealTriangulation S) (i : Fin T.numEdges), IsFlip T T' i →
      ∃ h : T'.numEdges = T.numEdges, T.gluing.IsFlip (T'.gluing.relabel (finCongr h)) i)
    (hconn : ∀ T T' : IdealTriangulation S, Relation.ReflTransGen Step T T') :
    ∃! Φ : ∀ T T' : IdealTriangulation S,
        FractionRing q T'.gluing.skewAdjacency ≃ₐ[R] FractionRing q T.gluing.skewAdjacency,
      (∀ T T' T'', Φ T T'' = (Φ T' T'').trans (Φ T T')) ∧
      (∀ (T T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges),
        IsReindexing T T' σ → ∀ i,
          Φ T T' (toFractionRing q _ (gen q T'.gluing.skewAdjacency i)) =
            toFractionRing q _ (gen q T.gluing.skewAdjacency (σ i))) ∧
      ∀ (T T' : IdealTriangulation S) (i : Fin T.numEdges) (h : T'.numEdges = T.numEdges),
        IsFlip T T' i →
          (∀ j k l m, T.gluing.IsSquare i j k l m → j ≠ m ∧ k ≠ l ∧ (k = m → j = l)) →
            IsDiagonalExchangeMap T.gluing T'.gluing q (finCongr h) i (Φ T T').toAlgHom := by
  refine ⟨compare Ψ, ⟨compare_trans Ψ, compare_of_isReindexing Ψ hre,
    fun T T' i h hf _ => hflip T T' i h hf⟩, fun Φ ⟨h₁, h₂, h₃⟩ => funext fun T => funext fun T' =>
      coordinateChange_eq_of_steps hgl h₁ (compare_trans Ψ) h₂ (compare_of_isReindexing Ψ hre) h₃
        (fun T T' i h hf _ => hflip T T' i h hf) (hconn T T')⟩

end Canon.IdealTriangulation

namespace Canon.IdealTriangulation

open BasedQuantumTorus TriangleGluing

variable {S : MarkedSurface} {R : Type} [CommRing R] [IsDomain R] {q : Rˣ}
variable {A : Type*} [Semiring A] [Algebra R A]
variable (Ψ : ∀ T : IdealTriangulation S, FractionRing (q ^ 2) T.gluing.skewAdjacency ≃ₐ[R] A)
variable (hre : ∀ (T T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges),
    IsReindexing T T' σ →
      ∀ a, Ψ T' (T'.gluing.fractionGen (q ^ 2) a) = Ψ T (T.gluing.fractionGen (q ^ 2) (σ a)))
variable (hflip : ∀ (T T' : IdealTriangulation S) (i : Fin T.numEdges)
    (h : T'.numEdges = T.numEdges), IsFlip T T' i →
      IsDiagonalExchangeMap T.gluing T'.gluing (q ^ 2) (finCongr h) i (compare Ψ T T').toAlgHom)

include hre hflip in
/-- An identification with one algebra under which the subfields of the interior edges all have
the same image gives Lê's family. -/
theorem exists_innerCoordinateChange_of_potential
    (B : Subalgebra R A) (hB : ∀ T : IdealTriangulation S,
      (T.gluing.innerInclusion (sq_eq_inv_inv_sq q)).range.map (Ψ T).toAlgHom = B) :
    ∃ Θ : ∀ T T' : IdealTriangulation S,
        T'.gluing.InnerChekhovFockField q ≃ₐ[R] T.gluing.InnerChekhovFockField q,
      (∀ T, Θ T T = AlgEquiv.refl) ∧
      (∀ T T' T'', Θ T T'' = (Θ T' T'').trans (Θ T T')) ∧
      (∀ (T T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges),
        IsReindexing T T' σ →
          ∀ (i : T'.gluing.interiorEdges) (j : T.gluing.interiorEdges), σ i = j →
            Θ T T' (T'.gluing.innerFractionGen q i) = T.gluing.innerFractionGen q j) ∧
      ∀ (T T' : IdealTriangulation S) (i : Fin T.numEdges) (h : T'.numEdges = T.numEdges),
        IsFlip T T' i →
          (∀ j k l m, T.gluing.IsSquare i j k l m → j ≠ k ∧ k ≠ l ∧ l ≠ m ∧ m ≠ j) →
            IsInnerQuantumFlipMap T.gluing T'.gluing q (finCongr h) i (Θ T T').toAlgHom := by
  refine exists_innerCoordinateChange_of_coordinateChange S q (compare Ψ) (compare_trans Ψ)
    (compare_of_isReindexing Ψ hre) (fun T T' i h hf _ => (hflip T T' i h hf).isQuantumFlipMap)
    fun T T' => ?_
  have hc : (compare Ψ T T').toAlgHom = (Ψ T).symm.toAlgHom.comp (Ψ T').toAlgHom := rfl
  have hs : (Ψ T).symm.toAlgHom.comp (Ψ T).toAlgHom = AlgHom.id R _ :=
    AlgHom.ext fun x => (Ψ T).symm_apply_apply x
  rw [hc, ← Subalgebra.map_map, hB T', ← hB T, Subalgebra.map_map, hs, Subalgebra.map_id]

end Canon.IdealTriangulation

end
