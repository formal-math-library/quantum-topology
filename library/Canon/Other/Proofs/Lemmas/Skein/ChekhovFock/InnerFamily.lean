import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.GluingInvariance
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.InnerQuantumFlip
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.QuantumFlipExchange
import Canon.Other.Proofs.Manifold.Surface.IdealTriangulation

/-!
# Coordinate changes of Lê from those of Chekhov and Fock

A composing family of coordinate changes between the skew fields of all edges at `q ^ 2` that
preserves the subfields of the interior edges restricts to a family between Lê's fields at `q`.
Re-indexings and diagonal exchanges preserve these subfields.

## Main results

* `Canon.exists_innerCoordinateChange_of_coordinateChange`
-/

noncomputable section

namespace Canon

open BasedQuantumTorus TriangleGluing

variable {S : MarkedSurface}

/-- Re-indexing preserves the interior edges. -/
theorem IdealTriangulation.IsReindexing.mem_interiorEdges_iff {T T' : IdealTriangulation S}
    {σ : Fin T'.numEdges ≃ Fin T.numEdges} (h : IdealTriangulation.IsReindexing T T' σ)
    (a : Fin T'.numEdges) : σ a ∈ T.gluing.interiorEdges ↔ a ∈ T'.gluing.interiorEdges := by
  obtain ⟨π, hπ⟩ := h.exists_faces
  rw [TriangleGluing.mem_interiorEdges_iff, TriangleGluing.mem_interiorEdges_iff, IsInteriorEdge,
    IsInteriorEdge, incidences, incidences, ncard_eq_sum_faceIncidence, ncard_eq_sum_faceIncidence,
    ← π.sum_comp fun f => faceIncidence (T.gluing.side f) (σ a)]
  refine Eq.congr_left (Finset.sum_congr rfl fun g _ => ?_)
  show faceIncidence (T.side (π g)) (σ a) = faceIncidence (T'.side g) a
  rw [← faceIncidence_congr (hπ g)]
  simp [faceIncidence]

variable {R : Type} [CommRing R] [IsDomain R] {u v : Rˣ}

/-- An isomorphism that renames the variables as a re-indexing does preserves the subfield of the
interior edges. -/
theorem IdealTriangulation.IsReindexing.map_range_innerInclusion {T T' : IdealTriangulation S}
    {σ : Fin T'.numEdges ≃ Fin T.numEdges} (h : IdealTriangulation.IsReindexing T T' σ)
    (huv : v = u⁻¹)
    (Φ : FractionRing v T'.gluing.skewAdjacency →ₐ[R] FractionRing v T.gluing.skewAdjacency)
    (hΦ : ∀ a, Φ (T'.gluing.fractionGen v a) = T.gluing.fractionGen v (σ a)) :
    (T'.gluing.innerInclusion huv).range.map Φ = (T.gluing.innerInclusion huv).range :=
  map_range_innerInclusion_of_map_gen huv Φ σ h.mem_interiorEdges_iff fun a _ => hΦ a

/-- A composing family at `q ^ 2` that renames under re-indexings, is the quantum flip on flips and
preserves the subfields of the interior edges gives a family with the same properties on Lê's
fields at `q`, which is the identity on each triangulation. -/
theorem exists_innerCoordinateChange_of_coordinateChange (S : MarkedSurface) (q : Rˣ)
    (Φ : ∀ T T' : IdealTriangulation S,
      FractionRing (q ^ 2) T'.gluing.skewAdjacency ≃ₐ[R]
        FractionRing (q ^ 2) T.gluing.skewAdjacency)
    (hcomp : ∀ T T' T'', Φ T T'' = (Φ T' T'').trans (Φ T T'))
    (hre : ∀ (T T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges),
      IdealTriangulation.IsReindexing T T' σ → ∀ a,
        Φ T T' (T'.gluing.fractionGen (q ^ 2) a) = T.gluing.fractionGen (q ^ 2) (σ a))
    (hflip : ∀ (T T' : IdealTriangulation S) (i : Fin T.numEdges) (h : T'.numEdges = T.numEdges),
      IdealTriangulation.IsFlip T T' i →
        (∀ j k l m, T.gluing.IsSquare i j k l m → j ≠ k ∧ k ≠ l ∧ l ≠ m ∧ m ≠ j) →
          IsQuantumFlipMap T.gluing T'.gluing (q ^ 2) (finCongr h) i (Φ T T').toAlgHom)
    (hrange : ∀ T T' : IdealTriangulation S,
      (T'.gluing.innerInclusion (sq_eq_inv_inv_sq q)).range.map (Φ T T').toAlgHom =
        (T.gluing.innerInclusion (sq_eq_inv_inv_sq q)).range) :
    ∃ Θ : ∀ T T' : IdealTriangulation S,
        T'.gluing.InnerChekhovFockField q ≃ₐ[R] T.gluing.InnerChekhovFockField q,
      (∀ T, Θ T T = AlgEquiv.refl) ∧
      (∀ T T' T'', Θ T T'' = (Θ T' T'').trans (Θ T T')) ∧
      (∀ (T T' : IdealTriangulation S) (σ : Fin T'.numEdges ≃ Fin T.numEdges),
        IdealTriangulation.IsReindexing T T' σ →
          ∀ (i : T'.gluing.interiorEdges) (j : T.gluing.interiorEdges), σ i = j →
            Θ T T' (T'.gluing.innerFractionGen q i) = T.gluing.innerFractionGen q j) ∧
      ∀ (T T' : IdealTriangulation S) (i : Fin T.numEdges) (h : T'.numEdges = T.numEdges),
        IdealTriangulation.IsFlip T T' i →
          (∀ j k l m, T.gluing.IsSquare i j k l m → j ≠ k ∧ k ≠ l ∧ l ≠ m ∧ m ≠ j) →
            IsInnerQuantumFlipMap T.gluing T'.gluing q (finCongr h) i (Θ T T').toAlgHom := by
  let j := fun T : IdealTriangulation S =>
    T.gluing.innerInclusion (R := R) (sq_eq_inv_inv_sq q)
  have hj : ∀ T, Function.Injective (j T) := fun T => T.gluing.innerInclusion_injective _
  choose Θ hΘ using fun T T' =>
    exists_algEquiv_comp_eq (hj T') (hj T) (Φ T T') (hrange T T')
  have hid : ∀ T z, Φ T T z = z := fun T z =>
    (Φ T T).injective (by simpa using (AlgEquiv.congr_fun (hcomp T T T) z).symm)
  refine ⟨Θ, fun T => AlgEquiv.ext fun z => hj T ?_, fun T T' T'' => AlgEquiv.ext fun z => hj T ?_,
    fun T T' σ hσ a b hab => hj T ?_, fun T T' i h hf hd =>
      (hflip T T' i h hf hd).isInnerQuantumFlipMap fun z => hΘ T T' z⟩
  · rw [hΘ, hid]
    rfl
  · rw [AlgEquiv.trans_apply, hΘ, hΘ, hΘ, hcomp T T' T'']
    rfl
  · rw [hΘ]
    show Φ T T' (j T' _) = _
    simp only [j, innerInclusion_innerFractionGen, hre T T' σ hσ, hab]

end Canon

end
