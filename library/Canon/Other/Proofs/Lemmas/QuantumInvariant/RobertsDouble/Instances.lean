import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.OfComplex
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.BarycentricInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.LevelVertexFamily
import Canon.Other.Proofs.Lemmas.StateSum.LabelInvariance

/-!
# Consequences of the vertices of `PSU(2)_k`

The vertices on the simple objects of even colours give the `SO(3)` weights the identities of the
elementary moves, so the state sum is invariant under barycentric subdivision at every root of odd
order, and they make the weighted sum of the simplicial invariants of an ordered complex in
`PSU(2)_k` the spin network sum of its gluing.

## Main results

* `Canon.RobertsDouble.hasMoveIdentities_of_odd`
* `Canon.RobertsDouble.sum_simplicialInvariant_rep_eq_sum_spinNetworkTerm`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.RobertsDouble

open StateSum Sl2Level TruncatedGluing

variable {r : ℕ} {q : ℂˣ}

/-- The identities of the elementary moves of the `SO(3)` weights at an odd `r ≥ 3`. -/
theorem hasMoveIdentities_of_odd (hodd : Odd r) (hr : 3 ≤ r)
    (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) r) :
    HasMoveIdentities r q (so3TuraevViroEta r q ^ 2)⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have hk : Odd k := by simpa [parity_simps] using hodd
  have := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ
    (C := (integer k).prop.FullSubcategory)
  exact hasMoveIdentities_of_isVertexFamily hk isVertexFamily_colourVertex hq

variable {k : ℕ} [IsFiniteSemisimpleSpherical ℂ (integer k).prop.FullSubcategory]

open Classical in
/-- The sum over the simple classes of `PSU(2)_k` of the weighted simplicial invariants of `S` is
the spin network sum of a triangulation by the gluing of `S`. -/
theorem sum_simplicialInvariant_rep_eq_sum_spinNetworkTerm
    [Fintype (SimpleClass (integer k).prop.FullSubcategory)]
    {V : Type} [DecidableEq V] [Fintype V] (S : OrientedSingularManifold V) {I : Set V}
    {M : Type*} [TopologicalSpace M] (T : GluedTriangulation M)
    (hT : T.toTetrahedralGluing = gluingOfComplex S I) :
    ∑ j : S.Simplex 1 → SimpleClass (integer k).prop.FullSubcategory,
        simplicialInvariant ℂ S (fun e => (j e).rep) * ∏ e, qdim ℂ (j e).rep =
      ∑ c ∈ T.so3AdmissibleColorings (k + 2), T.spinNetworkTerm (param k) c := by
  have h := isVertexFamily_colourVertex (k := k)
  obtain ⟨G, e⟩ := T
  obtain rfl : G = gluingOfComplex S I := hT
  rw [← sum_simplicialInvariant_eq_sum_spinNetworkTerm S ⟨gluingOfComplex S I, e⟩ (Equiv.refl _)
    (edgeEquiv S I).symm (faceEquiv S I).symm
    (fun τ a b hab => (Equiv.eq_symm_apply _).2 (edgeEquiv_edge τ hab))
    (fun τ i => (Equiv.eq_symm_apply _).2 (faceEquiv_face (τ, i)))
    (k + 2) (param k) colourObj Subtype.val Subtype.val_injective
    (fun n => ⟨fun ⟨a, ha⟩ =>
      ha ▸ (Finset.mem_filter.1 a.2).imp_left Finset.mem_Iic.1,
      fun hn => ⟨⟨n, by simpa using hn⟩, rfl⟩⟩)
    h.qdim_eq colourVertex colourCovertex h.finrank_zero h.finrank_one h.pairing h.pos h.neg]
  let E : Colour (k + 2) ≃ SimpleClass (integer k).prop.FullSubcategory :=
    (colourIndexEquiv k).trans (integerClassEquiv k)
  let φ : ∀ a, colourObj a ≅ (E a).rep := fun a => (rep_integerClassEquiv_iso _).some.symm
  symm
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => E) _ _ fun j => ?_
  simp only [Equiv.piCongrRight_apply, Pi.map_apply]
  rw [simplicialInvariant_congr S fun e => φ (j e)]
  exact congrArg _ (Finset.prod_congr rfl fun e _ => qdim_congr (φ (j e)))

end Canon.RobertsDouble

end
