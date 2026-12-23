import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Iso
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.StateSum

/-!
# State sums of isomorphic gluings

Triangulations with isomorphic gluings have the same `SO(3)` state sum and as many simplices of
each kind.

## Main results

* `Canon.GluedTriangulation.so3TuraevViroSum_eq_of_iso`
-/

noncomputable section

namespace Canon.GluedTriangulation

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {T : GluedTriangulation M}
  {T' : GluedTriangulation N} (f : T.toTetrahedralGluing.Iso T'.toTetrahedralGluing)

include f

theorem numInteriorVertices_eq_of_iso : T'.numInteriorVertices = T.numInteriorVertices :=
  (Nat.card_congr f.interiorVertexEquiv).symm

theorem spinNetworkTerm_eq_of_iso {K : Type*} [Field K] (q : Kˣ) (c : T'.Edge → ℕ) :
    T.spinNetworkTerm q (c ∘ f.edgeEquiv) = T'.spinNetworkTerm q c := by
  have hE : ∏ e, T'.edgeWeight q c e = ∏ e, T'.edgeWeight q c (f.edgeEquiv e) :=
    (f.edgeEquiv.prod_comp _).symm
  have hT : ∏ t, T'.tetrahedralWeight q c t = ∏ t, T'.tetrahedralWeight q c (f.tetrahedron t) :=
    (f.tetrahedron.prod_comp _).symm
  have hF : ∏ e, T'.thetaWeight q c e = ∏ e, T'.thetaWeight q c (f.faceEquiv e) :=
    (f.faceEquiv.prod_comp _).symm
  rw [spinNetworkTerm, spinNetworkTerm, hE, hT, hF]
  refine congrArg₂ (fun a b : K => a / b) rfl (Finset.prod_congr rfl fun e _ => ?_)
  induction e using Quot.ind with | mk a => rfl

theorem mem_so3AdmissibleColorings_iff_of_iso {r : ℕ} (c : T'.Edge → ℕ) :
    c ∘ f.edgeEquiv ∈ T.so3AdmissibleColorings r ↔ c ∈ T'.so3AdmissibleColorings r := by
  simp only [so3AdmissibleColorings, admissibleColorings, Finset.mem_filter, Fintype.mem_piFinset,
    IsAdmissibleColoring, Function.comp_apply]
  rw [f.edgeEquiv.forall_congr_right (q := fun e => c e ∈ Finset.Iic (r - 2)),
    f.edgeEquiv.forall_congr_right (q := fun e => c e ≤ r - 2),
    f.edgeEquiv.forall_congr_right (q := fun e => Even (c e)),
    ← f.tetrahedron.forall_congr_right]
  rfl

/-- Triangulations with isomorphic gluings have the same `SO(3)` state sum. -/
theorem so3TuraevViroSum_eq_of_iso (r : ℕ) (q : ℂˣ) :
    T'.so3TuraevViroSum r q = T.so3TuraevViroSum r q := by
  rw [so3TuraevViroSum, so3TuraevViroSum, numInteriorVertices_eq_of_iso f]
  congr 1
  exact Finset.sum_equiv (f.edgeEquiv.symm.arrowCongr (Equiv.refl ℕ))
    (fun c => (mem_so3AdmissibleColorings_iff_of_iso f c).symm)
    fun c _ => (spinNetworkTerm_eq_of_iso f q c).symm

end Canon.GluedTriangulation

end
