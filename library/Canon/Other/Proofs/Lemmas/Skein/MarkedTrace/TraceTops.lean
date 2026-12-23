import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.ReducedTheorem
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.SignedTrace
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.Trace

/-!
# The trace of a triangulation without ears has the tops of normal links

The map of links into the stated skein algebra, followed by the quantum trace, gives on the
classes of normal links the tops at the crossing numbers and at the signed exponents.

## Main results

* `Canon.IdealTriangulation.IsQuantumTrace.exists_hasTraceTops`
-/

noncomputable section

open Set
open scoped Manifold TensorProduct

namespace Canon

open Skein BasedQuantumTorus MulOpposite TriangleGluing

universe u

namespace IdealTriangulation.IsQuantumTrace

variable {S : MarkedSurface} {T : IdealTriangulation S} {K : Type u} [Field K] {ω : Kˣ}
  {g : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[K] (T.gluing.balancedAlgebra ω)ᵐᵒᵖ}
  (hhom : ∀ (P : MarkedSurface), P.IsIdealTriangle → ∀ (T' : IdealTriangulation P)
    (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[K]
      (T'.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ),
    (T'.HasCornerValues ω fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α))) →
    ∀ γ : StatedTangle P.punctured, ∃ c : K,
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ γ)) =
        c • monomial ω T'.gluing.skewAdjacency (signSum (T'.endEdge γ.toTangle) γ.state))
include hhom

/-- **The trace of a triangulation without ears has the tops of normal links.** -/
theorem exists_hasTraceTops (hg : T.IsQuantumTrace ω g) (hear : T.gluing.HasNoEar)
    {R : Type u} [CommRing R] {A : Rˣ} (φ : R →+* K)
    (hω : ω ^ (-2 : ℤ) = Units.map (φ : R →* K) A) :
    ∃ f : S.MarkedSkeinAlgebra R A →+* T.gluing.ChekhovFockAlgebra ω,
      S.HasTraceTops T A φ f := by
  obtain ⟨f, hf, hfmk⟩ := MarkedSurface.exists_toChekhovFock T φ hω g
  have hzero : ∀ α h, StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α =
      (0 : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹) →
      f (MarkedSurface.MarkedSkeinAlgebra.mk R A α h) = 0 := fun α h e => by
    rw [hfmk, e, map_zero, unop_zero, ZeroMemClass.coe_zero]
  refine ⟨f, ⟨hf, hzero,
    fun α h c _ hc => (exponents_of_normal hhom hg hear h.1 hc (hfmk α h)).1,
    fun α h c _ hc hch => (exponents_of_normal hhom hg hear h.1 hc (hfmk α h)).2.1 hch,
    fun α h c _ hc => ?_,
    fun α h c H _ hc hH => (exponents_of_normal hhom hg hear h.1 hc (hfmk α h)).2.2 H hH⟩⟩
  obtain ⟨⟨z, hz⟩, hle⟩ := hg.repr_edgeSum_of_plus hhom h.1 hc
  rw [← hfmk α h] at hz hle
  refine ⟨⟨A ^ (-z), ?_⟩, hle⟩
  have key : (ω ^ z) ^ 2 = Units.map (φ : R →* K) (A ^ (-z)) := by
    rw [map_zpow, ← hω, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [hz]
  exact congrArg Units.val key

end IdealTriangulation.IsQuantumTrace

end Canon

end
