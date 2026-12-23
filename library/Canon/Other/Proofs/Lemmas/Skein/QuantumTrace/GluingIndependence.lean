import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.PieceMatch
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Assembly
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.Transport

/-!
# The quantum trace does not depend on the cutting into triangles

Two cuttings of a surface into the triangles of one triangulation have diffeomorphic pieces, so
inverse images, compatible states and state sums correspond. As soon as the algebra maps of an
ideal triangle with the corner values are unique, a quantum trace is the state sum for every such
cutting.

## Main results

* `Canon.SurfaceGluing.stateValue_reindex`: state sums through diffeomorphic pieces.
* `Canon.QuantumTrace.gluingMapPi_eq_traceSum_of_unique`: independence of the cutting.
-/

noncomputable section

open Set
open scoped Manifold TensorProduct

namespace Canon

open Skein

namespace BasedQuantumTorus

variable {R : Type*} [CommRing R] (u : Rˣ) {κ κ' : Type*} [Fintype κ] [Fintype κ']
  (L : Matrix κ κ ℤ) (L' : Matrix κ' κ' ℤ)

/-- A bijection of the indices that keeps the matrices gives an algebra map back, bijective, that
renames the exponents. -/
theorem exists_algHom_reindex (ε : κ ≃ κ') (h : ∀ i j, L' (ε i) (ε j) = L i j) :
    ∃ θ : BasedQuantumTorus u L' →ₐ[R] BasedQuantumTorus u L,
      (∀ a, θ (monomial u L' a) = monomial u L (a ∘ ε)) ∧ Function.Bijective θ := by
  have hdot : ∀ a b : κ' → ℤ, u ^ ((a ∘ ε) ⬝ᵥ L.mulVec (b ∘ ε)) = u ^ (a ⬝ᵥ L'.mulVec b) :=
    fun a b => by
      congr 1
      simp only [dotProduct, Matrix.mulVec, Function.comp_apply]
      refine Fintype.sum_equiv ε _ _ fun i => congrArg _ (Fintype.sum_equiv ε _ _ fun j => ?_)
      rw [h]
  let θ := map (u := u) (L := L') (v := u) (L' := L)
    (LinearMap.funLeft ℤ ℤ ε).toAddMonoidHom hdot
  have hθ : ∀ a, θ (monomial u L' a) = monomial u L (a ∘ ε) := fun a => map_monomial _ _ a
  refine ⟨θ, hθ, ?_⟩
  have e : θ.toLinearMap = ((basis u L').equiv (basis u L)
      (LinearEquiv.funCongrLeft ℤ ℤ ε).toEquiv).toLinearMap :=
    (basis u L').ext fun a => by
      simp only [basis_apply, AlgHom.toLinearMap_apply, hθ, LinearEquiv.coe_coe]
      rw [← basis_apply u L', Module.Basis.equiv_apply, basis_apply]
      rfl
  show Function.Bijective θ.toLinearMap
  rw [e]
  exact LinearEquiv.bijective _

end BasedQuantumTorus

/-- The image of a vertical arc under a diffeomorphism of surfaces is a vertical arc. -/
theorem Skein.Tangle.IsVerticalArc.map {S S' : MarkedSurface} {α : Tangle S.punctured}
    (h : α.IsVerticalArc) (ψ : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) S.punctured S'.punctured (⊤ : ℕ∞)) :
    (α.map ψ).IsVerticalArc := by
  refine ⟨h.1, h.2.1, fun i => ⟨fun s hs t ht e => (h.2.2 i).1 hs ht (ψ.injective e),
    fun t ht => ?_⟩⟩
  obtain ⟨c, hc, e⟩ := (h.2.2 i).2 t ht
  refine ⟨c, hc, ?_⟩
  show (framedMap ψ (α.arc i t)).vector = (0, c)
  rw [vector_framedMap, e]
  exact Prod.ext (map_zero _) rfl

namespace SurfaceGluing

variable {S : MarkedSurface} {G G' : SurfaceGluing S} (σ : Fin G.numPieces ≃ Fin G'.numPieces)
  (φ : ∀ k, Diffeomorph (𝓡∂ 2) (𝓡∂ 2) (G.piece k).punctured (G'.piece (σ k)).punctured (⊤ : ℕ∞))
  (hproj : ∀ k x, G'.proj (σ k) (φ k x) = G.proj k x)
include hproj

/-- Through diffeomorphic pieces an inverse image gives one. -/
theorem isPreimage_reindex {α : Tangle S.punctured} {β' : ∀ k, Tangle (G'.piece k).punctured}
    (h : G'.IsPreimage α β') :
    G.IsPreimage α fun k => (β' (σ k)).map (φ k).symm := fun k => by
  refine ((β' (σ k)).support_map' (φ k).symm).trans ?_
  rw [framedMap_symm_image, h (σ k), ← preimage_comp]
  refine congrArg (· ⁻¹' α.support) ?_
  rw [framedMap, framedProj, framedProj,
    ← tangentMap_comp (g := G'.thickProj (σ k)) (f := thickMap (φ k))
    ((((G'.proj_contMDiff (σ k)).comp contMDiff_fst).prodMk contMDiff_snd).mdifferentiable
      (by simp))
    ((contMDiff_thickMap (φ k)).mdifferentiable (by simp))]
  exact congrArg (tangentMap thickeningModel thickeningModel)
    (funext fun z => Prod.ext (hproj k z.1) rfl)

variable {R : Type*} [CommRing R] {B : Fin G.numPieces → Type*} {B' : Fin G'.numPieces → Type*}
  [∀ k, AddCommMonoid (B k)] [∀ k, Module R (B k)] [∀ k, AddCommMonoid (B' k)]
  [∀ k, Module R (B' k)] (v : ∀ k, StatedTangle (G.piece k).punctured → B k)
  (v' : ∀ k, StatedTangle (G'.piece k).punctured → B' k) (θ : ∀ k, B' (σ k) ≃ₗ[R] B k)

/-- Through diffeomorphic pieces compatible states and state sums correspond. -/
theorem stateValue_reindex {α : StatedTangle S.punctured}
    {β' : ∀ k, Tangle (G'.piece k).punctured}
    (hv : ∀ k s, v k ⟨(β' (σ k)).map (φ k).symm, s⟩ = θ k (v' (σ k) ⟨β' (σ k), s⟩)) :
    PiTensorProduct.congr θ (PiTensorProduct.reindex R B' σ.symm (G'.stateValue R v' α β')) =
      G.stateValue R v α fun k => (β' (σ k)).map (φ k).symm := by
  classical
  have hthick : ∀ k (p : (β' (σ k)).End),
      G.thickProj k (((β' (σ k)).map (φ k).symm).endPoint p).proj =
        G'.thickProj (σ k) ((β' (σ k)).endPoint p).proj := fun k p => by
    refine Prod.ext ?_ rfl
    show G.proj k ((φ k).symm ((β' (σ k)).endPoint p).proj.1) = _
    rw [← hproj, (φ k).apply_symm_apply]
    rfl
  simp only [stateValue, map_sum]
  let E := (Equiv.piCongrLeft (fun k' => (β' k').End → ℤˣ) σ).symm
  refine Finset.sum_equiv E (fun s => ?_) fun s _ => ?_
  · simp only [compatibleStates, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun hs => ⟨fun k p l q e => hs.1 (σ k) p (σ l) q
          ((hthick k p).symm.trans (e.trans (hthick l q))),
        fun k p q e => hs.2 (σ k) p q ((hthick k p).symm.trans e)⟩
    · refine fun hs => ⟨fun k' p l' q e => ?_, fun k' p q e => ?_⟩
      · obtain ⟨k, rfl⟩ := σ.surjective k'
        obtain ⟨l, rfl⟩ := σ.surjective l'
        exact hs.1 k p l q (by rw [hthick, hthick]; exact e)
      · obtain ⟨k, rfl⟩ := σ.surjective k'
        exact hs.2 k p q (by rw [hthick]; exact e)
  · rw [PiTensorProduct.reindex_tprod, PiTensorProduct.congr_tprod]
    exact congrArg _ (funext fun k => (hv k (s (σ k))).symm)

end SurfaceGluing

namespace QuantumTrace

open BasedQuantumTorus SurfaceGluing MulOpposite

variable {S : MarkedSurface} {R : Type*} [CommRing R] {ω : Rˣ}

/-- Pulled back along a diffeomorphism that keeps edges and the cyclic order of sides, an algebra
map with the values on corners has them again. -/
theorem hasCornerValues_pullback {P P' : MarkedSurface} (U : IdealTriangulation P)
    (U' : IdealTriangulation P') (hP' : P'.IsIdealTriangle)
    (ψ : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) P.punctured P'.punctured (⊤ : ℕ∞))
    (hψ : IsOrientationPreserving P.puncturedOrientation P'.puncturedOrientation ψ)
    (ε : Fin U.numEdges ≃ Fin U'.numEdges)
    (hrot : ∀ f f', IsRotation (ε ∘ U.side f) (U'.side f'))
    (hedge : ∀ e (x : P.punctured),
      (ψ x : P'.carrier) ∈ (U'.edge (ε e)).inner ↔ (x : P.carrier) ∈ (U.edge e).inner)
    (θ : U'.gluing.ChekhovFockAlgebra ω →ₐ[R] U.gluing.ChekhovFockAlgebra ω)
    (hθ : ∀ a, θ (monomial ω U'.gluing.skewAdjacency a) =
      monomial ω U.gluing.skewAdjacency (a ∘ ε))
    (g' : StatedSkeinAlgebra P'.puncturedOrientation ω⁻¹ →ₐ[R]
      (U'.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (hg' : U'.HasCornerValues ω fun α =>
      unop (g' (StatedSkeinAlgebra.mk P'.puncturedOrientation ω⁻¹ α))) :
    U.HasCornerValues ω fun α => unop (((AlgHom.op θ).comp
      (g'.comp (StatedSkeinAlgebra.mapHom hψ ω⁻¹)))
        (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)) := by
  intro α p q hα hpq t n hp hq
  have ⟨hF, _⟩ := hP'.numFaces_eq_one_and_side_injective U'
  obtain ⟨d, hd⟩ := hrot t (⟨0, by omega⟩ : Fin U'.numFaces)
  have hv := hg' (α.map ψ) p q (hα.map ψ) hpq ⟨0, by omega⟩ (n + d)
    (by
      show _ ∈ (U'.edge (U'.side _ (n + d + 1))).inner
      rw [add_right_comm, ← hd]
      exact (hedge _ _).2 hp)
    (by
      show _ ∈ (U'.edge (U'.side _ (n + d))).inner
      rw [← hd]
      exact (hedge _ _).2 hq)
  show θ (unop (g' (StatedSkeinAlgebra.mapHom hψ ω⁻¹ (StatedSkeinAlgebra.mk _ _ α)))) = _
  rw [StatedSkeinAlgebra.mapHom_mk]
  refine (congrArg θ hv).trans ?_
  rw [apply_ite θ, map_zero, hθ]
  congr 2
  funext i
  simp only [Function.comp_apply, Pi.add_apply]
  rw [show U'.gluing.side ⟨0, by omega⟩ (n + d + 1) = ε (U.gluing.side t (n + 1)) from
      ((congrArg _ (add_right_comm n d 1)).trans (hd (n + 1)).symm),
    show U'.gluing.side ⟨0, by omega⟩ (n + d) = ε (U.gluing.side t n) from (hd n).symm]
  simp only [Pi.single_apply, ε.apply_eq_iff_eq]
  rfl

/-- **The quantum trace does not depend on the cutting.** If algebra maps of an ideal triangle
with the values on corners are unique, a quantum trace is the state sum of such maps for every
cutting into triangles compatible with the triangulation. -/
theorem gluingMapPi_eq_traceSum_of_unique {T : IdealTriangulation S}
    {f : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[R] (T.gluing.balancedAlgebra ω)ᵐᵒᵖ}
    (hf : T.IsQuantumTrace ω f)
    (huniq : ∀ (P : MarkedSurface) (U : IdealTriangulation P), P.IsIdealTriangle →
      ∀ g₁ g₂ : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[R]
        (U.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ,
      (U.HasCornerValues ω fun α => unop (g₁ (StatedSkeinAlgebra.mk _ _ α))) →
      (U.HasCornerValues ω fun α => unop (g₂ (StatedSkeinAlgebra.mk _ _ α))) → g₁ = g₂)
    (G' : SurfaceGluing S) (Tp' : ∀ k, IdealTriangulation (G'.piece k))
    (π' : ∀ k, Fin (Tp' k).numEdges → Fin T.numEdges)
    (g' : ∀ k, StatedSkeinAlgebra (G'.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
      ((Tp' k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (htri' : ∀ k, (G'.piece k).IsIdealTriangle) (hG' : G'.IsCompatible T Tp' π')
    (hcorner' : ∀ k, (Tp' k).HasCornerValues ω (pieceValue g' k))
    (α : StatedTangle S.punctured) (β' : ∀ k, Tangle (G'.piece k).punctured)
    (hβ' : G'.IsPreimage α.toTangle β') :
    gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp' k).gluing.skewAdjacency) π'
        (unop (f (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α)) :
          T.gluing.balancedAlgebra ω) =
      traceSum g' α β' := by
  obtain ⟨G, Tp, π, g, htri, hG, hcorner, hformula⟩ := hf
  obtain ⟨σ, φ, ε, hproj, ho, hπ, hrot, hskew, hedge⟩ := exists_pieceMatch htri hG htri' hG'
  choose θ hθ hθb using fun k => exists_algHom_reindex ω (Tp k).gluing.skewAdjacency
    (Tp' (σ k)).gluing.skewAdjacency (ε k) (hskew k)
  have hg : ∀ k, ((AlgHom.op (θ k)).comp
      ((g' (σ k)).comp (StatedSkeinAlgebra.mapHom (ho k) ω⁻¹))) = g k := fun k =>
    huniq _ (Tp k) (htri k) _ _ (hasCornerValues_pullback (Tp k) (Tp' (σ k)) (htri' _) (φ k)
      (ho k) (ε k) (hrot k) (hedge k) (θ k) (hθ k) (g' (σ k)) (hcorner' _)) (hcorner k)
  let Θ : ∀ k, (Tp' (σ k)).gluing.ChekhovFockAlgebra ω ≃ₗ[R] (Tp k).gluing.ChekhovFockAlgebra ω :=
    fun k => LinearEquiv.ofBijective (θ k).toLinearMap (hθb k)
  let Λ := (PiTensorProduct.reindex R (fun k => (Tp' k).gluing.ChekhovFockAlgebra ω) σ.symm).trans
    (PiTensorProduct.congr Θ)
  refine Λ.injective ?_
  have hmap : ∀ x, Λ (gluingMapPi ω T.gluing.skewAdjacency ω
      (fun k => (Tp' k).gluing.skewAdjacency) π' x) =
      gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x :=
    LinearMap.congr_fun (f := Λ.toLinearMap ∘ₗ _) ((basis ω T.gluing.skewAdjacency).ext fun a => by
      simp only [Λ, LinearMap.comp_apply, LinearEquiv.coe_coe, basis_apply, gluingMapPi_monomial,
        LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod, PiTensorProduct.congr_tprod]
      refine congrArg _ (funext fun k => (hθ k _).trans ?_)
      exact congrArg _ (funext fun e => congrArg a (hπ k e)))
  rw [hmap, hformula α _ (isPreimage_reindex σ φ hproj hβ')]
  refine (stateValue_reindex σ φ hproj (pieceValue g) (pieceValue g') Θ fun k s => ?_).symm
  have hiso : StatedTangle.IsIsotopic
      (StatedTangle.map (φ k) ⟨(β' (σ k)).map (φ k).symm, s⟩) ⟨β' (σ k), s⟩ := by
    refine StatedTangle.isIsotopic_of_support_eq ?_ fun p q hpq =>
      congrArg s ((β' (σ k)).endPoint_injective ?_)
    · show (((β' (σ k)).map (φ k).symm).map (φ k)).support = _
      rw [Tangle.support_map', Tangle.support_map', image_image]
      exact (image_congr fun q _ => framedMap_symm_apply (φ k) q).trans (image_id _)
    · rw [← hpq]
      exact congrArg Bundle.TotalSpace.proj (framedMap_symm_apply (φ k) _)
  show unop (g k _) = θ k (unop (g' (σ k) _))
  rw [← hg k]
  show θ k (unop (g' (σ k) (StatedSkeinAlgebra.mapHom (ho k) ω⁻¹ _))) = _
  rw [StatedSkeinAlgebra.mapHom_mk]
  exact congrArg (θ k) (pieceValue_eq_of_isIsotopic g' (σ k) _ _ hiso)

end QuantumTrace

end Canon

end
