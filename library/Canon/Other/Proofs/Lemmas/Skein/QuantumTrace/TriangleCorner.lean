import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FacePiece
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.GluingPi
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceCorrespondence
import Canon.Other.Proofs.Lemmas.Skein.Stated.SkeinMap
import Canon.Other.Proofs.Skein.QuantumTrace.StatedTrace

/-!
# The trace of an ideal triangle on corner arcs

A cutting of an ideal triangle into ideal triangles is one piece mapped diffeomorphically, so the
values of a trace of the triangle are those of the trace of this piece; in particular it has the
corner values.

## Main results

* `Canon.SurfaceGluing.exists_diffeomorph_of_isIdealTriangle`: the one piece.
* `Canon.IdealTriangulation.IsQuantumTrace.hasCornerValues`: the corner values.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon

open Skein BasedQuantumTorus MulOpposite

variable {S : MarkedSurface} {T : IdealTriangulation S} {G : SurfaceGluing S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- A cutting of an ideal triangle into ideal triangles has one piece, which the projection maps
diffeomorphically, its sides in the cyclic order of those of the triangle. -/
theorem SurfaceGluing.exists_diffeomorph_of_isIdealTriangle (hS : S.IsIdealTriangle)
    (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π) :
    ∃ k₀, (∀ k, k = k₀) ∧
      (∃ d : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) (G.piece k₀).punctured S.punctured (⊤ : ℕ∞),
        ⇑d = G.proj k₀) ∧
      ∀ f : Fin T.numFaces, ∃ g, IsRotation (π k₀ ∘ (Tp k₀).gluing.side g) (T.gluing.side f) := by
  obtain ⟨φ, hφ⟩ := hG.exists_face_equiv
  have hT := (hS.numFaces_eq_one_and_side_injective T).1
  set f₀ : Fin T.numFaces := ⟨0, by omega⟩
  have huniq : ∀ f, f = f₀ := fun f => Fin.ext (by omega)
  set k₀ := (φ.symm f₀).1
  have hk : ∀ k, k = k₀ := fun k => by
    have h1 := ((htri k).numFaces_eq_one_and_side_injective (Tp k)).1
    have : (⟨k, ⟨0, by omega⟩⟩ : Σ j, Fin (Tp j).numFaces) = φ.symm f₀ :=
      φ.injective (by rw [φ.apply_symm_apply]; exact huniq _)
    exact congrArg Sigma.fst this
  have hc0 : ∀ c : Fin G.numCuts, False := fun c => by
    obtain ⟨i, hi⟩ := hG.2.2 c
    obtain ⟨x, hx⟩ := (G.cutArc c).inner_nonempty
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (G.cutArc_isInterior c hx)
      (hS.edge_isBoundary T i (hi ▸ hx))
  have hinj : Function.Injective fun z : (Σ k, (G.piece k).punctured) => G.proj z.1 z.2 :=
    fun a b e => G.injective_off_cut a b e fun c => (hc0 c).elim
  have hbij : Function.Bijective (G.proj k₀) := by
    refine ⟨fun a b e => eq_of_heq (Sigma.mk.inj_iff.1
      (hinj (a₁ := ⟨k₀, a⟩) (a₂ := ⟨k₀, b⟩) e)).2, fun y => ?_⟩
    obtain ⟨⟨k, z⟩, e⟩ := G.isQuotientMap.surjective y
    obtain rfl := hk k
    exact ⟨z, e⟩
  let φ₀ : (G.piece k₀).punctured ≃ₜ S.punctured :=
    (Equiv.ofBijective (G.proj k₀) hbij).toHomeomorphOfContinuousOpen
      (G.proj_contMDiff k₀).continuous fun U hU => by
        refine G.isQuotientMap.isOpen_preimage.1 (isOpen_sigma_iff.2 fun k => ?_)
        obtain rfl := hk k
        exact (preimage_image_eq U hbij.injective).symm ▸ hU
  refine ⟨k₀, hk,
    ⟨{ toEquiv := φ₀.toEquiv
       contMDiff_toFun := G.proj_contMDiff k₀
       contMDiff_invFun := contMDiff_symm_of_bijective_mfderiv φ₀ (G.proj_contMDiff k₀)
         fun x => (G.proj_orientation k₀ x).bijective }, rfl⟩, fun f => ?_⟩
  obtain rfl := huniq f
  refine ⟨(φ.symm f₀).2, ?_⟩
  have h := (hφ _ (φ.symm f₀).2).2
  rwa [show (⟨(φ.symm f₀).1, (φ.symm f₀).2⟩ : Σ j, Fin (Tp j).numFaces) = φ.symm f₀ from rfl,
    φ.apply_symm_apply] at h

namespace IdealTriangulation

variable {R : Type*} [CommRing R] {ω : Rˣ}

/-- A trace of an ideal triangle has the corner values. -/
theorem IsQuantumTrace.hasCornerValues (hS : S.IsIdealTriangle)
    {f : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[R] (T.gluing.balancedAlgebra ω)ᵐᵒᵖ}
    (hf : T.IsQuantumTrace ω f) :
    T.HasCornerValues ω fun α =>
      (unop (f (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α)) :
        T.gluing.balancedAlgebra ω) := by
  classical
  obtain ⟨G, Tp, π, g, htri, hG, hval, hsum⟩ := hf
  obtain ⟨k₀, hk, ⟨d, hd⟩, hrot⟩ := G.exists_diffeomorph_of_isIdealTriangle hS htri hG
  intro α p q hα hpq t n hp hq
  obtain ⟨t', r, hr⟩ := hrot t
  let β : ∀ k, Tangle (G.piece k).punctured := fun k => (hk k).symm ▸ Tangle.map α.toTangle d.symm
  have hframe : ∀ z, G.framedProj k₀ z = framedMap d z := fun z => by
    rw [SurfaceGluing.framedProj, show G.thickProj k₀ = thickMap d from
      funext fun w => Prod.ext (congrFun hd w.1).symm rfl]
    rfl
  have hleft : ∀ z, framedMap d (framedMap d.symm z) = z := fun z => by
    refine (congrFun (tangentMap_comp (g := thickMap d)
      ((contMDiff_thickMap d).mdifferentiable (by simp))
      ((contMDiff_thickMap d.symm).mdifferentiable (by simp))) z).symm.trans ?_
    rw [show thickMap d ∘ thickMap d.symm = id from
      funext fun w => Prod.ext (d.apply_symm_apply w.1) rfl, tangentMap_id]
    rfl
  have hright : ∀ z, framedMap d.symm (framedMap d z) = z := fun z => by
    refine (congrFun (tangentMap_comp (f := thickMap d)
      ((contMDiff_thickMap d.symm).mdifferentiable (by simp))
      ((contMDiff_thickMap d).mdifferentiable (by simp))) z).symm.trans ?_
    rw [show thickMap d.symm ∘ thickMap d = id from
      funext fun w => Prod.ext (d.symm_apply_apply w.1) rfl, tangentMap_id]
    rfl
  have hβ : G.IsPreimage α.toTangle β := fun k => by
    obtain rfl := hk k
    show (α.map d.symm).support = _
    rw [StatedTangle.support_map]
    ext z
    rw [mem_preimage, hframe]
    refine ⟨?_, fun hz => ⟨_, hz, hright z⟩⟩
    rintro ⟨y, hy, rfl⟩
    rwa [hleft]
  have hend : ∀ x : α.End, G.thickProj k₀ ((β k₀).endPoint x).proj = (α.endPoint x).proj :=
    fun x => Prod.ext ((congrFun hd _).symm.trans (d.apply_symm_apply _)) rfl
  let s₀ : ∀ k, (β k).End → ℤˣ := fun k => by obtain rfl := hk k; exact α.state
  have hs : G.compatibleStates α β = {s₀} := by
    refine Finset.ext fun s => ?_
    simp only [SurfaceGluing.compatibleStates, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨fun hs => funext fun k => funext fun x => ?_, ?_⟩
    · obtain rfl := hk k
      exact hs.2 k x x (hend x)
    · rintro rfl
      refine ⟨fun k x k' x' e => ?_, fun k x y e => ?_⟩
      · obtain rfl := hk k
        obtain rfl := hk k'
        exact congrArg α.state (α.endPoint_injective ((hend x).symm.trans (e.trans (hend x'))))
      · obtain rfl := hk k
        exact congrArg α.state (α.endPoint_injective ((hend x).symm.trans e))
  have hsum' := hsum α β hβ
  rw [hs, Finset.sum_singleton] at hsum'
  refine injective_gluingMapPi (u := ω) (u' := ω) (L' := fun k => (Tp k).gluing.skewAdjacency)
    (fun i => hG.2.1 i) (hsum'.trans ?_)
  -- the sides of the piece over the sides of the triangle
  have hsurj : Function.Surjective (π k₀) := fun i => by
    obtain ⟨k, e, he⟩ := hG.2.1 i
    obtain rfl := hk k
    exact ⟨e, he⟩
  have hedge : ∀ {x : α.End} {m : Fin 3}, T.EndOnEdge α.toTangle x (T.gluing.side t m) →
      (Tp k₀).EndOnEdge (β k₀) x ((Tp k₀).gluing.side t' (m - r)) := fun {x m} hx => by
    have he : π k₀ ((Tp k₀).gluing.side t' (m - r)) = T.gluing.side t m := by
      simpa using hr (m - r)
    obtain ⟨z, hz, hzy⟩ := (hG.1 k₀ _).symm.subset (he.symm ▸ hx :
      ((α.endPoint x).proj.1 : S.carrier) ∈ (T.edge (π k₀ _)).inner)
    have : z = ((β k₀).endPoint x).proj.1 := d.injective
      ((congrFun hd z).trans ((Subtype.ext hzy).trans (d.apply_symm_apply _).symm))
    show (((β k₀).endPoint x).proj.1 : (G.piece k₀).carrier) ∈ _
    rw [← this]
    exact hz
  have harc : (β k₀).IsVerticalArc := by
    obtain ⟨h1, h2, h3⟩ := hα
    refine ⟨h1, h2, fun i => ⟨fun a ha b hb e => (h3 i).1 ha hb
      (d.symm.injective e), fun a ha => ?_⟩⟩
    obtain ⟨c, hc, hv⟩ := (h3 i).2 a ha
    refine ⟨c, hc, ?_⟩
    show (framedMap d.symm (α.arc i a)).vector = (0, c)
    rw [vector_framedMap, hv]
    exact Prod.ext (map_zero _) rfl
  have hv := hval k₀ ⟨β k₀, s₀ k₀⟩ p q harc hpq t' (n - r)
    (by rw [show n - r + 1 = n + 1 - r by abel]; exact hedge hp) (hedge hq)
  by_cases h0 : α.state p = -1 ∧ α.state q = 1
  · rw [if_pos h0, map_zero, (PiTensorProduct.tprod R).map_coord_zero k₀
      (hv.trans (if_pos h0))]
  rw [if_neg h0, gluingMapPi_monomial]
  refine congrArg (PiTensorProduct.tprod R) (funext fun k => ?_)
  obtain rfl := hk k
  refine (hv.trans (if_neg h0)).trans (congrArg (monomial ω _) (funext fun e => ?_))
  have hinj : Function.Injective (π k) := by
    have hc : ∀ (U : MarkedSurface) (hU : U.IsIdealTriangle) (V : IdealTriangulation U),
        V.numEdges = 3 := fun U hU V => by
      obtain ⟨hF, hi⟩ := hU.numFaces_eq_one_and_side_injective V
      have hsurj : Function.Surjective (V.side ⟨0, by omega⟩) := fun i => by
        obtain ⟨⟨g, m⟩, hm⟩ := V.exists_side_eq i
        exact ⟨m, by rw [show (⟨0, by omega⟩ : Fin V.numFaces) = g from Fin.ext (by omega)]
                     exact hm⟩
      simpa using (Fintype.card_of_bijective ⟨hi _, hsurj⟩).symm
    exact (Fintype.bijective_iff_surjective_and_card (π k)).2
      ⟨hsurj, by simp [hc _ (htri k) (Tp k), hc _ hS T]⟩ |>.injective
  have he : ∀ m, π k ((Tp k).gluing.side t' (m - r)) = T.gluing.side t m := fun m => by
    simpa using hr (m - r)
  simp only [Pi.add_apply, Function.comp_apply, ← he, Pi.single_apply, hinj.eq_iff]
  rw [show n + 1 - r = n - r + 1 by abel]

end IdealTriangulation

end Canon

end
