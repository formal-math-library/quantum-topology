import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.Position
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.SlabFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing links along a plane

A compactly supported family of diffeomorphisms of the plane, carried to the surface by an
interior smooth plane, for example a band along an edge, moves a link with embedded projection
without changing its class, up to a power of `-A³`, and leaves its projection as it was near the
points outside the support.

## Main results

* `Canon.IdealTriangulation.exists_pushed_plane`
* `Canon.IdealTriangulation.SideBand.exists_pushed`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open Skein

variable {S : MarkedSurface}

/-- A curve in the punctured surface with non-zero velocity is immersed in the surface. -/
lemma curveVelocity_val_ne_zero {γ : ℝ → S.punctured} {t : ℝ}
    (hd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) γ t) (h : curveVelocity (𝓡∂ 2) γ t ≠ 0) :
    curveVelocity (𝓡∂ 2) (fun u => (γ u : S.carrier)) t ≠ 0 := fun h0 => h <| by
  refine (ManifoldOrientation.isOrientationPreserving_restrict S.orientation S.punctured
    ).injective_mfderiv (γ t) ?_
  refine Eq.trans ?_ (map_zero _).symm
  rw [← h0]
  show _ = mfderiv 𝓘(ℝ) (𝓡∂ 2) (Subtype.val ∘ γ) t (1 : ℝ)
  rw [mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) hd]
  rfl

/-- A compactly supported family of diffeomorphisms of the plane carried to the surface by an
interior smooth plane moves a link with embedded projection to one with the same class up to a
power of `-A³`, whose projection is the image of the old one. -/
theorem exists_pushed_plane
    {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval)}
    (hL : HasEmbeddedProjection L) {b : ℝ × ℝ → S.punctured}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ b) (hbe : IsOpenEmbedding b)
    (hbb : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b z))
    (hbi : ∀ z, (b z : S.carrier) ∈ S.interior) {g : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => g q.1 q.2) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hgC : ∀ s q, q ∉ C → g s q = q) (hg0 : ∀ q, g 0 q = q) (hinj : ∀ s, Injective (g s))
    (himm : ∀ s q, Injective (fderiv ℝ (g s) q)) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ (L' : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval))
      (e : Fin L'.numComponents ≃ Fin L.numComponents),
      IsFramingMultiple (thickeningOrientation S.puncturedOrientation) R A
        (SkeinAlgebra.mk S.puncturedOrientation R A L)
        (SkeinAlgebra.mk S.puncturedOrientation R A L') ∧
      HasEmbeddedProjection L' ∧
      ∀ i u, surfaceCurve L' i u = extendById (fun z => (b z : S.carrier)) (g 1)
        (surfaceCurve L (e i) u) := by
  set b' : ℝ × ℝ → S.carrier := fun z => (b z : S.carrier)
  have hbe' : Injective b' := Subtype.val_injective.comp hbe.injective
  set G : Fin L.numComponents → ℝ × ℝ → S.punctured := fun i q =>
    extendById b (g q.1) (L.curve i q.2).1
  have hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (G i) := fun i =>
    (contMDiff_extendById hb hbe hbb hg hC hgC).comp
      ((contDiff_fst.contMDiff).prodMk
        ((contMDiff_fst.comp (FramedLink.contMDiff_curve L i)).comp contDiff_snd.contMDiff))
  have hval : ∀ s x, ((extendById b (g s) x : S.punctured) : S.carrier) =
      extendById b' (g s) x := by
    intro s x
    by_cases hx : x ∈ range b
    · obtain ⟨z, rfl⟩ := hx
      rw [extendById_apply hbe.injective, show ((b z : S.punctured) : S.carrier) = b' z
        from rfl, extendById_apply hbe']
    · have hx' : (x : S.carrier) ∉ range b' := fun ⟨z, hz⟩ => hx ⟨z, Subtype.ext hz⟩
      rw [extendById, extendById, extend_apply' _ _ _ hx, extend_apply' _ _ _ hx']
      rfl
  have hG0 : ∀ i t, G i (0, t) = (L.curve i t).1 := fun i t => by
    show extendById b (g 0) _ = _
    rw [show g 0 = id from funext hg0]
    by_cases hx : (L.curve i t).1 ∈ range b
    · obtain ⟨z, hz⟩ := hx
      rw [← hz, extendById_apply hbe.injective]
      rfl
    · exact extend_apply' _ _ _ hx
  have hper : ∀ i s, Periodic (fun t => G i (s, t)) 1 := fun i s t => by
    show extendById b (g s) _ = extendById b (g s) _
    rw [FramedLink.periodic_curve L i t]
  have hd : ∀ i s t, MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun u => G i (s, u)) t := fun i s t =>
    (((hG i).comp (contDiff_prodMk_right s).contMDiff) t).mdifferentiableAt (by simp)
  have hvel : ∀ i s t, curveVelocity (𝓡∂ 2) (fun u => G i (s, u)) t ≠ 0 := fun i s t h0 => by
    refine curveVelocity_fst_ne_zero (hL.immersed i t) ?_
    refine injective_mfderiv_extendById hb hbe hbb hg hC hgC himm s (L.curve i t).1 ?_
    refine Eq.trans ?_ (map_zero _).symm
    rw [← h0]
    have hd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun u => (L.curve i u).1) t :=
      ((contMDiff_fst.comp (FramedLink.contMDiff_curve L i)) t).mdifferentiableAt (by simp)
    show _ = mfderiv 𝓘(ℝ) (𝓡∂ 2) (extendById b (g s) ∘ fun u => (L.curve i u).1) t (1 : ℝ)
    rw [mfderiv_comp t ?_ hd]
    · rfl
    · exact ((contMDiff_extendById hb hbe hbb hg hC hgC).comp
        (contMDiff_const.prodMk contMDiff_id) _).mdifferentiableAt (by simp)
  have hGinj : ∀ s i j t u, G i (s, t) = G j (s, u) → i = j ∧ ∃ k : ℤ, u = t + k :=
    fun s i j t u he => hL.embedded i j t u
      (congrArg Subtype.val (injective_extendById hbe hgC hinj s he))
  set h : Fin L.numComponents → ℝ → ℝ := fun i t => ((L.curve i t).2 : ℝ)
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨L', e, he⟩ := exists_framedLink_curve (I := (𝓡∂ 2).prod 𝓘(ℝ))
    (M := S.punctured × openUnitInterval) (by rw [finrank_prod, hE, finrank_self])
    (c := fun i t => (G i (1, t), (L.curve i t).2))
    (fun i => ((hG i).comp (contDiff_prodMk_right 1).contMDiff).prodMk
      (contMDiff_snd.comp (FramedLink.contMDiff_curve L i)))
    (fun i t => Prod.ext (hper i 1 t)
      (congrArg Prod.snd (FramedLink.periodic_curve L i t) :))
    (fun i t => curveVelocity_ne_zero_of_fst
      ((((hG i).comp (contDiff_prodMk_right 1).contMDiff).prodMk
        (contMDiff_snd.comp (FramedLink.contMDiff_curve L i))) t |>.mdifferentiableAt (by simp))
      (hvel i 1 t))
    fun i j t u hc => hGinj 1 i j t u (congrArg Prod.fst hc)
  refine ⟨L', e, mk_isFramingMultiple_of_slabFamily (h := h) hE (Equiv.refl _) e hG hper
    (fun i => contDiff_height L i)
    (fun i t => congrArg (fun x => ((x : S.punctured × openUnitInterval).2 : ℝ))
      (FramedLink.periodic_curve L i t))
    (fun i t => (L.curve i t).2.2) (fun i t => (hG0 i t).symm) (fun i t => hvel i 0 t)
    (hGinj 0) (fun s _ i t => .inl (hvel i s t)) (fun s _ i j t u he' _ => hGinj s i j t u he')
    (fun i t => by rw [he]; exact ⟨rfl, rfl⟩), ?_, fun i u => ?_⟩
  · refine ⟨fun i j t u hij => ?_, fun i t => ?_, fun i t => ?_⟩
    · have h1 : G (e i) (1, t) = G (e j) (1, u) := Subtype.ext (by
        simpa [surfaceCurve, he] using hij)
      obtain ⟨h2, hk⟩ := hGinj 1 _ _ t u h1
      exact ⟨e.injective h2, hk⟩
    · rw [show surfaceCurve L' i = fun u => ((G (e i) (1, u) : S.punctured) : S.carrier) from
        funext fun u => by simp [surfaceCurve, he]]
      exact curveVelocity_val_ne_zero (hd (e i) 1 t) (hvel (e i) 1 t)
    · have h1 : surfaceCurve L' i t = extendById b' (g 1) (surfaceCurve L (e i) t) := by
        simp only [surfaceCurve, he, G, hval]
      rw [h1]
      by_cases hx : surfaceCurve L (e i) t ∈ range b'
      · obtain ⟨z, hz⟩ := hx
        rw [← hz, extendById_apply hbe']
        exact hbi _
      · rw [extendById, extend_apply' _ _ _ hx]
        exact hL.mem_interior (e i) t
  · simp only [surfaceCurve, he, G, hval]

variable {T : IdealTriangulation S} {p : Fin T.numFaces × Fin 3} (B : T.SideBand p)

/-- A compactly supported family of diffeomorphisms of the plane carried to the surface by a
band moves a link with embedded projection to one with the same class up to a power of `-A³`,
whose projection is the image of the old one. -/
theorem SideBand.exists_pushed
    {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval)}
    (hL : HasEmbeddedProjection L) {g : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => g q.1 q.2) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hgC : ∀ s q, q ∉ C → g s q = q) (hg0 : ∀ q, g 0 q = q) (hinj : ∀ s, Injective (g s))
    (himm : ∀ s q, Injective (fderiv ℝ (g s) q)) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ (L' : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval))
      (e : Fin L'.numComponents ≃ Fin L.numComponents),
      IsFramingMultiple (thickeningOrientation S.puncturedOrientation) R A
        (SkeinAlgebra.mk S.puncturedOrientation R A L)
        (SkeinAlgebra.mk S.puncturedOrientation R A L') ∧
      HasEmbeddedProjection L' ∧
      ∀ i u, surfaceCurve L' i u = extendById B.toFun (g 1) (surfaceCurve L (e i) u) :=
  exists_pushed_plane hL B.contMDiff_toPunctured B.isOpenEmbedding_toPunctured
    B.bijective_mfderiv_toPunctured B.mem_interior hg hC hgC hg0 hinj himm R A

end Canon.IdealTriangulation

end
