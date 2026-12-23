import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DipoleExchange
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.PairRatio

/-!
# The functional of a manifold on a link beside dipoles of Kirby coloured circles

Surgery on dipoles in tubes gives the manifold back by a twist of the tubes. So beside the circles
of the dipoles, threaded with the Kirby colour, a threaded link has, relative to the circles
alone, the value of the twisted link relative to the empty one.

## Main results

* `Canon.ClosedOrientedManifold.apply_threadEach_dipole`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

open Skein (levelKirbyColour)

variable {M : ClosedOrientedManifold 3} {p : ℕ} {a : ℂˣ} {n : ℕ}
  {J : Fin n → ℝ × ℂ → M.carrier} {G : SpatialFramedLink}
  {τ : Fin G.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
  {σ : Fin G.numComponents → ℝ × ℂ → M.carrier}
  {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ}

/-- **The value beside dipoles**: the twisted link takes, relative to the empty link, the value of
the link beside the Kirby coloured circles relative to these alone. -/
theorem apply_threadEach_dipole (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hJ : IsTubeSystem J)
    (hpos : ∀ i q, PreservesOrientationAt SolidTorus.coverManifoldOrientation M.orientation (J i) q)
    (ht : G.toLink.HasTubeFramings τ G.framingNumber)
    (g : G.toLink.IsSurgeryGluing M.orientation τ ψ σ) (hΦ : G.IsPresentationFunctional ψ p Φ)
    (C : FramedLink (𝓡 3) M.carrier) (ec : Fin (n + n) ≃ Fin C.numComponents)
    (hC : ∀ j t, C.band (ec j) t =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (dipoleTubes J j) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (K : FramedLink (𝓡 3) M.carrier) (hd : Disjoint K.image C.image)
    (K' : FramedLink (𝓡 3) M.carrier) (ek : Fin K.numComponents ≃ Fin K'.numComponents)
    (hK' : ∀ i t, K'.band (ek i) t =
      tangentMap (𝓡 3) (𝓡 3) (tubeTwist J Dipole.turn) (K.band i t))
    (P : Fin K.numComponents → ℂ[X]) :
    Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink (𝓡 3) M.carrier)) *
        Φ (SkeinModule.threadEach M.orientation a (K.union C hd)
          (Fin.append P fun _ => levelKirbyColour a p)) =
      Φ (SkeinModule.threadEach M.orientation a K' (P ∘ ek.symm)) *
        Φ (SkeinModule.threadEach M.orientation a C fun _ => levelKirbyColour a p) := by
  have H := hJ.isSurgeryExchange_dipole hpos
  have hcore : ∀ i t, (K.band i t).proj ∉ tubeCores (dipoleTubes J) := fun i t hm => by
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
    exact hd.notMem_of_mem_left (K.proj_band_mem_image i t)
      (FramedLink.mem_image.2 ⟨ec j, u, by rw [hC]; exact hu⟩)
  obtain ⟨F, T, e, τF, τT, ψF, σF, σT, δ, δ₂, hδ, hδ₂, hτF, hF, gF, hτT, hT, -, gT, hinl, hinr,
      -, hoff, -, hK⟩ :=
    SpatialFramedLink.exists_surgeryPresentation H (hJ.preservesOrientationAt_dipoleTubes hpos)
      g K hcore
  obtain ⟨Φ₁, hΦ₁⟩ := gF.exists_presentationFunctional hp ha hτF
  obtain ⟨Φ₂, hΦ₂⟩ := gT.exists_presentationFunctional hp ha hτT
  obtain rfl := hΦ₁.eq hp ha hτF gF ht g hΦ
  obtain rfl := hΦ₂.eq hp ha hτT gT ht g hΦ
  have h₁ := hΦ₁.apply_surgery_threadEach hp ha H e hδ hδ₂ hτF hF gF hτT hT gT hinl hinr hoff hΦ₂
    K hK C ec hC hd K' ek hK' P
  have hd₀ : Disjoint (FramedLink.emptyLink (𝓡 3) M.carrier).image C.image :=
    disjoint_left.2 fun x hx => by
      obtain ⟨i, -⟩ := FramedLink.mem_image.1 hx
      exact i.elim0
  have h₀ := hΦ₁.apply_surgery hp ha H e hδ hδ₂ hτF hF gF hτT hT gT hinl hinr hoff hΦ₂
    (FramedLink.emptyLink (𝓡 3) M.carrier) (fun i => i.elim0) C ec hC hd₀
    (FramedLink.emptyLink (𝓡 3) M.carrier) (Equiv.refl _) fun i => i.elim0
  have hempty : SkeinModule.threadEach M.orientation a
      ((FramedLink.emptyLink (𝓡 3) M.carrier).union C hd₀)
        (Fin.append (fun _ => X) fun _ => levelKirbyColour a p) =
      SkeinModule.threadEach M.orientation a C fun _ => levelKirbyColour a p := by
    have hn : 0 + C.numComponents = C.numComponents := Nat.zero_add _
    refine ((SkeinModule.threadEach_of_band_eq (K' := C)
      (K := (FramedLink.emptyLink (𝓡 3) M.carrier).union C hd₀) (finCongr hn) (fun _ => false)
      (fun c t => ?_) (Fin.append (fun _ => X) fun _ => levelKirbyColour a p)).symm).trans ?_
    · refine Fin.addCases (fun i => i.elim0) (fun i => ?_) c
      show C.band (finCongr hn (Fin.natAdd 0 i)) t =
        Fin.append (FramedLink.emptyLink (𝓡 3) M.carrier).band C.band (Fin.natAdd 0 i) t
      exact (congrArg (C.band · t) (show finCongr hn (Fin.natAdd 0 i) = i from
        Fin.ext (Nat.zero_add _))).trans (congrFun (Fin.append_right (m := 0)
          (FramedLink.emptyLink (𝓡 3) M.carrier).band C.band i) t).symm
    · refine congrArg _ (funext fun c => ?_)
      show Fin.append (fun _ => X) (fun _ => levelKirbyColour a p) ((finCongr hn).symm c) = _
      rw [show (finCongr hn).symm c = Fin.natAdd 0 c from Fin.ext (Nat.zero_add _).symm]
      exact Fin.append_right (m := 0) (fun _ => X) (fun _ => levelKirbyColour a p) c
  rw [hempty] at h₀
  rw [h₀, h₁]
  ring

end Canon.ClosedOrientedManifold

end
