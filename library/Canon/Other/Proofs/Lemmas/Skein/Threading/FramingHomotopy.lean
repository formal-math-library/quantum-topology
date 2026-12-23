import Canon.Other.Proofs.Lemmas.Knot.FramedSphereLink
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured

/-!
# Threaded links in space see only the framing numbers

Framings of one link with the same framing numbers are homotopic, so beside any other link they
give the same threaded skeins, whatever the colours.

## Main results

* `Canon.SpatialFramedLink.threadEach_union_eq_of_framingNumber_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

variable {R : Type*} [CommRing R] {A : Rˣ} {K : Link}
  {v w : Fin K.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Beside any link, two framings with equal framing numbers thread alike. -/
theorem threadEach_union_eq_of_framingNumber_eq (hv : ∀ i, IsFraming (K.curve i) (v i))
    (hw : ∀ i, IsFraming (K.curve i) (w i))
    (h : ∀ i, (⟨K, v, hv⟩ : SpatialFramedLink).framingNumber i =
      (⟨K, w, hw⟩ : SpatialFramedLink).framingNumber i)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hdv : Disjoint L.image (⟨K, v, hv⟩ : SpatialFramedLink).toFramedLink.image)
    (hdw : Disjoint L.image (⟨K, w, hw⟩ : SpatialFramedLink).toFramedLink.image)
    (P : Fin L.numComponents → Polynomial R) (Q : Fin K.numComponents → Polynomial R) :
    SkeinModule.threadEach (standardOrientation 3) A
        (L.union (⟨K, v, hv⟩ : SpatialFramedLink).toFramedLink hdv) (Fin.append P Q) =
      SkeinModule.threadEach (standardOrientation 3) A
        (L.union (⟨K, w, hw⟩ : SpatialFramedLink).toFramedLink hdw) (Fin.append P Q) := by
  choose W hWs hWf hW0 hW1 using fun i => areFramingsHomotopic_of_framingNumber_eq hv hw i (h i)
  let Φ : Fin K.numComponents → ℝ × ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    fun i q => ⟨K.curve i q.2, W i q.1 q.2⟩
  have hΦ : FramedLink.IsSmoothFamily Φ := ⟨fun i =>
      contMDiff_point_vector ((K.smooth i).comp contDiff_snd) (hWs i),
    fun s => (⟨K, fun i => W i s, fun i => hWf i s⟩ :
        SpatialFramedLink).toFramedLink.isFramedLinkBand⟩
  have hd : ∀ s, Disjoint ((FramedLink.isSmoothFamily_const L).member s).image
      (hΦ.member s).image := fun s => by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hx'
    exact hdv.notMem_of_mem_right (FramedLink.mem_image.2 ⟨j, t, rfl⟩) hx
  let Ψ : Fin L.numComponents → ℝ × ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    fun i q => L.band i q.2
  let Bv : Fin K.numComponents → ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    fun i t => ⟨K.curve i t, v i t⟩
  let Bw : Fin K.numComponents → ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    fun i t => ⟨K.curve i t, w i t⟩
  refine SkeinModule.threadEach_eq_of_family
    (K := L.union (⟨K, v, hv⟩ : SpatialFramedLink).toFramedLink hdv)
    (K' := L.union (⟨K, w, hw⟩ : SpatialFramedLink).toFramedLink hdw) (Equiv.refl _)
    (fun _ => false) ((FramedLink.isSmoothFamily_const L).append hΦ hd).1
    ((FramedLink.isSmoothFamily_const L).append hΦ hd).2 (fun i t => ?_) (fun i t => ?_)
    (Fin.append P Q)
  · show Fin.append Ψ Φ i (0, t) = Fin.append L.band Bv i t
    induction i using Fin.addCases with
    | left i =>
      exact (congrFun (Fin.append_left Ψ Φ i) (0, t)).trans
        (congrFun (Fin.append_left L.band Bv i) t).symm
    | right i =>
      exact (congrFun (Fin.append_right Ψ Φ i) (0, t)).trans
        ((congrArg (fun u => (⟨K.curve i t, u t⟩ : TangentBundle (𝓡 3) _)) (hW0 i)).trans
          (congrFun (Fin.append_right L.band Bv i) t).symm)
  · show Fin.append Ψ Φ i (1, t) = Fin.append L.band Bw i t
    induction i using Fin.addCases with
    | left i =>
      exact (congrFun (Fin.append_left Ψ Φ i) (1, t)).trans
        (congrFun (Fin.append_left L.band Bw i) t).symm
    | right i =>
      exact (congrFun (Fin.append_right Ψ Φ i) (1, t)).trans
        ((congrArg (fun u => (⟨K.curve i t, u t⟩ : TangentBundle (𝓡 3) _)) (hW1 i)).trans
          (congrFun (Fin.append_right L.band Bw i) t).symm)

end Canon.SpatialFramedLink

end
