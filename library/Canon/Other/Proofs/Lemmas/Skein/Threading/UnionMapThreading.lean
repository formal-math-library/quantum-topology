import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Action

/-!
# A threaded skein beside a fixed link

A threaded skein carried by an embedding beside a link outside its range is the union threaded
with the given colours on the moved link and `X` on the fixed one.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N}
  {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ} {f : M → N}

omit [Nontrivial R] in
/-- Two links may be threaded side by side in either order. -/
theorem threadEach_union_comm (K L : FramedLink I M) (hd : Disjoint K.image L.image)
    (P : Fin K.numComponents → R[X]) (Q : Fin L.numComponents → R[X]) :
    threadEach o A (K.union L hd) (Fin.append P Q) =
      threadEach o A (L.union K hd.symm) (Fin.append Q P) := by
  refine (threadEach_of_band_eq (K := K.union L hd) (K' := L.union K hd.symm) finAddFlip
    (fun _ => false) (fun i t => ?_) _).symm.trans (congrArg (threadEach o A _) ?_)
  · show Fin.append L.band K.band (finAddFlip i) t = Fin.append K.band L.band i t
    induction i using Fin.addCases <;> simp [finAddFlip]
  · funext i
    show Fin.append _ _ (finAddFlip.symm i) = Fin.append _ _ i
    induction i using Fin.addCases <;> simp [finAddFlip]

/-- A threaded skein moved beside a fixed link is the threaded union. -/
theorem unionMap_threadEach (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving o o' f) (K : FramedLink J N) (hK : Disjoint K.image (range f))
    (L : FramedLink I M) (P : Fin L.numComponents → R[X]) :
    unionMap R A hf hinj ho K hK (threadEach o A L P) =
      threadEach o' A ((L.map hf hinj ho.injective_mfderiv).union K
        (L.disjoint_image_map hf hinj ho.injective_mfderiv hK)) (Fin.append P fun _ => X) := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  obtain ⟨W, hWo, hLW, hWc⟩ := exists_isOpen_superset_and_isCompact_closure L.isCompact_image
  let U : TopologicalSpace.Opens M := ⟨W, hWo⟩
  let V : TopologicalSpace.Opens N :=
    ⟨(f '' closure W)ᶜ, (hWc.image hf.continuous).isClosed.isOpen_compl⟩
  obtain ⟨L', rfl⟩ := FramedLink.exists_map_eq (f := (Subtype.val : U → M)) contMDiff_subtype_val
    Subtype.val_injective (ManifoldOrientation.bijective_differential_val U) L
    (hLW.trans_eq Subtype.range_coe.symm)
  obtain ⟨K', rfl⟩ := FramedLink.exists_map_eq (f := (Subtype.val : V → N)) contMDiff_subtype_val
    Subtype.val_injective (ManifoldOrientation.bijective_differential_val V) K
    (subset_compl_iff_disjoint_right.2 (hK.mono_right (image_subset_range _ _)) |>.trans_eq
      Subtype.range_coe.symm)
  have hUo := o.isOrientationPreserving_restrict U
  have hVo := o'.isOrientationPreserving_restrict V
  have hg : ContMDiff I J ∞ (f ∘ (Subtype.val : U → M)) := hf.comp contMDiff_subtype_val
  have hgi : Injective (f ∘ (Subtype.val : U → M)) := hinj.comp Subtype.val_injective
  have hgo : IsOrientationPreserving (o.restrict U) o' (f ∘ Subtype.val) :=
    ho.comp hUo (hf.mdifferentiable (by simp))
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
  have hgV : Disjoint (range (f ∘ (Subtype.val : U → M))) (range (Subtype.val : V → N)) := by
    rw [Subtype.range_coe]
    exact disjoint_compl_right.mono_left
      (range_subset_iff.2 fun x => mem_image_of_mem f (subset_closure x.2))
  have hunion : unionMap R A hf hinj ho _ hK
      (map R A contMDiff_subtype_val Subtype.val_injective hUo
        (threadEach (o.restrict U) A L' P)) =
      union₂ R A hg hgi hgo contMDiff_subtype_val Subtype.val_injective hVo hgV
        (threadEach (o.restrict U) A L' P) (mk _ R A K') := by
    refine LinearMap.congr_fun (f := (unionMap R A hf hinj ho _ hK).comp
      (map R A contMDiff_subtype_val Subtype.val_injective hUo))
      (g := (union₂ R A hg hgi hgo contMDiff_subtype_val Subtype.val_injective hVo hgV).flip
        (mk _ R A K')) (hom_ext fun Z => ?_) _
    rw [LinearMap.comp_apply, map_mk, unionMap_mk, LinearMap.flip_apply, union₂_mk]
    exact congrArg _ (FramedLink.union_congr Z.map_map rfl _ _)
  rw [threadEach_map L' P contMDiff_subtype_val Subtype.val_injective hUo, hunion,
    ← threadEach_X K', ← threadEach_union_map L' K' P (fun _ => X) hg hgi hgo
      contMDiff_subtype_val Subtype.val_injective hVo hgV
      (L'.disjoint_image_map hg hgi hgo.injective_mfderiv (hgV.symm.mono_left
        (by rw [FramedLink.image_map]; exact image_subset_range _ _)))]
  refine threadEach_of_band_eq (R := R) (o := o') (A := A) (K := ((L'.map contMDiff_subtype_val
    Subtype.val_injective hUo.injective_mfderiv).map hf hinj ho.injective_mfderiv).union
    (K'.map contMDiff_subtype_val Subtype.val_injective hVo.injective_mfderiv)
    (FramedLink.disjoint_image_map _ hf hinj ho.injective_mfderiv hK))
    (K' := (L'.map hg hgi hgo.injective_mfderiv).union
    (K'.map contMDiff_subtype_val Subtype.val_injective hVo.injective_mfderiv) _) (Equiv.refl _)
    (fun _ => false) (fun c t => ?_) _
  induction c using Fin.addCases with
  | left c =>
    simp only [FramedLink.union, FramedLink.map, Bool.false_eq_true, if_false]
    erw [Equiv.refl_apply, Fin.append_left, Fin.append_left]
    exact tangentMap_comp_at _ (hf.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  | right c =>
    simp only [FramedLink.union, FramedLink.map, Bool.false_eq_true, if_false]
    erw [Equiv.refl_apply, Fin.append_right, Fin.append_right]

end Canon.SkeinModule

end
