import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Skein.SkeinModule.Map
import Canon.Other.Proofs.Skein.Thickening

/-!
# Orientation reversing maps of skein modules

The reflection of the first coordinate of space fixes the crossing model and exchanges the two
smoothings. So an orientation reversing embedding carries the skein relations at a parameter `A`
to those at `A'`, along any change of coefficients which sends `A` to `A'⁻¹`.
-/

noncomputable section

open scoped Manifold ContDiff
open Module Set

namespace Canon

namespace Skein

/-- The reflection of space in the first coordinate. -/
def firstFlip : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 ![-p 0, p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      invFun := fun p => WithLp.toLp 2 ![-p 0, p 1, p 2]
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> simp }

lemma firstFlip_apply (p : EuclideanSpace ℝ (Fin 3)) :
    firstFlip p = WithLp.toLp 2 ![-p 0, p 1, p 2] := rfl

lemma firstFlip_involutive : Function.Involutive firstFlip := fun p => by
  ext i; fin_cases i <;> simp [firstFlip_apply]

lemma mem_modelBox_firstFlip {p : EuclideanSpace ℝ (Fin 3)} :
    firstFlip p ∈ modelBox ↔ p ∈ modelBox := by
  simp [modelBox, Fin.forall_fin_succ, firstFlip_apply]

lemma firstFlip_vertical : firstFlip vertical = vertical := by
  ext i; fin_cases i <;> simp [firstFlip_apply, vertical]

lemma preimage_firstFlip_crossingModel : firstFlip ⁻¹' crossingModel = crossingModel := by
  ext p; simp [crossingModel, firstFlip_apply]

lemma preimage_firstFlip_smoothingModelA : firstFlip ⁻¹' smoothingModelA = smoothingModelB := by
  ext p
  simp only [smoothingModelA, smoothingModelB, mem_preimage, mem_ofPred_eq]
  simp [firstFlip_apply, show (-p 0 + p 1) ^ 2 = (p 0 - p 1) ^ 2 by ring]

lemma preimage_firstFlip_smoothingModelB : firstFlip ⁻¹' smoothingModelB = smoothingModelA := by
  ext p
  simp only [smoothingModelA, smoothingModelB, mem_preimage, mem_ofPred_eq]
  simp [firstFlip_apply, show (-p 0 - p 1) ^ 2 = (p 0 + p 1) ^ 2 by ring, neg_eq_iff_eq_neg]

lemma preimage_firstFlip_unknotModel : firstFlip ⁻¹' unknotModel = unknotModel := by
  ext p; simp [unknotModel, firstFlip_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : ManifoldOrientation I M}

/-- A positive embedding for the opposite orientation is made positive by the reflection. -/
lemma IsPositiveEmbedding.comp_firstFlip {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding (-o) φ) : IsPositiveEmbedding o (φ ∘ firstFlip) := by
  obtain ⟨hemb, hsmooth, h, hpos⟩ := hφ
  refine ⟨hemb.comp firstFlip.toHomeomorph.isOpenEmbedding,
    hsmooth.comp firstFlip.contDiff.contMDiff, h, fun p => ?_⟩
  set v : Fin (finrank ℝ E) → E := fun i => differential (𝓡 3) I φ (firstFlip p)
    (EuclideanSpace.single (Fin.cast h i) (1 : ℝ)) with hv
  have hd : (fun i => differential (𝓡 3) I (φ ∘ firstFlip) p
      (EuclideanSpace.single (Fin.cast h i) (1 : ℝ))) =
      Function.update v (Fin.cast h.symm 0) ((-1 : ℝ) • v (Fin.cast h.symm 0)) := by
    funext i
    have hc : differential (𝓡 3) I (φ ∘ firstFlip) p
        (EuclideanSpace.single (Fin.cast h i) (1 : ℝ)) = differential (𝓡 3) I φ (firstFlip p)
          (firstFlip (EuclideanSpace.single (Fin.cast h i) (1 : ℝ))) := by
      show mfderiv (𝓡 3) I (φ ∘ firstFlip) p _ = _
      rw [mfderiv_comp p (hsmooth.mdifferentiableAt (by simp))
        (firstFlip.contDiff.contMDiff (n := 1) |>.mdifferentiableAt one_ne_zero), mfderiv_eq_fderiv,
        firstFlip.fderiv]
      rfl
    rw [hc, Function.update_apply]
    split_ifs with hi
    · subst hi
      rw [show firstFlip (EuclideanSpace.single (Fin.cast h (Fin.cast h.symm 0)) (1 : ℝ)) =
          (-1 : ℝ) • EuclideanSpace.single (Fin.cast h (Fin.cast h.symm 0)) (1 : ℝ) from by
        ext j; fin_cases j <;> simp [firstFlip_apply], map_smul]
    · have hne : Fin.cast h i ≠ 0 := fun e => hi (Fin.ext (by simpa using congrArg Fin.val e))
      rw [show firstFlip (EuclideanSpace.single (Fin.cast h i) (1 : ℝ)) =
          EuclideanSpace.single (Fin.cast h i) (1 : ℝ) from by
        ext j; fin_cases j <;> simp [firstFlip_apply, Ne.symm hne]]
  rw [hd]
  have hp := hpos (firstFlip p)
  rw [ManifoldOrientation.neg_orient] at hp
  show IsPositiveFrame (o.orient (φ (firstFlip p))) _
  generalize o.orient (φ (firstFlip p)) = w at hp ⊢
  induction w using Module.Ray.ind with | h g hg =>
  rw [isPositiveFrame_rayOfNeZero, AlternatingMap.map_update_smul, Function.update_eq_self,
    smul_eq_mul, neg_one_mul, neg_pos]
  exact (isPositiveFrame_neg_rayOfNeZero hg).1 hp

omit [FiniteDimensional ℝ E] in
/-- A model seen through the reflection. -/
lemma AgreesWith.comp_firstFlip {φ : EuclideanSpace ℝ (Fin 3) → M}
    {K : Set (TangentBundle I M)} {S : Set (EuclideanSpace ℝ (Fin 3))} {L : FramedLink I M}
    (h : AgreesWith φ K S L) (hφ : ContMDiff (𝓡 3) I ∞ φ) :
    AgreesWith (φ ∘ firstFlip) K (firstFlip ⁻¹' S) L := by
  have hbox : firstFlip ⁻¹' modelBox = modelBox := Set.ext fun p => mem_modelBox_firstFlip
  refine ⟨?_, ?_⟩
  · rw [image_comp, show firstFlip '' modelBox = modelBox from by
      rw [← hbox, image_preimage_eq _ firstFlip.surjective, hbox]]
    exact h.1
  · rw [h.2]
    congr 1
    have key : ∀ p, tangentMap (𝓡 3) I (φ ∘ firstFlip) ⟨p, vertical⟩ =
        tangentMap (𝓡 3) I φ ⟨firstFlip p, vertical⟩ := fun p => by
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show mfderiv (𝓡 3) I (φ ∘ firstFlip) p vertical = _
      rw [mfderiv_comp p (hφ.mdifferentiableAt (by simp))
        (firstFlip.contDiff.contMDiff (n := 1) |>.mdifferentiableAt one_ne_zero), mfderiv_eq_fderiv,
        firstFlip.fderiv]
      exact congrArg (mfderiv (𝓡 3) I φ (firstFlip p)) firstFlip_vertical
    simp only [localPiece, key]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨firstFlip p, ⟨by simpa [firstFlip_involutive p] using hp.1,
        mem_modelBox_firstFlip.2 hp.2⟩, congrArg (fun q => tangentMap (𝓡 3) I φ ⟨q, vertical⟩)
            (firstFlip_involutive p)⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨firstFlip p, ⟨hp.1, mem_modelBox_firstFlip.2 hp.2⟩, rfl⟩

/-- In the opposite orientation the two smoothings of a triple change places. -/
lemma IsKauffmanTriple.of_neg {L LA LB : FramedLink I M} (h : IsKauffmanTriple (-o) L LA LB) :
    IsKauffmanTriple o L LB LA := by
  obtain ⟨φ, K, hφ, hL, hA, hB⟩ := h
  exact ⟨φ ∘ firstFlip, K, hφ.comp_firstFlip,
    preimage_firstFlip_crossingModel ▸ hL.comp_firstFlip hφ.2.1,
    preimage_firstFlip_smoothingModelB ▸ hB.comp_firstFlip hφ.2.1,
    preimage_firstFlip_smoothingModelA ▸ hA.comp_firstFlip hφ.2.1⟩

/-- Trivial circles do not depend on the orientation. -/
lemma IsTrivialCircleExtension.of_neg {L L' : FramedLink I M}
    (h : IsTrivialCircleExtension (-o) L L') : IsTrivialCircleExtension o L L' := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ ∘ firstFlip, hφ.comp_firstFlip,
    preimage_firstFlip_unknotModel ▸ h.comp_firstFlip hφ.2.1⟩

end Skein

namespace SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : ManifoldOrientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {o' : ManifoldOrientation J N} {g : M → N}
  {R : Type*} [CommRing R] {R' : Type*} [CommRing R'] [Algebra R R'] {A : Rˣ} {A' : R'ˣ}

/-- An orientation reversing embedding, with a change of coefficients that sends the parameter to
the inverse of the parameter, carries each linear relation between classes of links to the one
between the classes of their images. -/
theorem exists_reversingMap (hA : algebraMap R R' A = (↑A'⁻¹ : R')) (hg : ContMDiff I J ∞ g)
    (hinj : Function.Injective g) (ho : IsOrientationReversing o o' g) :
    ∃ f : SkeinModule o R A →ₗ[R] SkeinModule o' R' A',
      ∀ L, f (mk o R A L) =
        mk o' R' A' (L.map hg hinj (IsOrientationPreserving.injective_mfderiv ho)) := by
  have hA' : algebraMap R R' (↑A⁻¹ : R) = (A' : R') := by
    have e : algebraMap R R' (↑A⁻¹ : R) * algebraMap R R' A = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [hA] at e
    simpa using congrArg (· * (A' : R')) e
  set hi := IsOrientationPreserving.injective_mfderiv ho
  refine ⟨lift (fun L => mk o' R' A' (L.map hg hinj hi)) (fun L L' h => ?_) (fun L LA LB h => ?_)
    (fun L L' h => ?_), fun L => lift_mk _ _ _ _ L⟩
  · exact mk_eq_mk_of_isIsotopic (FramedLink.IsIsotopic.map (.rel _ _ h) hg hinj hi)
  · have h' : Skein.IsKauffmanTriple (-o') (L.map hg hinj hi) (LA.map hg hinj hi)
        (LB.map hg hinj hi) := h.map_union hg hinj ho (C := ∅) (by simp)
      (by rw [FramedLink.support_map, union_empty]) (by rw [FramedLink.support_map, union_empty])
      (by rw [FramedLink.support_map, union_empty])
    rw [mk_kauffmanTriple h'.of_neg, ← hA', ← hA, algebraMap_smul, algebraMap_smul, add_comm]
  · have h' : Skein.IsTrivialCircleExtension (-o') (L.map hg hinj hi) (L'.map hg hinj hi) :=
      h.map_union hg hinj ho (C := ∅) (by simp)
        (by rw [FramedLink.support_map, union_empty]) (by rw [FramedLink.support_map, union_empty])
    rw [mk_trivialCircleExtension h'.of_neg, ← hA', ← hA, ← map_pow, ← map_pow, ← map_add,
      ← map_neg, algebraMap_smul, add_comm]

end SkeinModule

end Canon

end
