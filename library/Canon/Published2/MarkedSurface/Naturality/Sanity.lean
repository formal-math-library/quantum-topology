/-
Tests for the naturality of integer laminations and of the skein algebra.
-/
import Canon.Lemmas.Links2.MarkedSurface.AnnulusCore
import Canon.Lemmas.Links2.MarkedSurface.SkeinMap
import Canon.Lemmas.MarkedSurface.Basis.Irreducible
import Canon.Lemmas.MarkedSurface.SimpleLoops
import Canon.MarkedSurface.Lamination.Sanity
import Canon.MarkedSurface.LaminationIsotopy
import Canon.Published2.MarkedSurface.Naturality

/-!
# Tests for the naturality of integer laminations and of the skein algebra

* The image of an integer lamination has the images of its curves as curves, with the weights
  kept.  The identity acts as the identity, a composite as the composite, and the inverse as the
  inverse; isotopic laminations have isotopic images.
* On the torus, exchanging the two factors carries `n` copies of the loop `Circle × {1}` to `n`
  copies of the loop `{1} × Circle`.
* The homomorphism of skein algebras that an embedding induces is the only one with `K ↦ h '' K` on
  diagrams.  The identity induces the identity, a composite the composite, and isotopic embeddings
  induce the same homomorphism.
* The annulus is embedded in the plane and in the torus.  The class of its core goes to `-2` in the
  plane, and to the class of the loop `Circle × {1}` in the torus, which is not `-2`.  Another
  embedding in the torus induces another homomorphism.
-/

namespace Published2.MarkedSurface.NaturalitySanity

open _root_.MarkedSurface Set Topology
open scoped Manifold ContDiff

variable {S T U : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
  {M : Set S} {N : Set T} {P : Set U}

/-! ### Laminations -/

/-- The curve `h '' C` has in the image lamination the weight that `C` has in the lamination. -/
theorem laminationMap_image (h : S ≃ₜ T) (hMN : h '' M = N) (μ : integerLaminations M)
    (C : Set S) : (laminationMap h hMN μ).1 (h '' C) = μ.1 C :=
  Finsupp.mapDomain_apply h.injective.image_injective μ.1 C

/-- The weight of a curve `D` of the image is the weight of the curve `h ⁻¹' D`. -/
theorem laminationMap_apply (h : S ≃ₜ T) (hMN : h '' M = N) (μ : integerLaminations M)
    (D : Set T) : (laminationMap h hMN μ).1 D = μ.1 (h ⁻¹' D) := by
  rw [← laminationMap_image h hMN, Set.image_preimage_eq D h.surjective]

/-- A subset of the surface is a curve of the image lamination exactly if it is the image of a
curve of the lamination. -/
theorem mem_support_laminationMap (h : S ≃ₜ T) (hMN : h '' M = N) (μ : integerLaminations M)
    (D : Set T) : D ∈ (laminationMap h hMN μ).1.support ↔ ∃ C ∈ μ.1.support, h '' C = D := by
  simp only [Finsupp.mem_support_iff, laminationMap_apply]
  refine ⟨fun hD => ⟨_, hD, Set.image_preimage_eq D h.surjective⟩, ?_⟩
  rintro ⟨C, hC, rfl⟩
  rwa [Set.preimage_image_eq C h.injective]

/-- The identity of the surface acts as the identity on the laminations. -/
theorem laminationMap_refl (μ : integerLaminations M) :
    laminationMap (Homeomorph.refl S) (by simp) μ = μ := by
  refine Subtype.ext (Finsupp.ext fun C => ?_)
  rw [laminationMap_apply]
  rfl

/-- A composite of isomorphisms acts as the composite on the laminations. -/
theorem laminationMap_trans (h : S ≃ₜ T) (hMN : h '' M = N) (k : T ≃ₜ U) (hNP : k '' N = P)
    (μ : integerLaminations M) :
    laminationMap (h.trans k) (by rw [← hNP, ← hMN, Set.image_image]; rfl) μ =
      laminationMap k hNP (laminationMap h hMN μ) := by
  refine Subtype.ext (Finsupp.ext fun C => ?_)
  simp only [laminationMap_apply]
  rfl

/-- The action of an isomorphism on the laminations is a bijection. -/
theorem laminationMap_bijective (h : S ≃ₜ T) (hMN : h '' M = N) :
    Function.Bijective (laminationMap h hMN) := by
  refine ⟨fun μ ν hμν => Subtype.ext (Finsupp.ext fun C => ?_), fun ν =>
    ⟨laminationMap h.symm (by simp [← hMN, Set.image_image]) ν,
      Subtype.ext (Finsupp.ext fun D => ?_)⟩⟩
  · rw [← laminationMap_image h hMN μ, hμν, laminationMap_image]
  · rw [laminationMap_apply, laminationMap_apply, ← Set.preimage_comp]
    simp

/-- Isotopic laminations have isotopic images. -/
theorem laminationIsotopic_laminationMap (h : S ≃ₜ T) (hMN : h '' M = N)
    {μ ν : integerLaminations M} (hμν : LaminationIsotopic M μ.1 ν.1) :
    LaminationIsotopic N (laminationMap h hMN μ).1 (laminationMap h hMN ν).1 := by
  obtain ⟨F, hF, hF0, hFM, hF1⟩ := hμν
  refine ⟨fun t => (h.symm.trans (F t)).trans h, ?_, ?_, fun t y hy => ?_, fun D => ?_⟩
  · exact h.continuous.comp
      (hF.comp (continuous_fst.prodMk (h.symm.continuous.comp continuous_snd)))
  · ext y
    simp [hF0]
  · rw [← hMN] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simp [hFM t x hx]
  · rw [laminationMap_apply, laminationMap_apply, ← hF1]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨h.symm y, by simpa using hy, by simpa using congrArg h.symm hyx⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨h z, hz, by simp⟩

/-- At the end of an isotopy of the surface that fixes the marked points, every lamination has
moved to an isotopic one: isotopic isomorphisms act in the same way on isotopy classes. -/
theorem laminationIsotopic_laminationMap_of_isotopy (F : unitInterval → S ≃ₜ S)
    (hF : Continuous fun x : unitInterval × S => F x.1 x.2) (hF0 : F 0 = Homeomorph.refl S)
    (hFM : ∀ t, ∀ x ∈ M, F t x = x) (hM : F 1 '' M = M) (μ : integerLaminations M) :
    LaminationIsotopic M μ.1 (laminationMap (F 1) hM μ).1 :=
  ⟨F, hF, hF0, hFM, laminationMap_image (F 1) hM μ⟩

/-- On the torus without marked points, exchanging the two factors carries the lamination of `n`
copies of the loop `Circle × {1}` to the one of `n` copies of the loop `{1} × Circle`. -/
theorem laminationMap_prodComm {n : ℕ} (hn : n ≠ 0) :
    (laminationMap (N := ∅) (Homeomorph.prodComm Circle Circle) (Set.image_empty _)
      ⟨_, LaminationSanity.isIntegerLamination_torus_loop hn⟩).1 =
      Finsupp.single {q : Circle × Circle | q.1 = 1} n := by
  refine (Finsupp.mapDomain_single).trans ?_
  rw [image_prodComm_torus_loop]

/-! ### The skein algebra -/

section Embedding

variable [T2Space S] [CompactSpace S] [T2Space T] [SecondCountableTopology T]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H T] [IsManifold I ∞ T] (hT : IsMarkedSurface I T N)
  {h : S → T} (hh : IsEmbedding h) (hMN : h ⁻¹' N = M) (hin : h '' M ⊆ interior (range h))

/-- The induced homomorphism is the only ring homomorphism of the skein algebras that sends the
class of every curve diagram to the class of its image. -/
theorem eq_skeinMap_iff (φ : SkeinAlgebra M →+* SkeinAlgebra N) :
    φ = skeinMap hT hh hMN hin ↔
      ∀ K, IsCurveDiagram M K → φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk N (h '' K) := by
  refine ⟨?_, fun hφ => SkeinAlgebra.ringHom_ext fun K hK =>
    (hφ K hK).trans (skeinMap_mk hT hh hMN hin hK).symm⟩
  rintro rfl K hK
  exact skeinMap_mk hT hh hMN hin hK

/-- Embeddings that are isotopic, by an isotopy of the surface which fixes the marked points, induce
the same homomorphism. -/
theorem skeinMap_eq_of_isotopy (F : unitInterval → T ≃ₜ T)
    (hF : Continuous fun x : unitInterval × T => F x.1 x.2) (hF0 : F 0 = Homeomorph.refl T)
    (hFN : ∀ t, ∀ x ∈ N, F t x = x) {k : S → T} (hk : IsEmbedding k) (hkN : k ⁻¹' N = M)
    (hkin : k '' M ⊆ interior (range k)) (hhk : ∀ x, F 1 (h x) = k x) :
    skeinMap hT hk hkN hkin = skeinMap hT hh hMN hin := by
  refine AlgHom.coe_ringHom_injective ((eq_skeinMap_iff hT hh hMN hin _).2 fun K hK =>
    (skeinMap_mk hT hk hkN hkin hK).trans (SkeinAlgebra.mk_eq_of_ambientIsotopic
      (isCurveDiagram_image ⟨hh, hMN, hin⟩ (isOpen_image_source I hT.finrank_eq_two hh) hK)
      (isCurveDiagram_image ⟨hk, hkN, hkin⟩ (isOpen_image_source I hT.finrank_eq_two hk) hK)
      ⟨F, hF, hF0, hFN, ?_⟩).symm)
  rw [image_image]
  exact image_congr fun x _ => hhk x

/-- The identity of a compact marked surface induces the identity. -/
theorem skeinMap_id [CompactSpace T] :
    skeinMap hT .id rfl (by simp) = AlgHom.id ℤ (SkeinAlgebra N) :=
  AlgHom.coe_ringHom_injective ((eq_skeinMap_iff hT .id rfl (by simp) _).2 fun K _ => by simp).symm

/-- A composite of embeddings induces the composite. -/
theorem skeinMap_comp [CompactSpace T] [T2Space U] [SecondCountableTopology U]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' U] [IsManifold J ∞ U]
    (hU : IsMarkedSurface J U P) {k : T → U} (hk : IsEmbedding k) (hNP : k ⁻¹' P = N)
    (hkin : k '' N ⊆ interior (range k)) :
    skeinMap hU (hk.comp hh) (by rw [preimage_comp, hNP, hMN])
        (IsMarkedEmbedding.comp ⟨hk, hNP, hkin⟩ ⟨hh, hMN, hin⟩).image_subset_interior =
      (skeinMap hU hk hNP hkin).comp (skeinMap hT hh hMN hin) := by
  refine AlgHom.coe_ringHom_injective ((eq_skeinMap_iff hU _ _ _ _).2 fun K hK => ?_).symm
  rw [RingHom.coe_coe, AlgHom.comp_apply, skeinMap_mk hT hh hMN hin hK, skeinMap_mk hU hk hNP hkin
    (isCurveDiagram_image ⟨hh, hMN, hin⟩ (isOpen_image_source I hT.finrank_eq_two hh) hK),
    image_comp]

end Embedding

/-- The annulus in the plane: the class of its core becomes `-2`. -/
theorem skeinMap_annulus_plane :
    skeinMap (N := ∅) (I := 𝓘(ℝ, ℂ)) ⟨Complex.finrank_real_complex, finite_empty⟩
        isEmbedding_annulus_plane preimage_empty (by simp)
        (SkeinAlgebra.mk ∅ {q | (q.2 : ℝ) = 1 / 2}) = -2 := by
  rw [skeinMap_mk _ _ _ _ isCurveDiagram_annulus_core, image_annulus_plane_core,
    SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval (isCurveDiagram_unit_circle (empty_inter _))
      (isCurveDiagram_empty _) ((isLoopRemoval_unit_circle_iff (P := ∅) (empty_inter _)).2
        ⟨rfl, by simp⟩), SkeinAlgebra.mk_empty, mul_one]

/-- The annulus in the torus: the class of its core becomes the class of the loop `Circle × {1}`,
which is not `-2`. -/
theorem skeinMap_annulus_torus :
    skeinMap (N := ∅) isMarkedSurface_torus isEmbedding_annulus_torus preimage_empty (by simp)
        (SkeinAlgebra.mk ∅ {q | (q.2 : ℝ) = 1 / 2}) = SkeinAlgebra.mk ∅ {q | q.2 = 1} ∧
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q | q.2 = 1} ≠ -2 := by
  refine ⟨by rw [skeinMap_mk _ _ _ _ isCurveDiagram_annulus_core, image_annulus_torus_core],
    fun h => ?_⟩
  have hB := irreducible_basis isMarkedSurface_torus fun x _ => by simp
  have hempty := isIrreducible_empty (∅ : Set (Circle × Circle))
  have hne : SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q | q.2 = 1} ≠ SkeinAlgebra.mk ∅ ∅ := by
    rw [Ne, hB.2.2 _ _ isIrreducible_torus_loop hempty]
    rintro ⟨F, -, -, -, hF⟩
    exact (image_eq_empty.1 hF).subset (show (1 : Circle × Circle) ∈ {q | q.2 = 1} from rfl)
  have h1 := (LinearIndepOn.pair_iff id hne).1 (hB.1.mono (pair_subset
    (mem_image_of_mem _ isIrreducible_torus_loop) (mem_image_of_mem _ hempty))) 1 2 (by
      simp [h, SkeinAlgebra.mk_empty])
  exact one_ne_zero h1.1

/-- The annulus is also embedded in the torus with the loop `{1} × Circle` as image of its core.
This embedding induces another homomorphism. -/
theorem skeinMap_annulus_torus_ne :
    skeinMap (M := ∅) (N := ∅) isMarkedSurface_torus isEmbedding_annulus_torus preimage_empty
        (by simp) ≠
      skeinMap (M := ∅) (N := ∅) isMarkedSurface_torus
        ((Homeomorph.prodComm Circle Circle).isEmbedding.comp isEmbedding_annulus_torus)
        preimage_empty (by simp) := by
  intro h
  have h1 := DFunLike.congr_fun h (SkeinAlgebra.mk ∅ {q | (q.2 : ℝ) = 1 / 2})
  rw [skeinMap_mk _ _ _ _ isCurveDiagram_annulus_core,
    skeinMap_mk _ _ _ _ isCurveDiagram_annulus_core, image_comp, image_annulus_torus_core,
    image_prodComm_torus_loop] at h1
  exact mk_torus_axes_ne h1.symm

end Published2.MarkedSurface.NaturalitySanity
