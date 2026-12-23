/-
Tests for the isomorphism of skein algebras induced by an isomorphism of marked surfaces.
-/
import Canon.Published2.MarkedSurface.Naturality.Sanity
import Canon.Published2.MarkedSurface.SkeinEquiv

/-!
# Tests for the induced isomorphism of skein algebras

* It sends the class of `K` to the class of `h '' K`, is determined by this, and its inverse is
  induced by the inverse of `h`.  For compact marked surfaces it is the homomorphism that `h`
  induces as an embedding.
* It carries the bracelet, the band and the bangle of a lamination to those of the image of the
  lamination.
* The automorphisms of a marked surface act: the identity acts as the identity, a composite as the
  composite; a homeomorphism isotopic to the identity acts as the identity.
* On the torus, exchanging the two factors acts as an automorphism of order two that exchanges the
  classes of the loops `Circle × {1}` and `{1} × Circle`, which are different; so it acts in another
  way than the identity.
-/

namespace Published2.MarkedSurface.SkeinEquivSanity

open _root_.MarkedSurface
open scoped Manifold ContDiff

variable {S T U : Type*} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
  {M : Set S} {N : Set T} {P : Set U}

/-- The isomorphism on the class of a diagram. -/
theorem skeinEquiv_mk (h : S ≃ₜ T) (hMN : h '' M = N) (K : Set S) :
    skeinEquiv h hMN (SkeinAlgebra.mk M K) = SkeinAlgebra.mk N (h '' K) :=
  isoHom_mk h hMN K

/-- The inverse of the isomorphism is induced by the inverse of the isomorphism of surfaces. -/
theorem skeinEquiv_symm (h : S ≃ₜ T) (hMN : h '' M = N) (hNM : h.symm '' N = M) :
    (skeinEquiv h hMN).symm = skeinEquiv h.symm hNM :=
  rfl

/-- Two isomorphisms of skein algebras with the same values on the diagrams are equal, so the
induced one is determined by its values. -/
theorem eq_skeinEquiv (h : S ≃ₜ T) (hMN : h '' M = N) (φ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra N)
    (hφ : ∀ K, IsCurveDiagram M K → φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk N (h '' K)) :
    φ = skeinEquiv h hMN :=
  AlgEquiv.ext fun x => RingHom.congr_fun (SkeinAlgebra.ringHom_ext
    (F := (φ : SkeinAlgebra M →+* SkeinAlgebra N))
    (G := (skeinEquiv h hMN : SkeinAlgebra M →+* SkeinAlgebra N))
    fun K hK => (hφ K hK).trans (skeinEquiv_mk h hMN K).symm) x

/-- For compact marked surfaces the isomorphism is the homomorphism that the isomorphism of surfaces
induces as an embedding. -/
theorem skeinEquiv_eq_skeinMap [T2Space S] [CompactSpace S] [T2Space T] [SecondCountableTopology T]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H T] [IsManifold I ∞ T] (hT : IsMarkedSurface I T N)
    (h : S ≃ₜ T) (hMN : h '' M = N) :
    (skeinEquiv h hMN : SkeinAlgebra M →ₐ[ℤ] SkeinAlgebra N) =
      skeinMap hT h.isEmbedding (by rw [← hMN, Set.preimage_image_eq M h.injective]) (by simp) :=
  isoHom_eq_skeinMap hT h hMN

/-- The isomorphism sends the bracelet, the band and the bangle of a lamination to those of the
image of the lamination. -/
theorem skeinEquiv_bracelet_band_bangle (h : S ≃ₜ S) (hM : h '' M = M) (μ : integerLaminations M) :
    skeinEquiv h hM (bracelet M μ.1) = bracelet M (laminationMap h hM μ).1 ∧
      skeinEquiv h hM (band M μ.1) = band M (laminationMap h hM μ).1 ∧
      skeinEquiv h hM (bangle M μ.1) = bangle M (laminationMap h hM μ).1 :=
  LaminationSanity.bracelet_band_bangle_mapDomain_image h hM (skeinEquiv h hM : _ →+* _)
    (skeinEquiv_mk h hM) μ.1

/-- The identity of the surface acts as the identity. -/
theorem skeinEquiv_refl :
    skeinEquiv (Homeomorph.refl S) (by simp) = (AlgEquiv.refl : SkeinAlgebra M ≃ₐ[ℤ] _) :=
  (eq_skeinEquiv _ _ _ fun K _ => by simp).symm

/-- A composite of isomorphisms acts as the composite. -/
theorem skeinEquiv_trans (h : S ≃ₜ T) (hMN : h '' M = N) (k : T ≃ₜ U) (hNP : k '' N = P) :
    skeinEquiv (h.trans k) (by rw [← hNP, ← hMN, Set.image_image]; rfl) =
      (skeinEquiv h hMN).trans (skeinEquiv k hNP) :=
  (eq_skeinEquiv _ _ _ fun K _ => by
    rw [AlgEquiv.trans_apply, skeinEquiv_mk, skeinEquiv_mk, Set.image_image]
    rfl).symm

/-- At the end of an isotopy of the surface that fixes the marked points, a homeomorphism acts as
the identity on the skein algebra: the mapping class group acts. -/
theorem skeinEquiv_of_isotopy (F : unitInterval → S ≃ₜ S)
    (hF : Continuous fun x : unitInterval × S => F x.1 x.2) (hF0 : F 0 = Homeomorph.refl S)
    (hFM : ∀ t, ∀ x ∈ M, F t x = x) (hM : F 1 '' M = M) :
    skeinEquiv (F 1) hM = AlgEquiv.refl :=
  (eq_skeinEquiv _ _ _ fun _ hK => SkeinAlgebra.mk_eq_of_ambientIsotopic hK (hM ▸ hK.image (F 1))
    ⟨F, hF, hF0, hFM, rfl⟩).symm

/-- On the torus without marked points, exchanging the two factors exchanges the classes of the
loops `Circle × {1}` and `{1} × Circle`, which are different. -/
theorem skeinEquiv_prodComm :
    skeinEquiv (N := ∅) (Homeomorph.prodComm Circle Circle) (Set.image_empty _)
        (SkeinAlgebra.mk ∅ {q | q.2 = 1}) = SkeinAlgebra.mk ∅ {q | q.1 = 1} ∧
      skeinEquiv (N := ∅) (Homeomorph.prodComm Circle Circle) (Set.image_empty _)
        (SkeinAlgebra.mk ∅ {q | q.1 = 1}) = SkeinAlgebra.mk ∅ {q | q.2 = 1} ∧
      SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q | q.1 = 1} ≠
        SkeinAlgebra.mk ∅ {q | q.2 = 1} := by
  refine ⟨(skeinEquiv_mk _ _ _).trans (by rw [image_prodComm_torus_loop]),
    (skeinEquiv_mk _ _ _).trans (congrArg _ ?_), mk_torus_axes_ne⟩
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hq
    exact ⟨(q.2, q.1), hq, rfl⟩

/-- On the torus without marked points, exchanging the two factors and the identity act in different
ways: the isomorphism of skein algebras depends on the isomorphism of surfaces. -/
theorem skeinEquiv_prodComm_ne_refl :
    skeinEquiv (M := ∅) (N := ∅) (Homeomorph.prodComm Circle Circle) (Set.image_empty _) ≠
      skeinEquiv (M := ∅) (N := ∅) (Homeomorph.refl (Circle × Circle)) (Set.image_empty _) := by
  obtain ⟨h1, -, h2⟩ := skeinEquiv_prodComm
  intro h
  rw [h, skeinEquiv_mk] at h1
  exact h2 (h1.symm.trans (congrArg _ (Set.image_id _)))

end Published2.MarkedSurface.SkeinEquivSanity
