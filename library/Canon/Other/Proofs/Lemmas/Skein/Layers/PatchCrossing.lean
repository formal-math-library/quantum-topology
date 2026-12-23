import Canon.Other.Proofs.Lemmas.Skein.Layers.HeightMap
import Canon.Other.Proofs.Lemmas.Skein.Layers.PatchSign
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.Smoothing
import Canon.Other.Proofs.Lemmas.Skein.Layers.VerticalCube
import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.Skein.VerticalFraming

/-!
# Resolving a crossing in a patch of the surface

A vertically framed link that is, in the cube over a patch of the surface, the model crossing is a
combination with unit coefficients of two vertically framed links: they are the link outside that
cube and the two smoothings inside. The coefficients are `A` and `A⁻¹` over a positive patch.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

namespace Skein

lemma mem_modelBox_reflect {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ modelBox) : (!₂[p 0, σ * p 1, p 2] : EuclideanSpace ℝ (Fin 3)) ∈ modelBox := by
  intro i
  fin_cases i
  exacts [hp 0, by rcases hσ with rfl | rfl <;> simp [hp 1], hp 2]

/-- Reflecting the second axis keeps the crossing and exchanges the smoothings. -/
lemma reflect_models (p : EuclideanSpace ℝ (Fin 3)) :
    let q : EuclideanSpace ℝ (Fin 3) := !₂[p 0, -1 * p 1, p 2]
    (q ∈ crossingModel ↔ p ∈ crossingModel) ∧ (q ∈ smoothingModelA ↔ p ∈ smoothingModelB) ∧
      (q ∈ smoothingModelB ↔ p ∈ smoothingModelA) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [crossingModel, smoothingModelA, smoothingModelB, mem_union, mem_ofPred_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_one_mul,
      neg_eq_zero, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add, neg_inj]
  exact and_congr_left' neg_eq_iff_eq_neg

variable (o : ManifoldOrientation I F) (R : Type*) [CommRing R] {A : Rˣ} [T2Space F]

/-- Resolution of a crossing over a patch: if a vertically framed link is the model crossing in
the cube over the patch, its class is a combination with unit coefficients of the classes of two
vertically framed links that carry the two smoothings there and agree with it elsewhere; over a
patch that preserves orientations the coefficients are `A` and `A⁻¹`. -/
theorem exists_resolution_patchCube (hE : finrank ℝ E = 2)
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsVerticallyFramed)
    {ψ : EuclideanSpace ℝ (Fin 2) → F} {ρ h δ μ : ℝ}
    (hψ : ContMDiffOn (𝓡 2) I ∞ ψ {p | ∀ i, |p i| < ρ}) (hinj : InjOn ψ {p | ∀ i, |p i| < ρ})
    (himm : ∀ p : EuclideanSpace ℝ (Fin 2), (∀ i, |p i| < ρ) →
      Injective (mfderiv (𝓡 2) I ψ p))
    (hδ : 0 < δ) (hμ : 0 < μ) (hδρ : 3 * δ ≤ ρ) (hμ0 : 3 * μ ≤ h) (hμ1 : 3 * μ ≤ 1 - h)
    (hmodel : L.image ∩ patchCube ψ h δ μ '' modelBox =
      patchCube ψ h δ μ '' (crossingModel ∩ modelBox)) :
    ∃ (LA LB : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) (u v : Rˣ),
      SkeinAlgebra.mk o R A L =
          (u : R) • SkeinAlgebra.mk o R A LA + (v : R) • SkeinAlgebra.mk o R A LB ∧
      LA.IsVerticallyFramed ∧ LB.IsVerticallyFramed ∧
      LA.image = (L.image \ patchCube ψ h δ μ '' modelBox) ∪
        patchCube ψ h δ μ '' (smoothingModelA ∩ modelBox) ∧
      LB.image = (L.image \ patchCube ψ h δ μ '' modelBox) ∪
        patchCube ψ h δ μ '' (smoothingModelB ∩ modelBox) ∧
      (PreservesOrientationAt (standardOrientation 2) o ψ 0 → u = A ∧ v = A⁻¹) := by
  set ι := patchCube ψ h δ μ
  obtain ⟨φ, σ, hσ, hφ, hval, hvert⟩ :=
    exists_isPositiveEmbedding_patchCube hE o hψ hinj himm hδ hμ hδρ hμ0 hμ1
  obtain ⟨L₁, hiso, himg, hfr⟩ := hL.exists_isIsotopic_const hμ
  set r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => !₂[p 0, σ * p 1, p 2]
  have hrr : ∀ p, r (r p) = p := fun p => by
    ext i; fin_cases i <;> rcases hσ with rfl | rfl <;> simp [r]
  have hφι : ∀ S, φ '' (S ∩ modelBox) = ι '' (r ⁻¹' S ∩ modelBox) := fun S => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, ⟨hpS, hp⟩, rfl⟩
      exact ⟨r p, ⟨by simpa [hrr] using hpS, mem_modelBox_reflect hσ hp⟩,
        (hval p fun i => (hp i).le).symm⟩
    · rintro _ ⟨p, ⟨hpS, hp⟩, rfl⟩
      refine ⟨r p, ⟨hpS, mem_modelBox_reflect hσ hp⟩, ?_⟩
      rw [hval _ fun i => (mem_modelBox_reflect hσ hp i).le]
      exact congrArg ι (hrr p)
  have hbox : φ '' modelBox = ι '' modelBox := by simpa using hφι univ
  have hcross : r ⁻¹' crossingModel = crossingModel := Set.ext fun p => by
    rcases hσ with rfl | rfl
    · rw [mem_preimage, show r p = p by ext i; fin_cases i <;> simp [r]]
    · exact (reflect_models p).1
  set K := L₁.support \ TotalSpace.proj ⁻¹' (φ '' modelBox)
  have hpiece : ∀ p ∈ modelBox, ∀ z : TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      z.proj = φ p → z.2 = ((0, μ) : E × ℝ) →
      tangentMap (𝓡 3) (I.prod 𝓘(ℝ)) φ ⟨p, vertical⟩ = z := fun p hp z h1 h2 =>
    TotalSpace.ext h1.symm (heq_of_eq ((hvert p hp).trans h2.symm))
  have hag : AgreesWith φ K crossingModel L₁ := by
    refine ⟨Set.disjoint_left.2 fun x ⟨z, hz, e⟩ hx => hz.2 (show z.proj ∈ _ from e ▸ hx),
      Subset.antisymm (fun z hz => ?_) (union_subset sdiff_subset ?_)⟩
    · by_cases hb : z.proj ∈ φ '' modelBox
      · have hm : z.proj ∈ L.image ∩ ι '' modelBox := ⟨himg ▸ ⟨z, hz, rfl⟩, hbox ▸ hb⟩
        rw [hmodel, ← hcross, ← hφι] at hm
        obtain ⟨p, hp, e⟩ := hm
        exact .inr ⟨p, hp, hpiece p hp.2 z e.symm (hfr z hz)⟩
      · exact .inl ⟨hz, hb⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hm : φ p ∈ L.image ∩ ι '' modelBox := by
        rw [hmodel, ← hcross, ← hφι]; exact mem_image_of_mem φ hp
      rw [← himg] at hm
      obtain ⟨z, hz, e⟩ := hm.1
      exact mem_of_eq_of_mem (hpiece p hp.2 z e (hfr z hz)) hz
  obtain ⟨LA, LB, hA, hB⟩ := exists_kauffmanTriple hφ hag
  have hvf : ∀ {S} {L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)},
      AgreesWith φ K S L' → L'.IsVerticallyFramed ∧
        L'.image = (L.image \ ι '' modelBox) ∪ ι '' (r ⁻¹' S ∩ modelBox) := fun {S L'} h' => by
    refine ⟨fun i t => ⟨μ, hμ, ?_⟩, ?_⟩
    · rcases h'.2.subset (mem_iUnion.2 ⟨i, t, rfl⟩ : L'.band i t ∈ L'.support) with hz | hz
      · exact hfr _ hz.1
      · obtain ⟨p, hp, e⟩ := hz
        rw [← e]; exact hvert p hp.2
    · rw [FramedLink.image, h'.2, image_union, localPiece, image_image, ← hφι, ← hbox, ← himg]
      congr 1
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz.1, rfl⟩, hz.2⟩
      · rintro ⟨⟨z, hz, rfl⟩, hx⟩; exact ⟨z, ⟨hz, hx⟩, rfl⟩
  obtain ⟨vA, iA⟩ := hvf hA
  obtain ⟨vB, iB⟩ := hvf hB
  have hmk : SkeinAlgebra.mk o R A L = (A : R) • SkeinAlgebra.mk o R A LA +
      (↑A⁻¹ : R) • SkeinAlgebra.mk o R A LB :=
    (SkeinAlgebra.mk_eq_of_isIsotopic o R A hiso).trans
      (SkeinModule.mk_kauffmanTriple ⟨φ, K, hφ, hag, hA, hB⟩)
  have hd : MDifferentiableAt (𝓡 2) I ψ 0 :=
    (hψ.contMDiffAt ((show IsOpen {p : EuclideanSpace ℝ (Fin 2) | ∀ i, |p i| < ρ} by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const).mem_nhds
        fun i => by
          simpa using lt_of_lt_of_le (by linarith : (0 : ℝ) < 3 * δ) hδρ)).mdifferentiableAt
      (by simp)
  have hsign := fun hp => sign_eq_one_of_patchCube hp hd hσ hμ ⟨by linarith, by linarith⟩ hφ hval
  rcases hσ with rfl | rfl
  · have e : ∀ S, r ⁻¹' S = S := fun S => Set.ext fun p => by
      rw [mem_preimage, show r p = p by ext i; fin_cases i <;> simp [r]]
    rw [e] at iA iB
    exact ⟨LA, LB, A, A⁻¹, hmk, vA, vB, iA, iB, fun _ => ⟨rfl, rfl⟩⟩
  · rw [show r ⁻¹' smoothingModelA = smoothingModelB from Set.ext fun p => (reflect_models p).2.1]
      at iA
    rw [show r ⁻¹' smoothingModelB = smoothingModelA from Set.ext fun p => (reflect_models p).2.2]
      at iB
    exact ⟨LB, LA, A⁻¹, A, hmk.trans (add_comm _ _), vB, vA, iB, iA,
      fun hp => absurd (hsign hp) (by norm_num)⟩

end Skein

end Canon
