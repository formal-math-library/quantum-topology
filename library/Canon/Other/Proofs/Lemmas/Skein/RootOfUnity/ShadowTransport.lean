import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.MapComp
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift
import Canon.Other.Proofs.Lemmas.Skein.PointRemoval
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Shadow
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Transport

/-!
# Shadows along embeddings, changes of base point and removals of finitely many points

A functional with a shadow pulls back along a positive embedding to one with the pulled back
shadow. In the other direction a link and a knot are moved off finitely many points together, so
that the complement of finitely many points has the same skein module and a functional has a
shadow as soon as its restriction to the complement has the restricted one.

## Main results

* `Canon.Skein.HasShadowAlong.comp_map`
* `Canon.Skein.HasShadowAlong.of_comp_map_of_avoiding`
* `Canon.Skein.HasShadowAlong.of_comp_map`
* `Canon.Skein.HasShadow.comp_map`
* `Canon.Skein.HasShadow.changeBasePoint`
* `Canon.Skein.HasShadow.of_comp_map`
* `Canon.Skein.comp_mem_shadowSupport`
* `Canon.Skein.mem_shadowSupport_of_comp_map`
* `Canon.SkeinModule.bijective_map_of_range_eq_compl_finite`
-/

noncomputable section

open Set Function MeasureTheory Polynomial Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H' W] [IsManifold J ∞ W]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J W} {f : W → M}

namespace SkeinModule

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A link beside a threaded one is carried to the images under an embedding. -/
theorem threadBeside_map (T : R[X]) (L K : FramedLink J W) (hd : Disjoint L.image K.image)
    (hf : ContMDiff J I ∞ f) (hfi : Injective f) (hfo : IsOrientationPreserving o' o f)
    (hd' : Disjoint (L.map hf hfi hfo.injective_mfderiv).image
      (K.map hf hfi hfo.injective_mfderiv).image) :
    threadBeside o A T (L.map hf hfi hfo.injective_mfderiv)
        (K.map hf hfi hfo.injective_mfderiv) hd' =
      map R A hf hfi hfo (threadBeside o' A T L K hd) := by
  refine Eq.trans ?_ (threadEach_map (L.union K hd) (Fin.append (fun _ => X) fun _ => T) hf hfi hfo)
  refine (threadEach_of_band_eq (K := (L.union K hd).map hf hfi hfo.injective_mfderiv)
    (K' := (L.map hf hfi hfo.injective_mfderiv).union (K.map hf hfi hfo.injective_mfderiv) hd')
    (Equiv.refl _) (fun _ => false) (fun i t => ?_) _)
  show Fin.append (fun i t => tangentMap J I f (L.band i t))
      (fun i t => tangentMap J I f (K.band i t)) i t =
        tangentMap J I f (Fin.append L.band K.band i t)
  induction i using Fin.addCases <;> simp

end SkeinModule

namespace Skein

/-- A link is moved off finitely many points by a smooth family of immersive injective maps which
starts at the identity. -/
theorem exists_family_avoiding (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M)
    {P : Set M} (hP : P.Finite) (U : FramedLink I M) :
    ∃ g : ℝ → M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => g p.1 p.2) ∧
      (∀ s, Injective (g s)) ∧ (∀ s x, Injective (mfderiv I I (g s) x)) ∧ g 0 = id ∧
      IsOrientationPreserving o o (g 1) ∧ Disjoint P (g 1 '' U.image) := by
  induction P, hP using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun _ => id, contMDiff_snd, fun _ => injective_id,
      fun _ x => by simp only [mfderiv_id]; exact injective_id, rfl,
      isOrientationPreserving_id o, Set.empty_disjoint _⟩
  | @insert x P hx hP ih =>
    obtain ⟨g, hg, hgi, hgd, hg0, hgo, hgP⟩ := ih
    have hgs : ∀ s, ContMDiff I I ∞ (g s) := fun s =>
      hg.comp (contMDiff_const.prodMk contMDiff_id)
    obtain ⟨φ, hφ, hφ0, hφP⟩ :=
      exists_isPositiveEmbedding_centred hE o hP.isClosed.isOpen_compl hx
    set V := U.map (hgs 1) (hgi 1) (hgd 1) with hV
    obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_null volume isOpen_univ univ_nonempty
      (hφ.measure_preimage_image_eq_zero V)
    obtain ⟨h, hh, hhi, hhd, hh0, hho, hhw, hhfix⟩ := hφ.exists_moveFamily 0 w
    have hhs : ∀ s, ContMDiff I I ∞ (h s) := fun s =>
      hh.comp (contMDiff_const.prodMk contMDiff_id)
    refine ⟨fun s => h s ∘ g s, hh.comp (contMDiff_fst.prodMk hg),
      fun s => (hhi s).comp (hgi s), fun s y => ?_, by simp [hg0, hh0], hho.comp hgo ?_ ?_, ?_⟩
    · rw [mfderiv_comp y ((hhs s).mdifferentiableAt (by simp))
        ((hgs s).mdifferentiableAt (by simp))]
      exact (hhd s _).comp (hgd s y)
    · exact (hhs 1).mdifferentiable (by simp)
    · exact (hgs 1).mdifferentiable (by simp)
    rw [Set.disjoint_left]
    rintro p hp ⟨z, hz, rfl⟩
    have hzV : g 1 z ∈ V.image := by rw [hV, FramedLink.image_map]; exact ⟨z, hz, rfl⟩
    rcases hp with hp | hp
    · refine hw (show φ w ∈ V.image from ?_)
      rw [show φ w = g 1 z from hhi 1 (by rw [hhw, hφ0]; exact hp.symm)]
      exact hzV
    · have hfix := congrArg Bundle.TotalSpace.proj (hhfix 1 ⟨h 1 (g 1 z), 0⟩ fun hr => hφP hr hp)
      exact disjoint_left.1 hgP hp ⟨z, hz, (hhi 1 hfix).symm⟩

variable {A : ℂˣ} {x₀ : M} {y₀ : W} {N : ℕ}

/-- A functional with a shadow along a map pulls back along an embedding to one with the shadow
along the composite. -/
theorem HasShadowAlong.comp_map {X : Type*} [TopologicalSpace X] {z₀ : X} {h : M → X}
    {χ : FundamentalGroup X z₀ → ℂ} {φ : SkeinModule o ℂ A →ₗ[ℂ] ℂ}
    (hφ : HasShadowAlong h N χ φ) (hf : ContMDiff J I ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving o' o f) :
    HasShadowAlong (h ∘ f) N χ (φ.comp (SkeinModule.map ℂ A hf hfi hfo)) := by
  intro L K hd hK g hg
  have hd' : Disjoint (L.map hf hfi hfo.injective_mfderiv).image
      (K.map hf hfi hfo.injective_mfderiv).image := by
    rw [FramedLink.image_map, FramedLink.image_map, disjoint_image_iff hfi]
    exact hd
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    ← SkeinModule.threadBeside_map _ L K hd hf hfi hfo hd', SkeinModule.map_mk]
  exact hφ _ _ hd' hK g hg

/-- A functional with a shadow pulls back along an embedding to one with the pulled back
shadow. -/
theorem HasShadow.comp_map {χ : FundamentalGroup M x₀ → ℂ} {φ : SkeinModule o ℂ A →ₗ[ℂ] ℂ}
    (h : HasShadow N χ φ) (hf : ContMDiff J I ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving o' o f) (hy : f y₀ = x₀) :
    HasShadow N (χ ∘ FundamentalGroup.mapOfEq ⟨f, hf.continuous⟩ hy)
      (φ.comp (SkeinModule.map ℂ A hf hfi hfo)) :=
  fun L K hd hK _g hg => HasShadowAlong.comp_map h hf hfi hfo L K hd hK _
    (hg.mapOfEq ⟨f, hf.continuous⟩ hy)

/-- A shadow along a map is carried to every base point of the path component of the target. -/
theorem HasShadowAlong.changeBasePoint {X : Type*} [TopologicalSpace X] {z₀ z₁ : X} {h : M → X}
    (p : Path z₁ z₀) {χ : FundamentalGroup X z₀ → ℂ} {φ : SkeinModule o ℂ A →ₗ[ℂ] ℂ}
    (hφ : HasShadowAlong h N χ φ) :
    HasShadowAlong h N (χ ∘ FundamentalGroup.fundamentalGroupMulEquivOfPath p) φ :=
  fun L K hd hK _ hg => hφ L K hd hK _ (hg.mulEquivOfPath p)

/-- A shadow is carried to every base point of the path component. -/
theorem HasShadow.changeBasePoint {x₁ : M} (p : Path x₁ x₀) {χ : FundamentalGroup M x₀ → ℂ}
    {φ : SkeinModule o ℂ A →ₗ[ℂ] ℂ} (h : HasShadow N χ φ) :
    HasShadow N (χ ∘ FundamentalGroup.fundamentalGroupMulEquivOfPath p) φ :=
  HasShadowAlong.changeBasePoint p h

/-- The characters in the support are carried to every base point of the path component. -/
theorem comp_changeBasePoint_mem_shadowSupport {x₁ : M} (p : Path x₁ x₀)
    {χ : FundamentalGroup M x₀ → ℂ} (h : χ ∈ shadowSupport o A x₀ N) :
    χ ∘ FundamentalGroup.fundamentalGroupMulEquivOfPath p ∈ shadowSupport o A x₁ N := by
  obtain ⟨⟨ρ, rfl⟩, φ, hne, hφ⟩ := h
  exact ⟨⟨ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom, rfl⟩,
    φ, hne, hφ.changeBasePoint p⟩

/-- A character in the support pulls back to one along an embedding which is onto on skein
modules. -/
theorem comp_mem_shadowSupport (hf : ContMDiff J I ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving o' o f) (hy : f y₀ = x₀)
    (hsurj : Surjective (SkeinModule.map ℂ A hf hfi hfo)) {χ : FundamentalGroup M x₀ → ℂ}
    (h : χ ∈ shadowSupport o A x₀ N) :
    χ ∘ FundamentalGroup.mapOfEq ⟨f, hf.continuous⟩ hy ∈ shadowSupport o' A y₀ N := by
  obtain ⟨⟨ρ, rfl⟩, φ, hne, hφ⟩ := h
  refine ⟨⟨ρ.comp (FundamentalGroup.mapOfEq ⟨f, hf.continuous⟩ hy), rfl⟩, _, fun e => hne ?_,
    hφ.comp_map hf hfi hfo hy⟩
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := hsurj v
  exact LinearMap.congr_fun e u

/-- A functional has a shadow along a map when its restriction to an open piece has it along the
composite and every link is moved into the piece by a family of embeddings from the identity. -/
theorem HasShadowAlong.of_comp_map_of_avoiding {X : Type*} [TopologicalSpace X] {z₀ : X}
    {h : M → X} (hh : Continuous h) (hf : ContMDiff J I ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving o' o f)
    (havoid : ∀ U : FramedLink I M, ∃ g : ℝ → M → M,
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => g p.1 p.2) ∧ (∀ s, Injective (g s)) ∧
      (∀ s x, Injective (mfderiv I I (g s) x)) ∧ g 0 = id ∧ g 1 '' U.image ⊆ range f)
    {χ : FundamentalGroup X z₀ → ℂ} {φ : SkeinModule o ℂ A →ₗ[ℂ] ℂ}
    (hφ : HasShadowAlong (h ∘ f) N χ (φ.comp (SkeinModule.map ℂ A hf hfi hfo))) :
    HasShadowAlong h N χ φ := by
  intro L K hd hK g hg
  obtain ⟨m, hm, hmi, hmd, hm0, hmP⟩ := havoid (L.union K hd)
  have hms : ∀ s, ContMDiff I I ∞ (m s) := fun s => hm.comp (contMDiff_const.prodMk contMDiff_id)
  set L₁ := L.map (hms 1) (hmi 1) (hmd 1)
  set K₁ := K.map (hms 1) (hmi 1) (hmd 1)
  have himg : ∀ {S : Set M}, S ⊆ (L.union K hd).image → m 1 '' S ⊆ range f := fun hS =>
    (image_mono hS).trans hmP
  rw [FramedLink.image_union] at himg
  have hbij : ∀ p, Bijective (mfderiv J I f p) := fun p => (hfo p).bijective
  have : Nonempty W := by
    have hz : K.curve ⟨0, by omega⟩ 0 ∈ K.image := FramedLink.mem_image.2 ⟨_, 0, rfl⟩
    obtain ⟨w, -⟩ := @himg K.image subset_union_right _ (mem_image_of_mem (m 1) hz)
    exact ⟨w⟩
  obtain ⟨L₂, hL₂⟩ := FramedLink.exists_map_eq_of_image_subset hf hfi hbij L₁
    (by rw [FramedLink.image_map]; exact himg subset_union_left)
  obtain ⟨K₂, hK₂⟩ := FramedLink.exists_map_eq_of_image_subset hf hfi hbij K₁
    (by rw [FramedLink.image_map]; exact himg subset_union_right)
  have hd₂ : Disjoint L₂.image K₂.image := by
    have eL := congrArg FramedLink.image hL₂
    have eK := congrArg FramedLink.image hK₂
    rw [FramedLink.image_map, FramedLink.image_map] at eL eK
    rw [← disjoint_image_iff hfi, eL, eK, disjoint_image_iff (hmi 1)]
    exact hd
  have hn : K₂.numComponents = 1 :=
    (congrArg FramedLink.numComponents hK₂).trans hK
  have hd₁ : ∀ s, Disjoint (L.map (hms s) (hmi s) (hmd s)).image
      (K.map (hms s) (hmi s) (hmd s)).image := fun s => by
    rw [FramedLink.image_map, FramedLink.image_map, disjoint_image_iff (hmi s)]
    exact hd
  have hsupp : ∀ U : FramedLink I M,
      (U.map (hms 0) (hmi 0) (hmd 0)).support = U.support := fun U => by
    rw [FramedLink.support_map, hm0, tangentMap_id, image_id]
  have hLiso : L.IsIsotopic L₁ := .trans _ (L.map (hms 0) (hmi 0) (hmd 0)) _
    (FramedLink.isIsotopic_of_support_eq (hsupp L).symm)
    (.rel _ _ (L.isotopyStep_map_family hm hmi hmd rfl rfl (hms 0) (hms 1) (hmi 0) (hmi 1)
      (hmd 0) (hmd 1)))
  have hT : SkeinModule.threadBeside o A (Chebyshev.C ℂ (N : ℤ)) L K hd =
      SkeinModule.threadBeside o A (Chebyshev.C ℂ (N : ℤ)) L₁ K₁ (hd₁ 1) := by
    refine Eq.trans ?_ (SkeinModule.threadBeside_eq_of_family _
      (FramedLink.isSmoothFamily_map L hm hmi hmd) (FramedLink.isSmoothFamily_map K hm hmi hmd)
      hd₁ 0 1)
    refine (SkeinModule.threadEach_of_band_eq
      (K := L.union K hd)
      (K' := ((FramedLink.isSmoothFamily_map L hm hmi hmd).member 0).union
        ((FramedLink.isSmoothFamily_map K hm hmi hmd).member 0) (hd₁ 0))
      (Equiv.refl _) (fun _ => false) (fun i t => ?_) _).symm
    show Fin.append (fun i t => tangentMap I I (m 0) (L.band i t))
      (fun i t => tangentMap I I (m 0) (K.band i t)) i t = Fin.append L.band K.band i t
    rw [hm0, tangentMap_id]
    induction i using Fin.addCases <;> simp
  have hmap : ∀ (L' K' : FramedLink I M), L₂.map hf hfi (fun p => (hbij p).injective) = L' →
      K₂.map hf hfi (fun p => (hbij p).injective) = K' → ∀ hd', SkeinModule.threadBeside o A
        (Chebyshev.C ℂ (N : ℤ)) L' K' hd' = SkeinModule.map ℂ A hf hfi hfo
          (SkeinModule.threadBeside o' A (Chebyshev.C ℂ (N : ℤ)) L₂ K₂ hd₂) := by
    rintro _ _ rfl rfl hd'
    exact SkeinModule.threadBeside_map _ L₂ K₂ hd₂ hf hfi hfo hd'
  let Hm : C(ℝ × ℝ, X) := ⟨fun p => h (m p.1 (K.curve ⟨0, by omega⟩ p.2)),
    hh.comp (show Continuous ((fun q : ℝ × M => m q.1 q.2) ∘
      fun p : ℝ × ℝ => (p.1, K.curve ⟨0, by omega⟩ p.2)) from hm.continuous.comp
    (continuous_fst.prodMk ((K.contMDiff_curve _).continuous.comp continuous_snd)))⟩
  have hrep : LoopRepresents (h ∘ K₁.curve ⟨0, show 0 < K.numComponents by omega⟩) g :=
    LoopRepresents.of_homotopy (H := Hm)
      (fun s t => congrArg (fun x => h (m s x)) (K.periodic_curve _ t)) (by
      show LoopRepresents (fun t => h (m 0 (K.curve _ t))) g
      rw [hm0]
      exact hg)
  have hcurve : ∀ (U : FramedLink I M), K₂.map hf hfi (fun p => (hbij p).injective) = U →
      ∀ hU : 0 < U.numComponents, U.curve ⟨0, hU⟩ = f ∘ K₂.curve ⟨0, by omega⟩ := by
    rintro _ rfl hU
    rfl
  have h₂ := hφ L₂ K₂ hd₂ hn g (by
    rw [Function.comp_assoc, ← hcurve K₁ hK₂ (show 0 < K.numComponents by omega)]
    exact hrep)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hmap L₁ K₁ hL₂ hK₂ (hd₁ 1),
    SkeinModule.map_mk] at h₂
  rw [hT, h₂]
  exact congrArg (fun v => -χ g * φ v) ((congrArg (SkeinModule.mk o ℂ A) hL₂).trans
    (SkeinModule.mk_eq_mk_of_isIsotopic hLiso).symm)

/-- A functional has a shadow along a map when its restriction to the complement of finitely
many points has it along the composite. -/
theorem HasShadowAlong.of_comp_map {X : Type*} [TopologicalSpace X] {z₀ : X} {h : M → X}
    (hh : Continuous h) (hE : finrank ℝ E = 3) (hf : ContMDiff J I ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving o' o f) {P : Set M} (hP : P.Finite) (hfP : range f = Pᶜ)
    {χ : FundamentalGroup X z₀ → ℂ} {φ : SkeinModule o ℂ A →ₗ[ℂ] ℂ}
    (hφ : HasShadowAlong (h ∘ f) N χ (φ.comp (SkeinModule.map ℂ A hf hfi hfo))) :
    HasShadowAlong h N χ φ :=
  hφ.of_comp_map_of_avoiding hh hf hfi hfo fun U => by
    obtain ⟨m, hm, hmi, hmd, hm0, -, hmP⟩ := exists_family_avoiding hE o hP U
    exact ⟨m, hm, hmi, hmd, hm0, hfP ▸ subset_compl_iff_disjoint_left.2 hmP⟩

variable [PathConnectedSpace W]

/-- A functional has a shadow when its restriction to the complement of finitely many points has
the restricted one. -/
theorem HasShadow.of_comp_map (hE : finrank ℝ E = 3) (hf : ContMDiff J I ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving o' o f) (hy : f y₀ = x₀) {P : Set M} (hP : P.Finite)
    (hfP : range f = Pᶜ) {χ : FundamentalGroup M x₀ → ℂ}
    (hχ : ∀ g g', IsConj g g' → χ g = χ g') {φ : SkeinModule o ℂ A →ₗ[ℂ] ℂ}
    (h : HasShadow N (χ ∘ FundamentalGroup.mapOfEq ⟨f, hf.continuous⟩ hy)
      (φ.comp (SkeinModule.map ℂ A hf hfi hfo))) :
    HasShadow N χ φ :=
  HasShadowAlong.of_comp_map continuous_id hE hf hfi hfo hP hfP fun L K hd hK g hg => by
    obtain ⟨g₂, hg₂⟩ := exists_loopRepresents ⟨_, (K.contMDiff_curve ⟨0, by omega⟩).continuous⟩
      (K.periodic_curve _) y₀
    rw [h L K hd hK g₂ hg₂, Function.comp_apply,
      hχ _ _ ((hg₂.mapOfEq ⟨f, hf.continuous⟩ hy).isConj hg)]

/-- A character is in the support when its restriction to the complement of finitely many points
is in that of the complement and the two skein modules agree. -/
theorem mem_shadowSupport_of_comp_map (hE : finrank ℝ E = 3) (hf : ContMDiff J I ∞ f)
    (hfi : Injective f) (hfo : IsOrientationPreserving o' o f) (hy : f y₀ = x₀) {P : Set M}
    (hP : P.Finite) (hfP : range f = Pᶜ) (hbij : Bijective (SkeinModule.map ℂ A hf hfi hfo))
    {χ : FundamentalGroup M x₀ → ℂ}
    (hχ : χ ∈ CharacterVariety.characterVariety (FundamentalGroup M x₀))
    (h : χ ∘ FundamentalGroup.mapOfEq ⟨f, hf.continuous⟩ hy ∈ shadowSupport o' A y₀ N) :
    χ ∈ shadowSupport o A x₀ N := by
  obtain ⟨-, φ, hne, hφ⟩ := h
  let e := LinearEquiv.ofBijective (SkeinModule.map ℂ A hf hfi hfo) hbij
  refine ⟨hχ, φ.comp e.symm.toLinearMap, fun h0 => hne (LinearMap.ext fun u => ?_),
    HasShadow.of_comp_map hE hf hfi hfo hy hP hfP ?_ ?_⟩
  · simpa [e] using LinearMap.congr_fun h0 (e u)
  · obtain ⟨ρ, rfl⟩ := hχ
    intro g g' hg
    obtain ⟨c, rfl⟩ := isConj_iff.1 hg
    simp only [CharacterVariety.character, map_mul]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
      one_mul]
  · rwa [show (φ.comp e.symm.toLinearMap).comp (SkeinModule.map ℂ A hf hfi hfo) = φ from
      LinearMap.ext fun u => congrArg φ (e.symm_apply_apply u)]

end Skein

namespace SkeinModule

/-- A diffeomorphism induces a bijection of skein modules. -/
theorem bijective_map_of_surjective {R : Type*} [CommRing R] {A : Rˣ} (hf : ContMDiff J I ∞ f)
    (hfi : Injective f) (hfo : IsOrientationPreserving o' o f) (hs : Surjective f) :
    Bijective (map R A hf hfi hfo) := by
  have hbij : ∀ p, Bijective (mfderiv J I f p) := fun p => (hfo p).bijective
  rcases isEmpty_or_nonempty W with hW | hW
  · have : IsEmpty M := ⟨fun x => hW.false (hs x).choose⟩
    have h₀ : ∀ (L L' : FramedLink J W), L = L' := by
      rintro ⟨n, b, hb⟩ ⟨n', b', hb'⟩
      obtain rfl : n = 0 := by
        by_contra h
        exact hW.false (b ⟨0, Nat.pos_of_ne_zero h⟩ 0).proj
      obtain rfl : n' = 0 := by
        by_contra h
        exact hW.false (b' ⟨0, Nat.pos_of_ne_zero h⟩ 0).proj
      simp only [FramedLink.mk.injEq, true_and]
      exact heq_of_eq (funext finZeroElim)
    have h₁ : ∀ (L L' : FramedLink I M), L = L' := by
      rintro ⟨n, b, hb⟩ ⟨n', b', hb'⟩
      obtain rfl : n = 0 := by
        by_contra h
        exact IsEmpty.false (b ⟨0, Nat.pos_of_ne_zero h⟩ 0).proj
      obtain rfl : n' = 0 := by
        by_contra h
        exact IsEmpty.false (b' ⟨0, Nat.pos_of_ne_zero h⟩ 0).proj
      simp only [FramedLink.mk.injEq, true_and]
      exact heq_of_eq (funext finZeroElim)
    let back : SkeinModule o R A →ₗ[R] SkeinModule o' R A :=
      map R A (f := (isEmptyElim : M → W)) (fun x => isEmptyElim x) (fun x => isEmptyElim x)
        (fun x => isEmptyElim x)
    refine ⟨LeftInverse.injective (g := back) fun u => LinearMap.congr_fun
      (hom_ext (g := back.comp (map R A hf hfi hfo)) (h := LinearMap.id) fun L => ?_) u,
      RightInverse.surjective (g := back) fun u => LinearMap.congr_fun
      (hom_ext (g := (map R A hf hfi hfo).comp back) (h := LinearMap.id) fun L => ?_) u⟩
    all_goals (rw [LinearMap.comp_apply]; erw [map_mk, map_mk]; rw [LinearMap.id_apply])
    exacts [congrArg _ (h₀ _ _), congrArg _ (h₁ _ _)]
  · have hr : range f = univ := hs.range_eq
    have hg : ContMDiff I J ∞ (invFun f) := by
      have := (isOpen_range_and_contMDiffOn_invFun hf hfi hbij).2
      rwa [hr, contMDiffOn_univ] at this
    have hfg : ∀ y, f (invFun f y) = y := rightInverse_invFun hs
    have hgo : IsOrientationPreserving o o' (invFun f) :=
      IsOrientationPreserving.of_inverse hfo hf hg hfg
    refine ⟨LeftInverse.injective (g := map R A hg (LeftInverse.injective hfg) hgo) fun u => ?_,
      RightInverse.surjective (g := map R A hg (LeftInverse.injective hfg) hgo) fun u => ?_⟩
    · rw [map_map_apply (k := id) (funext fun y => (leftInverse_invFun hfi y).symm :
        id = invFun f ∘ f) hf hfi hfo hg (LeftInverse.injective hfg) hgo contMDiff_id injective_id
        (isOrientationPreserving_id o')]
      refine LinearMap.congr_fun (hom_ext (h := LinearMap.id) fun L => ?_) u
      rw [map_mk]
      exact mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
        (by rw [FramedLink.support_map, tangentMap_id, image_id]))
    · rw [map_map_apply (k := id) (funext fun y => (hfg y).symm : id = f ∘ invFun f) hg
        (LeftInverse.injective hfg) hgo hf hfi hfo contMDiff_id injective_id
        (isOrientationPreserving_id o)]
      refine LinearMap.congr_fun (hom_ext (h := LinearMap.id) fun L => ?_) u
      rw [map_mk]
      exact mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
        (by rw [FramedLink.support_map, tangentMap_id, image_id]))

/-- The complement of finitely many points of a three-manifold has the same skein module. -/
theorem bijective_map_of_range_eq_compl_finite {R : Type*} [CommRing R] {A : Rˣ}
    (hE : finrank ℝ E = 3) (hf : ContMDiff J I ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving o' o f) {P : Set M} (hP : P.Finite) (hfP : range f = Pᶜ) :
    Bijective (map R A hf hfi hfo) := by
  induction hn : P.ncard generalizing M with
  | zero =>
    obtain rfl := (Set.ncard_eq_zero hP).1 hn
    exact bijective_map_of_surjective hf hfi hfo fun x => hfP.ge (notMem_empty x)
  | succ n ih =>
    obtain ⟨x, Q, hx, rfl, hQ⟩ := (Set.ncard_eq_succ hP).1 hn
    rw [Set.finite_insert] at hP
    let U : TopologicalSpace.Opens M := ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩
    have hfU : ∀ w, f w ∈ U := fun w h => hfP.le ⟨w, rfl⟩ (Or.inl h)
    let j : W → U := fun w => ⟨f w, hfU w⟩
    have hjs : ContMDiff J I ∞ j := (ContMDiff.subtypeVal_comp_iff U _).1 hf
    have hUo := o.isOrientationPreserving_restrict U
    have hjo : IsOrientationPreserving o' (o.restrict U) j := fun w =>
      PreservesOrientationAt.of_comp_left (hUo (j w)) (hfo w)
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hjs.mdifferentiableAt (by simp))
    have hjr : range j = (Subtype.val ⁻¹' Q)ᶜ := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨w, hw⟩ hyP
        exact hfP.le ⟨w, congrArg Subtype.val hw⟩ (Or.inr hyP)
      · intro hyP
        obtain ⟨w, hw⟩ := hfP.ge (show y ∈ (insert x Q)ᶜ from fun h => h.elim hy hyP)
        exact ⟨w, Subtype.ext hw⟩
    have h₁ := ih (M := U) (o := o.restrict U) (f := j) hjs (fun a b e => hfi
      (congrArg Subtype.val e)) hjo (hP.preimage Subtype.val_injective.injOn) hjr (by
        exact (Set.ncard_preimage_of_injective_subset_range Subtype.val_injective fun y hy =>
          ⟨⟨y, fun (h : y = x) => hx (h ▸ hy)⟩, rfl⟩).trans hQ)
    have h₂ := bijective_map_of_range_eq_compl_singleton (R := R) (A := A) (o := o.restrict U)
      (o' := o) (x := x) hE (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hUo
      (Subtype.range_coe)
    have := h₂.comp h₁
    convert this using 1
    funext u
    exact (map_map_apply rfl hjs _ hjo _ _ hUo hf hfi hfo u).symm

end SkeinModule

end Canon
