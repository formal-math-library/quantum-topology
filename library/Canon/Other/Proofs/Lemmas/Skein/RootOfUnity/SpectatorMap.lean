import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.TubePairing
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.CompactPiece
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPieceLift
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.Skein.Threading.ColouredSupport
import Canon.Other.Proofs.Lemmas.Skein.Threading.Spectator
import Canon.Other.Proofs.Lemmas.Skein.Tubular.CopiesOfCopies
import Mathlib.Topology.Separation.Basic

/-!
# Skeins beside a coloured link

For an open set that misses a framed link `K` and colours of the components of `K`, putting `K`
threaded with its colours beside a link of the open set is a linear map of skein modules. A
threaded skein of the open set goes to the threaded skein of the union.

## Main results

* `Canon.Skein.spectatorMap`
* `Canon.Skein.spectatorMap_threadEach`
* `Canon.Skein.spectatorMap_one`
* `Canon.Skein.exists_spectatorMap_eq_update`
-/

noncomputable section

open Set Function Metric Polynomial
open scoped Manifold ContDiff

namespace Canon

open SkeinModule (threadEach threadEach_X threadEach_map threadEach_union_map
  threadEach_eq_of_family threadEach_eq_of_support_eq mk_kauffmanTriple mk_trivialCircleExtension
  union₂ hom_ext)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace Skein

variable {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}
  {U W : TopologicalSpace.Opens M} {K : FramedLink I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A compact part of an open set that misses a link lies in an open part whose closure misses
the link. -/
lemma exists_opens_subset_closure_disjoint (hU : Disjoint (U : Set M) K.image) {C : Set M}
    (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ W : TopologicalSpace.Opens M, C ⊆ W ∧ W ≤ U ∧ Disjoint K.image (closure (W : Set M)) := by
  obtain ⟨u, v, hu, hv, hCu, hKv, huv⟩ :=
    SeparatedNhds.of_isCompact_isCompact hC K.isCompact_image (hU.mono_left hCU)
  refine ⟨⟨u ∩ U, hu.inter U.isOpen⟩, subset_inter hCu hCU, fun x hx => hx.2, ?_⟩
  exact ((huv.closure_left hv).mono_left (closure_mono inter_subset_left)).mono_right hKv |>.symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- A link of an open set that misses `K` is disjoint from `K` in the manifold. -/
lemma disjoint_image_val (hU : Disjoint (U : Set M) K.image) (L : FramedLink I U) {hinj himm} :
    Disjoint (L.map (contMDiff_subtype_val (n := ∞)) hinj himm).image K.image := by
  rw [FramedLink.image_map]
  exact hU.mono_left (by rintro _ ⟨x, -, rfl⟩; exact x.2)

variable (o A) in
/-- The skein of a link of the open set beside the coloured link. -/
def spectatorSkein (hU : Disjoint (U : Set M) K.image) (P : Fin K.numComponents → R[X])
    (L : FramedLink I U) : SkeinModule o R A :=
  threadEach o A ((L.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
      (o.isOrientationPreserving_restrict U).injective_mfderiv).union K (disjoint_image_val hU L))
    (Fin.append (fun _ => X) P)

/-- Inside an open part whose closure misses `K`, the threaded skein of a link beside `K` is a
linear function of its threaded skein. -/
theorem exists_linearMap_spectator (P : Fin K.numComponents → R[X])
    (hW : Disjoint K.image (closure (W : Set M))) :
    ∃ Ψ : SkeinModule (o.restrict W) R A →ₗ[R] SkeinModule o R A,
      ∀ (L : FramedLink I W) (Q : Fin L.numComponents → R[X]) hinj himm
        (hd : Disjoint (L.map (contMDiff_subtype_val (n := ∞)) hinj himm).image K.image),
        Ψ (threadEach (o.restrict W) A L Q) = threadEach o A
          ((L.map (contMDiff_subtype_val (n := ∞)) hinj himm).union K hd) (Fin.append Q P) := by
  let V : TopologicalSpace.Opens M := ⟨(closure (W : Set M))ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨K₀, hK₀⟩ := K.exists_map_subtypeVal_eq V fun p hp => hW.notMem_of_mem_left hp
  have hVo := o.isOrientationPreserving_restrict V
  have hWV : Disjoint (range (Subtype.val : W → M)) (range (Subtype.val : V → M)) :=
    disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ => y.2 (subset_closure (hy ▸ hx ▸ x.2))
  obtain rfl := (hK₀ Subtype.val_injective hVo.injective_mfderiv).symm
  exact ⟨(union₂ R A contMDiff_subtype_val Subtype.val_injective
    (o.isOrientationPreserving_restrict W) contMDiff_subtype_val Subtype.val_injective hVo
    hWV).flip (threadEach (o.restrict V) A K₀ P), fun L Q _ _ hd =>
      (threadEach_union_map L K₀ Q P contMDiff_subtype_val Subtype.val_injective
        (o.isOrientationPreserving_restrict W) contMDiff_subtype_val Subtype.val_injective hVo
        hWV hd).symm⟩

/-- The skein beside `K` is unchanged by an isotopy in the open set. -/
lemma spectatorSkein_eq_of_isotopyStep (hU : Disjoint (U : Set M) K.image)
    (P : Fin K.numComponents → R[X]) {L L' : FramedLink I U} (h : L.IsotopyStep L') :
    spectatorSkein o A hU P L = spectatorSkein o A hU P L' := by
  obtain ⟨e, r, Φ, hΦ, hb, h0, h1⟩ := h
  have hfam := FramedLink.IsSmoothFamily.append
    (show FramedLink.IsSmoothFamily fun i p => tangentMap I I (Subtype.val : U → M) (Φ i p) from
      ⟨fun i => ((contMDiff_subtype_val (n := ∞)).contMDiff_tangentMap (by simp)).comp (hΦ i),
        fun s => (hb s).map contMDiff_subtype_val Subtype.val_injective
          (o.isOrientationPreserving_restrict U).injective_mfderiv⟩)
    (FramedLink.isSmoothFamily_const K) fun s => hU.mono_left fun x hx => by
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
      exact (Φ i (s, t)).proj.2
  let e' : Fin (L.numComponents + K.numComponents) ≃ Fin (L'.numComponents + K.numComponents) :=
    finSumFinEquiv.symm.trans ((e.sumCongr (Equiv.refl _)).trans finSumFinEquiv)
  have hUo := (o.isOrientationPreserving_restrict U).injective_mfderiv
  let Φ' : Fin L.numComponents → ℝ × ℝ → TangentBundle I M := fun i p =>
    tangentMap I I (Subtype.val : U → M) (Φ i p)
  let B : Fin L.numComponents → ℝ → TangentBundle I M := fun i t =>
    tangentMap I I (Subtype.val : U → M) (L.band i t)
  let B' : Fin L'.numComponents → ℝ → TangentBundle I M := fun i t =>
    tangentMap I I (Subtype.val : U → M) (L'.band i t)
  have e0 : ∀ i t, Fin.append Φ' (fun j (p : ℝ × ℝ) => K.band j p.2) i (0, t) =
      Fin.append B K.band i t := fun i t => by
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left, Φ', B, h0]
    | right i => simp only [Fin.append_right]
  have e1 : ∀ i t, Fin.append Φ' (fun j (p : ℝ × ℝ) => K.band j p.2) i (1, t) =
      Fin.append B' K.band (e' i) (if Fin.append r (fun _ => false) i then -t else t) :=
    fun i t => by
      induction i using Fin.addCases with
      | left i =>
        rw [show e' (Fin.castAdd _ i) = Fin.castAdd _ (e i) by simp [e']]
        simp only [Fin.append_left, Φ', B', h1]
      | right i =>
        rw [show e' (Fin.natAdd _ i) = Fin.natAdd _ i by simp [e']]
        simp [Fin.append_right]
  have eP : ∀ i, Fin.append (fun _ : Fin L.numComponents => (X : R[X])) P i =
      Fin.append (fun _ : Fin L'.numComponents => (X : R[X])) P (e' i) := fun i => by
    induction i using Fin.addCases with
    | left i => simp [e', Fin.append_left]
    | right i => simp [e', Fin.append_right]
  exact (congrArg (threadEach o A _) (funext eP)).trans (threadEach_eq_of_family
    (K := (L.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hUo).union K
      (disjoint_image_val hU L))
    (K' := (L'.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hUo).union K
      (disjoint_image_val hU L'))
    e' (Fin.append r fun _ => false) hfam.1 hfam.2 e0 e1 (Fin.append (fun _ => X) P))

variable [Nontrivial R]

/-- Inside the smaller open part the skein beside `K` is a linear function of the class. -/
lemma exists_linearMap_spectatorSkein (hU : Disjoint (U : Set M) K.image)
    (P : Fin K.numComponents → R[X]) (hW : Disjoint K.image (closure (W : Set M))) :
    ∃ Ψ : SkeinModule (o.restrict W) R A →ₗ[R] SkeinModule o R A,
      (∀ (L : FramedLink I W) (Q : Fin L.numComponents → R[X]) hinj himm
        (hd : Disjoint (L.map (contMDiff_subtype_val (n := ∞)) hinj himm).image K.image),
        Ψ (threadEach (o.restrict W) A L Q) = threadEach o A
          ((L.map (contMDiff_subtype_val (n := ∞)) hinj himm).union K hd) (Fin.append Q P)) ∧
      ∀ (L : FramedLink I W) (L' : FramedLink I U) hinj himm hinj' himm',
        L.map (contMDiff_subtype_val (n := ∞)) hinj himm =
            L'.map (contMDiff_subtype_val (n := ∞)) hinj' himm' →
          Ψ (SkeinModule.mk _ R A L) = spectatorSkein o A hU P L' := by
  obtain ⟨Ψ, hΨ⟩ := exists_linearMap_spectator (o := o) (A := A) P hW
  refine ⟨Ψ, hΨ, fun L L' hinj himm hinj' himm' e => ?_⟩
  have hd : Disjoint (L.map (contMDiff_subtype_val (n := ∞)) hinj himm).image K.image :=
    e ▸ disjoint_image_val hU L'
  rw [← threadEach_X (o := o.restrict W) (A := A) L, hΨ L _ hinj himm hd]
  refine threadEach_eq_of_support_eq ?_ _ _ fun i j t hij => ?_
  · rw [FramedLink.support_union, FramedLink.support_union, e]
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simp only [Fin.append_left]; exact (Fin.append_left (fun _ => (X : R[X])) P i)
      | right j =>
        refine absurd ?_ (hd.notMem_of_mem_left (FramedLink.mem_image.2 ⟨i, 0, rfl⟩))
        refine FramedLink.mem_image.2 ⟨j, t, ?_⟩
        simpa [FramedLink.curve, FramedLink.union] using hij.symm
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        refine absurd ?_ ((disjoint_image_val hU L').notMem_of_mem_left
          (FramedLink.mem_image.2 ⟨j, t, rfl⟩))
        refine FramedLink.mem_image.2 ⟨i, 0, ?_⟩
        simpa [FramedLink.curve, FramedLink.union] using hij
      | right j =>
        simp only [FramedLink.curve, FramedLink.union, Fin.append_right] at hij
        exact (Fin.append_right _ _ i).trans ((congrArg P
          (K.isFramedLinkBand.injective i j 0 t hij).1).trans (Fin.append_right _ _ j).symm)

omit [I.Boundaryless] in
/-- Kauffman triples and trivial circles of the open set are read in a smaller open part whose
closure misses `K`. -/
lemma exists_lift_local_model (hU : Disjoint (U : Set M) K.image)
    {φ : EuclideanSpace ℝ (Fin 3) → U} (hφ : IsPositiveEmbedding (o.restrict U) φ)
    {n : ℕ} (L : Fin n → FramedLink I U) :
    ∃ (W : TopologicalSpace.Opens M) (g : EuclideanSpace ℝ (Fin 3) → W)
      (L₀ : Fin n → FramedLink I W), Disjoint K.image (closure (W : Set M)) ∧
      IsPositiveEmbedding (o.restrict W) g ∧
      (∀ k, ∀ hinj himm hinj' himm', (L₀ k).map (contMDiff_subtype_val (n := ∞)) hinj himm =
        (L k).map (contMDiff_subtype_val (n := ∞)) hinj' himm') ∧
      ∀ k (C : Set (TangentBundle I U)) (S : Set (EuclideanSpace ℝ (Fin 3))),
        AgreesWith φ C S (L k) → AgreesWith g (tangentMap I I (Subtype.val : W → M) ⁻¹'
          (tangentMap I I (Subtype.val : U → M) '' C)) S (L₀ k) := by
  obtain ⟨ψ, hψ, hbox, hloc, hball⟩ := hφ.exists_range_subset_closedBall
  have hUo := o.isOrientationPreserving_restrict U
  set C₀ : Set M := Subtype.val '' (φ '' closedBall 0 6) ∪
    ⋃ k, Subtype.val '' (L k).image with hC₀
  obtain ⟨W, hCW, -, hWK⟩ := exists_opens_subset_closure_disjoint hU (C := C₀)
    ((((isCompact_closedBall _ _).image hφ.1.continuous).image continuous_subtype_val).union
      (isCompact_iUnion fun k => (L k).isCompact_image.image continuous_subtype_val))
    (union_subset (by rintro _ ⟨x, -, rfl⟩; exact x.2)
      (iUnion_subset fun k => by rintro _ ⟨x, -, rfl⟩; exact x.2))
  have hWo := o.isOrientationPreserving_restrict W
  have hr : ∀ p, (ψ p : M) ∈ W := fun p => hCW (.inl ⟨_, hball (mem_range_self p), rfl⟩)
  let g : EuclideanSpace ℝ (Fin 3) → W := fun p => ⟨ψ p, hr p⟩
  have hψM : ContMDiff (𝓡 3) I ∞ fun p => (ψ p : M) := contMDiff_subtype_val.comp hψ.2.1
  have hgs : ContMDiff (𝓡 3) I ∞ g := (ContMDiff.subtypeVal_comp_iff _ g).1 hψM
  have hg : IsPositiveEmbedding (o.restrict W) g :=
    IsPositiveEmbedding.of_comp (show IsPositiveEmbedding o (Subtype.val ∘ g) from
      hψ.comp contMDiff_subtype_val Subtype.val_injective hUo) hgs contMDiff_subtype_val
      Subtype.val_injective hWo
  have hk : ∀ k, ((L k).map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
      hUo.injective_mfderiv).image ⊆ W := fun k => by
    rw [FramedLink.image_map]
    exact (subset_union_of_subset_right (subset_iUnion_of_subset k subset_rfl) _).trans hCW
  choose L₀ hL₀ using fun k => ((L k).map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
    hUo.injective_mfderiv).exists_map_subtypeVal_eq W (hk k)
  refine ⟨W, g, L₀, hWK, hg, fun k hinj himm _ _ => hL₀ k hinj himm, fun k C S h => ?_⟩
  have hψagree : AgreesWith ψ C S (L k) := ⟨by rw [hbox]; exact h.1, by rw [hloc]; exact h.2⟩
  have hM := hψagree.map_union hψ.2.1 (contMDiff_subtype_val (n := ∞) (I := I))
    Subtype.val_injective
    (C := ∅) (by simp) (L' := (L k).map contMDiff_subtype_val Subtype.val_injective
      hUo.injective_mfderiv) (by rw [FramedLink.support_map, union_empty])
  rw [union_empty] at hM
  exact AgreesWith.of_map (f := (Subtype.val : W → M)) (by exact hM) hgs contMDiff_subtype_val
    Subtype.val_injective hWo.injective_mfderiv
    (by rw [← hL₀ k Subtype.val_injective hWo.injective_mfderiv, FramedLink.support_map])

variable (o A) in
/-- The linear map that puts the coloured link `K` beside a skein of an open set missing it. -/
def spectatorMap (hU : Disjoint (U : Set M) K.image) (P : Fin K.numComponents → R[X]) :
    SkeinModule (o.restrict U) R A →ₗ[R] SkeinModule o R A :=
  SkeinModule.lift (spectatorSkein o A hU P)
    (fun _ _ h => spectatorSkein_eq_of_isotopyStep hU P h)
    (fun L LA LB ⟨φ, C, hφ, hL, hA, hB⟩ => by
      obtain ⟨W, g, L₀, hWK, hg, hmap, hag⟩ :=
        exists_lift_local_model hU hφ ![L, LA, LB]
      obtain ⟨Ψ, -, hΨ⟩ := exists_linearMap_spectatorSkein (o := o) (A := A) hU P hWK
      have hWo := (o.isOrientationPreserving_restrict W).injective_mfderiv
      have hUo := (o.isOrientationPreserving_restrict U).injective_mfderiv
      have key := fun k => hΨ (L₀ k) (![L, LA, LB] k) Subtype.val_injective hWo
        Subtype.val_injective hUo (hmap k _ _ _ _)
      have ht := congrArg Ψ (mk_kauffmanTriple (R := R) (A := A)
        ⟨g, _, hg, hag 0 C _ hL, hag 1 C _ hA, hag 2 C _ hB⟩)
      rwa [map_add, map_smul, map_smul, key, key, key] at ht)
    fun L L' ⟨φ, hφ, h⟩ => by
      obtain ⟨W, g, L₀, hWK, hg, hmap, hag⟩ := exists_lift_local_model hU hφ ![L, L']
      obtain ⟨Ψ, -, hΨ⟩ := exists_linearMap_spectatorSkein (o := o) (A := A) hU P hWK
      have hWo := (o.isOrientationPreserving_restrict W).injective_mfderiv
      have hUo := (o.isOrientationPreserving_restrict U).injective_mfderiv
      have key := fun k => hΨ (L₀ k) (![L, L'] k) Subtype.val_injective hWo
        Subtype.val_injective hUo (hmap k _ _ _ _)
      have hC : tangentMap I I (Subtype.val : W → M) ⁻¹'
          (tangentMap I I (Subtype.val : U → M) '' L.support) = (L₀ 0).support := by
        rw [← FramedLink.support_map L contMDiff_subtype_val Subtype.val_injective hUo,
          show L = ![L, L'] 0 from rfl, ← hmap 0 Subtype.val_injective hWo, FramedLink.support_map,
          preimage_image_eq _ (injective_tangentMap Subtype.val_injective hWo)]
      have hU' := hag 1 _ _ h
      rw [hC] at hU'
      have ht := congrArg Ψ (mk_trivialCircleExtension (R := R) (A := A)
        (L := L₀ 0) (L' := L₀ 1) ⟨g, hg, hU'⟩)
      rwa [map_smul, key, key] at ht

/-- The map on the class of a link. -/
theorem spectatorMap_mk (hU : Disjoint (U : Set M) K.image) (P : Fin K.numComponents → R[X])
    (L : FramedLink I U) :
    spectatorMap o A hU P (SkeinModule.mk _ R A L) = spectatorSkein o A hU P L :=
  SkeinModule.lift_mk ..

/-- A threaded skein of the open set goes to the threaded skein of the union with `K`. -/
theorem spectatorMap_threadEach (hU : Disjoint (U : Set M) K.image)
    (P : Fin K.numComponents → R[X]) (L : FramedLink I U) (Q : Fin L.numComponents → R[X]) :
    spectatorMap o A hU P (threadEach (o.restrict U) A L Q) = threadEach o A
      ((L.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
        (o.isOrientationPreserving_restrict U).injective_mfderiv).union K (disjoint_image_val hU L))
      (Fin.append Q P) := by
  have hUo := (o.isOrientationPreserving_restrict U).injective_mfderiv
  obtain ⟨W, hLW, hWU, hWK⟩ := exists_opens_subset_closure_disjoint hU
    (L.isCompact_image.image continuous_subtype_val) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_linearMap_spectatorSkein (o := o) (A := A) hU P hWK
  obtain ⟨L₀, hL₀⟩ := (L.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
    hUo).exists_map_subtypeVal_eq W (by rwa [FramedLink.image_map])
  let j : W → U := fun x => ⟨x, hWU x.2⟩
  have hjs : ContMDiff I I ∞ j :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_subtype_val
  have hji : Injective j := fun a b e => Subtype.ext (congrArg Subtype.val e :)
  have hjo : IsOrientationPreserving (o.restrict W) (o.restrict U) j :=
    IsOrientationPreserving.codRestrict (fun x => contMDiff_subtype_val.contMDiffAt)
      (o.isOrientationPreserving_restrict W) _ _
  have hcomp : (L₀.map hjs hji hjo.injective_mfderiv).map (contMDiff_subtype_val (n := ∞))
      Subtype.val_injective hUo = L₀.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
        (o.isOrientationPreserving_restrict W).injective_mfderiv := by
    simp only [FramedLink.map]
    congr 1
    funext i t
    exact (tangentMap_comp_at _ (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (hjs.mdifferentiableAt (by simp))).symm
  have hL : L₀.map hjs hji hjo.injective_mfderiv = L := by
    have h := hcomp.trans (hL₀ Subtype.val_injective
      (o.isOrientationPreserving_restrict W).injective_mfderiv)
    obtain ⟨n, b, hb⟩ := L
    simp only [FramedLink.map, FramedLink.mk.injEq] at h ⊢
    obtain ⟨rfl, h⟩ := h
    refine ⟨rfl, heq_of_eq (funext fun i => funext fun t => ?_)⟩
    exact injective_tangentMap Subtype.val_injective hUo (congrFun (congrFun (eq_of_heq h) i) t)
  have heq : (spectatorMap o A hU P).comp (SkeinModule.map R A hjs hji hjo) = Ψ :=
    hom_ext fun L₁ => by
      rw [LinearMap.comp_apply, SkeinModule.map_mk, spectatorMap_mk]
      refine (hΨ' L₁ _ Subtype.val_injective
        (o.isOrientationPreserving_restrict W).injective_mfderiv Subtype.val_injective hUo ?_).symm
      simp only [FramedLink.map]
      congr 1
      funext i t
      exact tangentMap_comp_at _ (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
        (hjs.mdifferentiableAt (by simp))
  subst hL
  rw [threadEach_map (o' := o.restrict U) L₀ Q hjs hji hjo, ← LinearMap.comp_apply, heq]
  refine (hΨ L₀ Q Subtype.val_injective
    (o.isOrientationPreserving_restrict W).injective_mfderiv ?_).trans ?_
  · rw [← hcomp]
    exact disjoint_image_val hU _
  · refine threadEach_eq_of_support_eq ?_ _ _ fun i k t e => ?_
    · rw [FramedLink.support_union, FramedLink.support_union, hcomp]
    · show Fin.append Q P i = Fin.append Q P k
      rw [show i = k from ((FramedLink.isFramedLinkBand _).injective k i t 0 ?_).1.symm]
      refine (e.symm.trans ?_)
      induction i using Fin.addCases with
      | left i =>
        exact (congrArg Bundle.TotalSpace.proj (congrFun (Fin.append_left _ K.band i) 0)).trans
          (congrArg Bundle.TotalSpace.proj (congrFun (Fin.append_left
            ((L₀.map hjs hji hjo.injective_mfderiv).map (contMDiff_subtype_val (n := ∞))
              Subtype.val_injective hUo).band K.band i) 0)).symm
      | right i =>
        exact (congrArg Bundle.TotalSpace.proj (congrFun (Fin.append_right _ K.band i) 0)).trans
          (congrArg Bundle.TotalSpace.proj (congrFun (Fin.append_right
            ((L₀.map hjs hji hjo.injective_mfderiv).map (contMDiff_subtype_val (n := ∞))
              Subtype.val_injective hUo).band K.band i) 0)).symm

/-- The colour one erases the spectators. -/
theorem spectatorMap_one (hU : Disjoint (U : Set M) K.image) :
    spectatorMap o A hU (fun _ => 1) = SkeinModule.map R A (contMDiff_subtype_val (n := ∞))
      Subtype.val_injective (o.isOrientationPreserving_restrict U) := by
  refine hom_ext fun L => ?_
  rw [spectatorMap_mk, SkeinModule.map_mk, spectatorSkein]
  suffices ∀ (L₁ : FramedLink I M) (hd : Disjoint L₁.image K.image),
      threadEach o A (L₁.union K hd) (Fin.append (fun _ => (X : R[X])) fun _ => 1) =
        SkeinModule.mk o R A L₁ from this _ _
  intro L₁ hd
  let U₁ : TopologicalSpace.Opens M := ⟨K.imageᶜ, K.isCompact_image.isClosed.isOpen_compl⟩
  obtain ⟨W, hLW, -, hWK⟩ := exists_opens_subset_closure_disjoint (U := U₁) disjoint_compl_left
    L₁.isCompact_image fun x hx => hd.notMem_of_mem_left hx
  let V : TopologicalSpace.Opens M := ⟨(closure (W : Set M))ᶜ, isClosed_closure.isOpen_compl⟩
  have hWo := o.isOrientationPreserving_restrict W
  have hVo := o.isOrientationPreserving_restrict V
  obtain ⟨L₀, hL₀⟩ := L₁.exists_map_subtypeVal_eq W hLW
  obtain ⟨K₀, hK₀⟩ := K.exists_map_subtypeVal_eq V fun p hp => hWK.notMem_of_mem_left hp
  have hWV : Disjoint (range (Subtype.val : W → M)) (range (Subtype.val : V → M)) :=
    disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ => y.2 (subset_closure (hy ▸ hx ▸ x.2))
  obtain rfl := (hL₀ Subtype.val_injective hWo.injective_mfderiv).symm
  obtain rfl := (hK₀ Subtype.val_injective hVo.injective_mfderiv).symm
  refine (threadEach_union_map L₀ K₀ (fun _ => (X : R[X])) (fun _ => 1) contMDiff_subtype_val
    Subtype.val_injective hWo contMDiff_subtype_val Subtype.val_injective hVo hWV hd).trans ?_
  have h1 : threadEach (o.restrict V) A K₀ (fun _ => 1) =
      SkeinModule.mk _ R A (K₀.parallel fun _ => 0) := by
    rw [show (fun _ : Fin K₀.numComponents => (1 : R[X])) = fun _ => X ^ 0 from
      funext fun _ => (pow_zero _).symm]
    exact SkeinModule.threadEach_X_pow (o := o.restrict V) (A := A) (R := R)
      (K₀.isParallelCopies_parallel fun _ => 0)
  rw [h1, threadEach_X, SkeinModule.union₂_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  obtain ⟨e, δ, -, -, -, f, -⟩ := K₀.isParallelCopies_parallel fun _ => 0
  have : IsEmpty (Fin (K₀.parallel fun _ => 0).numComponents) := ⟨fun x => (f x).2.elim0⟩
  rw [FramedLink.support_union]
  simp [FramedLink.support]
  exact fun i => isEmptyElim (α := Fin (K₀.parallel fun _ => 0).numComponents) i

/-- A component and the rest of a link: threading any colour on the component is putting it beside
the threaded rest. -/
theorem exists_spectatorMap_eq_update (L : FramedLink I M) (i : Fin L.numComponents) :
    ∃ (K : FramedLink I M) (U : TopologicalSpace.Opens M) (hU : Disjoint (U : Set M) K.image)
      (n : ℕ) (κ : Fin n → Fin L.numComponents) (band : Fin n → ℝ → TangentBundle I U)
      (hb : IsFramedLinkBand band),
      K.numComponents = 1 ∧ ∀ (P : Fin L.numComponents → R[X]) (Q : R[X]),
        spectatorMap o A hU (fun _ => Q)
            (threadEach (o.restrict U) A ⟨n, band, hb⟩ fun j => P (κ j)) =
          threadEach o A L (update P i Q) := by
  classical
  let K : FramedLink I M := ⟨1, fun _ => L.band i, ⟨fun _ => L.isFramedLinkBand.smooth i,
    fun _ => L.isFramedLinkBand.periodic i,
    fun a b s t h => ⟨Subsingleton.elim _ _, (L.isFramedLinkBand.injective i i s t h).2⟩,
    fun _ => L.isFramedLinkBand.independent i⟩⟩
  let U : TopologicalSpace.Opens M := ⟨K.imageᶜ, K.isCompact_image.isClosed.isOpen_compl⟩
  let κ := Fintype.equivFin {j : Fin L.numComponents // j ≠ i}
  let n := Fintype.card {j : Fin L.numComponents // j ≠ i}
  let Lr : FramedLink I M := ⟨n, fun j => L.band (κ.symm j),
    ⟨fun j => L.isFramedLinkBand.smooth _, fun j => L.isFramedLinkBand.periodic _,
      fun j j' s t h => ⟨κ.symm.injective (Subtype.ext (L.isFramedLinkBand.injective _ _ s t h).1),
        (L.isFramedLinkBand.injective _ _ s t h).2⟩,
      fun j => L.isFramedLinkBand.independent _⟩⟩
  obtain ⟨⟨n₀, b₀, hb₀⟩, hL₀⟩ := Lr.exists_map_subtypeVal_eq U fun p hp => by
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hp
    rintro hq
    obtain ⟨_, s, e⟩ := FramedLink.mem_image.1 hq
    exact (κ.symm j).2 (L.isFramedLinkBand.injective i _ s t e).1.symm
  have h := hL₀ Subtype.val_injective (o.isOrientationPreserving_restrict U).injective_mfderiv
  simp only [Lr, FramedLink.map, FramedLink.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  refine ⟨K, U, disjoint_compl_left, n, fun j => κ.symm j, b₀, hb₀, rfl, fun P Q => ?_⟩
  rw [spectatorMap_threadEach]
  let f : Fin (n + 1) → Fin L.numComponents := Fin.addCases (fun j => κ.symm j) fun _ => i
  have hf : Bijective f := by
    refine ⟨fun a b hab => ?_, fun j => ?_⟩
    · induction a using Fin.addCases with
      | left a => induction b using Fin.addCases with
        | left b =>
          simp only [f, Fin.addCases_left] at hab
          rw [κ.symm.injective (Subtype.ext hab)]
        | right b =>
          simp only [f, Fin.addCases_left, Fin.addCases_right] at hab
          exact absurd hab (κ.symm a).2
      | right a => induction b using Fin.addCases with
        | left b =>
          simp only [f, Fin.addCases_left, Fin.addCases_right] at hab
          exact absurd hab.symm (κ.symm b).2
        | right b => rw [Subsingleton.elim a b]
    · by_cases hj : j = i
      · exact ⟨Fin.natAdd n (0 : Fin 1), by simp [f, hj]⟩
      · exact ⟨Fin.castAdd 1 (κ ⟨j, hj⟩), by simp [f]⟩
  have hband : ∀ (c : Fin (n + 1)) t, L.band (f c) t = Fin.append (m := n) (n := 1)
      (fun j t => tangentMap I I (Subtype.val : U → M) (b₀ j t)) K.band c t := fun c t => by
    induction c using Fin.addCases with
    | left c =>
      rw [Fin.append_left]
      simp only [f, Fin.addCases_left]
      exact (congrFun (congrFun (eq_of_heq h) c) t).symm
    | right c =>
      rw [Fin.append_right]
      simp [f, K]
  refine Eq.trans ?_ (congrArg (threadEach o A L) (?_ :
    Fin.append (m := n) (n := 1) (fun j => P (κ.symm j)) (fun _ => Q) ∘
      (Equiv.ofBijective f hf).symm = update P i Q))
  · exact (SkeinModule.threadEach_of_band_eq (o := o) (A := A)
      (K := ((FramedLink.mk n b₀ hb₀).map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
        (o.isOrientationPreserving_restrict U).injective_mfderiv).union K
          (disjoint_image_val disjoint_compl_left _))
      (K' := L) (Equiv.ofBijective f hf) (fun _ => false) hband
      (Fin.append (fun j => P (κ.symm j)) fun _ => Q)).symm
  · funext j
    obtain ⟨c, rfl⟩ := (Equiv.ofBijective f hf).surjective j
    rw [comp_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply]
    induction c using Fin.addCases with
    | left c => simp [f, Fin.append_left, update_of_ne (κ.symm c).2]
    | right c => simp [f, Fin.append_right]

end Skein

end Canon

end
