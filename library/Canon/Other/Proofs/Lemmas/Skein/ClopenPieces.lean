import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Skein.SkeinModule.Map
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Skein modules of disjoint unions

If an oriented manifold is cut into finitely many disjoint open pieces and the skein module of
each piece is finitely generated, then so is the skein module of the manifold: every link is the
union of its parts in the pieces, and each part may be replaced by a combination of finitely many
links of that piece.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace FramedLink

/-- A component that meets a clopen set lies in it. -/
theorem proj_band_mem (L : FramedLink I M) {U : Set M} (hU : IsClopen U)
    (i : Fin L.numComponents) {s : ℝ} (h : (L.band i s).proj ∈ U) (t : ℝ) :
    (L.band i t).proj ∈ U :=
  (isPreconnected_range (L.isFramedLinkBand.contMDiff_proj i).continuous).subset_isClopen hU
    ⟨_, ⟨s, rfl⟩, h⟩ ⟨t, rfl⟩

/-- The part of a framed link in a clopen set is a framed link. -/
theorem exists_part (L : FramedLink I M) {U : Set M} (hU : IsClopen U) :
    ∃ L' : FramedLink I M, L'.support = {p ∈ L.support | p.proj ∈ U} := by
  classical
  let e := Fintype.equivFin {i : Fin L.numComponents // (L.band i 0).proj ∈ U}
  refine ⟨⟨_, fun k => L.band (e.symm k).1, fun k => L.isFramedLinkBand.smooth _,
    fun k => L.isFramedLinkBand.periodic _,
    fun i j s t h => (L.isFramedLinkBand.injective _ _ s t h).imp
      (fun he => e.symm.injective (Subtype.val_injective he)) id,
    fun k => L.isFramedLinkBand.independent _⟩, Set.ext fun p => ?_⟩
  simp only [support, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, t, rfl⟩
    exact ⟨⟨_, t, rfl⟩, L.proj_band_mem hU _ (e.symm k).2 t⟩
  · rintro ⟨⟨i, t, rfl⟩, hp⟩
    exact ⟨e ⟨i, L.proj_band_mem hU i hp 0⟩, t, by simp⟩

/-- A framed link that lies in an open and closed piece is the image of a link of the piece. -/
theorem exists_support_eq_image_val (L : FramedLink I M) {U : TopologicalSpace.Opens M}
    (hU : IsClopen (U : Set M)) (hL : ∀ p ∈ L.support, p.proj ∈ U)
    (himm : ∀ x : U, Function.Injective (mfderiv I I (Subtype.val : U → M) x)) :
    ∃ L' : FramedLink I U,
      (L'.map contMDiff_subtype_val Subtype.val_injective himm).support = L.support := by
  classical
  rcases isEmpty_or_nonempty (Fin L.numComponents) with hn | ⟨⟨i₀⟩⟩
  · refine ⟨.emptyLink I U, ?_⟩
    rw [support_map]
    simp [support, FramedLink.emptyLink]
  let u₀ : U := ⟨_, hL _ (Set.mem_iUnion.2 ⟨i₀, 0, rfl⟩)⟩
  let r : M → U := fun x => if h : x ∈ U then ⟨x, h⟩ else u₀
  have hr : ContMDiff I I ∞ r := fun x => by
    by_cases hx : x ∈ U
    · refine (contMDiffAt_subtype_iff (f := r) (x := (⟨x, hx⟩ : U))).1 ?_
      have : (fun y : U => r y) = id := funext fun y => dif_pos y.2
      rw [this]
      exact contMDiffAt_id
    · exact contMDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.compl.isOpen.mem_nhds hx) fun y (hy : y ∉ U) => dif_neg hy)
  have hval : ∀ p : TangentBundle I M, p.proj ∈ U →
      tangentMap I I (Subtype.val : U → M) (tangentMap I I r p) = p := fun p hp => by
    have hev : (Subtype.val : U → M) ∘ r =ᶠ[nhds p.proj] id :=
      Filter.eventually_of_mem (U.2.mem_nhds hp) fun y hy => congrArg Subtype.val (dif_pos hy)
    rw [← Function.comp_apply (f := tangentMap I I _),
      ← tangentMap_comp ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
        (hr.mdifferentiable (by simp))]
    obtain ⟨x, v⟩ := p
    refine Bundle.TotalSpace.ext (hev.self_of_nhds) ?_
    simp [tangentMap, hev.mfderiv_eq, mfderiv_id]
    rfl
  have hband : ∀ i t, tangentMap I I (Subtype.val : U → M) (tangentMap I I r (L.band i t)) =
      L.band i t := fun i t => hval _ (hL _ (Set.mem_iUnion.2 ⟨i, t, rfl⟩))
  have hb : IsFramedLinkBand fun i t => tangentMap I I r (L.band i t) := by
    refine IsFramedLinkBand.of_map
      (fun i => (hr.contMDiff_tangentMap (by simp)).comp (L.isFramedLinkBand.smooth i))
      contMDiff_subtype_val Subtype.val_injective himm ?_
    simp only [hband]
    exact L.isFramedLinkBand
  refine ⟨⟨_, _, hb⟩, ?_⟩
  simp only [support]
  exact Set.iUnion_congr fun i => congrArg Set.range (funext fun t => hband i t)

end FramedLink

namespace SkeinModule

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

/-- Finitely many classes of links generate a finitely generated skein module. -/
theorem exists_finite_span_eq_top [Module.Finite R (SkeinModule o R A)] :
    ∃ S : Set (FramedLink I M), S.Finite ∧ Submodule.span R (mk o R A '' S) = ⊤ := by
  classical
  have : Nonempty (FramedLink I M) := ⟨.emptyLink I M⟩
  have htop : Submodule.span R (Set.range (mk o R A)) = ⊤ := eq_top_iff.2 fun x _ =>
    induction_on (P := fun x => x ∈ Submodule.span R (Set.range (mk o R A))) x (zero_mem _)
      (fun r L => Submodule.smul_mem _ r (Submodule.subset_span ⟨L, rfl⟩))
      fun _ _ => add_mem
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (htop ▸ Module.Finite.fg_top : (Submodule.span R (Set.range (mk o R A))).FG)
  refine ⟨Function.invFun (mk o R A) '' (s : Set _), s.finite_toSet.image _, ?_⟩
  rw [Set.image_image, ← htop, hspan]
  congr 1
  refine Eq.trans (Set.image_congr fun x hx => ?_) (Set.image_id _)
  exact Function.invFun_eq (hs hx)

/-- A manifold cut into finitely many disjoint open pieces with finitely generated skein modules
has a finitely generated skein module. -/
theorem finite_of_finite_pieces [T2Space M] {ι : Type*} [Finite ι] (U : ι → TopologicalSpace.Opens M)
    (hcover : ∀ x, ∃ i, x ∈ U i) (hdisj : Pairwise fun i j => Disjoint (U i : Set M) (U j))
    (hfin : ∀ i, Module.Finite R (SkeinModule (o.restrict (U i)) R A)) :
    Module.Finite R (SkeinModule o R A) := by
  classical
  have := Fintype.ofFinite ι
  have hclopen : ∀ i, IsClopen (U i : Set M) := fun i => by
    refine ⟨?_, (U i).2⟩
    have : (U i : Set M) = (⋃ j ∈ {j | j ≠ i}, (U j : Set M))ᶜ := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      refine ⟨fun hx j hj hxj => (hdisj hj).notMem_of_mem_left hxj hx, fun h => ?_⟩
      obtain ⟨j, hj⟩ := hcover x
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact absurd hj (h j hji)
    rw [this]
    exact (isOpen_biUnion fun j _ => (U j).2).isClosed_compl
  let W : Finset ι → Set (TangentBundle I M) := fun T => {p | ∃ i ∈ T, p.proj ∈ U i}
  suffices key : ∀ T : Finset ι, ∃ F : Set (Set (TangentBundle I M)), F.Finite ∧
      ∀ L : FramedLink I M, mk o R A L ∈ Submodule.span R (mk o R A ''
        {L' | ∃ s ∈ F, L'.support = s ∪ L.support \ W T}) by
    obtain ⟨F, hF, hspan⟩ := key Finset.univ
    have hW : W Finset.univ = Set.univ := Set.eq_univ_of_forall fun p => by
      obtain ⟨i, hi⟩ := hcover p.proj
      exact ⟨i, Finset.mem_univ i, hi⟩
    let c : Set (TangentBundle I M) → SkeinModule o R A := fun s =>
      if h : ∃ L : FramedLink I M, L.support = s then mk o R A h.choose else 0
    refine ⟨⟨(hF.image c).toFinset, eq_top_iff.2 fun x _ => ?_⟩⟩
    rw [Set.Finite.coe_toFinset]
    refine induction_on (P := fun x => x ∈ Submodule.span R (c '' F)) x (zero_mem _)
      (fun r L => Submodule.smul_mem _ r ?_) fun _ _ => add_mem
    refine Submodule.span_le.2 ?_ (hspan L)
    rintro _ ⟨L', ⟨s, hs, hL'⟩, rfl⟩
    rw [hW, Set.sdiff_univ, Set.union_empty] at hL'
    refine Submodule.subset_span ⟨s, hs, ?_⟩
    have h : ∃ L : FramedLink I M, L.support = s := ⟨L', hL'⟩
    simp only [c, dif_pos h]
    exact mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq (h.choose_spec.trans hL'.symm))
  intro T
  induction T using Finset.induction with
  | empty =>
    exact ⟨{∅}, Set.finite_singleton _, fun L =>
      Submodule.subset_span ⟨L, ⟨∅, rfl, by simp [W]⟩, rfl⟩⟩
  | insert i T hiT ih =>
    obtain ⟨F, hF, hspanF⟩ := ih
    have ho := o.isOrientationPreserving_restrict (U i)
    have := hfin i
    obtain ⟨S, hS, hspanS⟩ := exists_finite_span_eq_top (o := o.restrict (U i)) (R := R) (A := A)
    let push : FramedLink I (U i) → Set (TangentBundle I M) := fun L =>
      tangentMap I I (Subtype.val : U i → M) '' L.support
    refine ⟨Set.image2 (fun L s => push L ∪ s) S F, hS.image2 _ hF, fun L => ?_⟩
    obtain ⟨P, hP⟩ := L.exists_part (hclopen i)
    obtain ⟨K, hK⟩ := L.exists_part (hclopen i).compl
    obtain ⟨P', hP'⟩ := P.exists_support_eq_image_val (hclopen i)
      (fun p hp => (hP ▸ hp : p ∈ {p ∈ L.support | p.proj ∈ (U i : Set M)}).2) ho.injective_mfderiv
    have hKd : Disjoint K.image (Set.range (Subtype.val : U i → M)) := by
      rw [Subtype.range_coe, Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩
      exact (hK ▸ hp : p ∈ {p ∈ L.support | p.proj ∈ (U i : Set M)ᶜ}).2
    let g := unionMap (o := o.restrict (U i)) R A contMDiff_subtype_val Subtype.val_injective ho K hKd
    have hL : mk o R A L = g (mk (o.restrict (U i)) R A P') := by
      rw [unionMap_mk]
      refine mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
      rw [FramedLink.support_union, hP', hP, hK]
      ext p
      by_cases h : p.proj ∈ U i <;> simp [h]
    rw [hL]
    have hmem : g (mk (o.restrict (U i)) R A P') ∈ Submodule.span R
        (g '' (mk (o.restrict (U i)) R A '' S)) := by
      rw [← Submodule.map_span, hspanS]
      exact Submodule.mem_map_of_mem trivial
    refine Submodule.span_le.2 ?_ hmem
    rintro _ ⟨_, ⟨Lj, hLj, rfl⟩, rfl⟩
    rw [unionMap_mk]
    refine Submodule.span_mono ?_ (hspanF _)
    rintro _ ⟨L', ⟨s, hs, hL'⟩, rfl⟩
    refine ⟨L', ⟨_, Set.mem_image2_of_mem hLj hs, ?_⟩, rfl⟩
    rw [hL', FramedLink.support_union, FramedLink.support_map, hK]
    have hpush : ∀ p ∈ push Lj, p.proj ∈ U i := by
      rintro _ ⟨q, -, rfl⟩
      exact q.proj.2
    have hnot : ∀ p, p.proj ∈ U i → p ∉ W T := by
      rintro p hp ⟨j, hj, hpj⟩
      exact (hdisj (show j ≠ i from fun h => hiT (h ▸ hj))).notMem_of_mem_left hpj hp
    ext p
    have h1 := hpush p
    have h2 := hnot p
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_compl_iff, SetLike.mem_coe,
      W, Finset.mem_insert, exists_eq_or_imp, push] at h1 h2 ⊢
    grind

end SkeinModule

end Canon
