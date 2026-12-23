/-
Mapping classes of a surface and of the surface less an invariant finite set.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Teichmuller.Penner.IsotopyEnds
import Canon.Surface.NielsenThurstonTypes
import Canon.Surface.NielsenThurstonTypes.Proofs.SmallTypes.StageOrientation

/-!
# Puncturing a finite invariant set

Let `ι : S → Sbar` present a punctured surface and `U` an open subset of `S` with finite
complement `P`.  Then `U` is presented as a punctured surface with the further punctures `P`, a
member of the group of orientation-preserving homeomorphisms which carries `P` to itself restricts
to one of `U`, and whatever is isotopic to the restriction in `U` extends, in the same mapping
class of `S`.

## Main results

* `Surface.IsPuncturedSurface.comp_val`: `U` is a punctured surface.
* `Surface.exists_homeoGroup_restrict`: the restriction.
* `Surface.exists_extension_of_mk_eq`: the extension of an isotopic homeomorphism.
* `Surface.isPeriodicClass_of_restrict`: a class periodic off `P` is periodic.
-/

open Set Filter Manifold Topology TopologicalSpace
open scoped Manifold unitInterval

noncomputable section

namespace Surface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {U : Opens S}

/-- A punctured surface less a finite set is a punctured surface with that many more
punctures. -/
theorem IsPuncturedSurface.comp_val (hι : IsPuncturedSurface ι g n)
    (hfin : (U : Set S)ᶜ.Finite) :
    IsPuncturedSurface (fun x : U => ι x) g (n + (U : Set S)ᶜ.ncard) := by
  obtain ⟨hbar, he, hP, hcard⟩ := hι
  have hrange : (range fun x : U => ι x)ᶜ = (range ι)ᶜ ∪ ι '' (U : Set S)ᶜ := by
    ext y
    constructor
    · intro hy
      by_cases h : y ∈ range ι
      · obtain ⟨x, rfl⟩ := h
        exact Or.inr ⟨x, fun hx => hy ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      · exact Or.inl h
    · rintro (h | ⟨x, hx, rfl⟩) ⟨z, hz⟩
      · exact h ⟨z, hz⟩
      · exact hx (he.injective hz ▸ z.2)
  refine ⟨hbar, he.comp U.isOpen.isOpenEmbedding_subtypeVal, ?_, ?_⟩
  · rw [hrange]
    exact hP.union (hfin.image ι)
  · rw [hrange, ncard_union_eq ?_ hP (hfin.image ι), hcard,
      ncard_image_of_injective _ he.injective]
    exact disjoint_left.2 fun y hy ⟨x, _, hxy⟩ => hy ⟨x, hxy⟩

/-- Near a point that was removed, an isotopy from the identity of the rest of the surface,
continued by the identity, is continuous. -/
theorem exists_continuous_family_extension (hι : IsPuncturedSurface ι g n)
    (hfin : (U : Set S)ᶜ.Finite) (h : I → U ≃ₜ U)
    (hc : Continuous fun q : I × U => h q.1 q.2) (h0 : h 0 = 1) :
    ∃ H : I × S → S, Continuous H ∧ (∀ t (x : U), H (t, x) = h t x) ∧
      ∀ t, ∀ x ∉ U, H (t, x) = x := by
  classical
  refine ⟨fun q => if hq : q.2 ∈ U then (h q.1 ⟨q.2, hq⟩ : S) else q.2,
    continuous_iff_continuousAt.2 ?_, fun t x => dif_pos x.2, fun t x hx => dif_neg hx⟩
  rintro ⟨t, x⟩
  by_cases hx : x ∈ U
  · have hemb : IsOpenEmbedding (Prod.map id Subtype.val : I × U → I × S) :=
      IsOpenEmbedding.id.prodMap U.isOpen.isOpenEmbedding_subtypeVal
    refine (hemb.continuousAt_iff (x := (t, (⟨x, hx⟩ : U)))).1 ?_
    refine ((continuous_subtype_val.comp hc).congr fun q => ?_).continuousAt
    obtain ⟨s, y⟩ := q
    simp [y.2]
  · rw [hι.2.1.isEmbedding.toIsInducing.continuousAt_iff, ContinuousAt]
    intro N hN
    simp only [Function.comp_apply, dif_neg hx] at hN
    have hv : ι x ∉ range fun y : U => ι y :=
      fun ⟨y, hy⟩ => hx (hι.2.1.injective hy ▸ y.2)
    obtain ⟨V, hV, hVN⟩ := Teichmuller.exists_nhds_isotopy_mem (hι.comp_val hfin) h hc (t₀ := 0)
      (fun y => by rw [h0]; rfl) hv hN
    have hW : (fun q : I × S => ι q.2) ⁻¹' (V ∩ N) ∈ 𝓝 (t, x) :=
      (hι.2.1.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds (inter_mem hV hN)
    refine mem_map.2 (mem_of_superset hW ?_)
    rintro ⟨s, y⟩ ⟨hyV, hyN⟩
    change ι (if hy : y ∈ U then (h s ⟨y, hy⟩ : S) else y) ∈ N
    split_ifs with hy
    exacts [hVN s ⟨y, hy⟩ hyV, hyN]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The complement of a finite set is dense in a surface. -/
theorem dense_of_finite_compl (hι : IsPuncturedSurface ι g n) (hfin : (U : Set S)ᶜ.Finite) :
    Dense (U : Set S) := by
  have := hι.isOfType.t2Space
  have : ∀ y : S, NeBot (𝓝[≠] y) := fun y => by
    have he := mem_chart_source (EuclideanSpace ℝ (Fin 2)) y
    rw [neBot_iff, Ne, ← isOpen_singleton_iff_punctured_nhds]
    intro h
    have h1 := (chartAt (EuclideanSpace ℝ (Fin 2)) y).isOpen_image_of_subset_source h
      (singleton_subset_iff.2 he)
    rw [image_singleton] at h1
    exact not_isOpen_singleton _ h1
  rw [← compl_compl (U : Set S), compl_eq_univ_sdiff]
  exact dense_univ.sdiff_finite hfin

variable [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S}

/-- An orientation-preserving homeomorphism which preserves a finite set restricts to the rest of
the surface. -/
theorem exists_homeoGroup_restrict (hι : IsPuncturedSurface ι g n) (hfin : (U : Set S)ᶜ.Finite)
    (φ : homeoGroup o (∅ : Set S)) (hφ : φ.1 '' (U : Set S)ᶜ = (U : Set S)ᶜ) :
    ∃ φ' : homeoGroup (o.restrictOpens U) (∅ : Set U), ∀ x : U, (φ'.1 x : S) = φ.1 x := by
  have := (hι.comp_val hfin).isOfType.connectedSpace
  have hmem : ∀ x, x ∈ U ↔ φ.1 x ∈ U := fun x => by
    rw [← not_iff_not]
    change x ∈ (U : Set S)ᶜ ↔ φ.1 x ∈ (U : Set S)ᶜ
    conv_rhs => rw [← hφ, φ.1.injective.mem_set_image]
  let h : U ≃ₜ U := φ.1.subtype hmem
  refine ⟨⟨h, ?_, fun _ hx => ?_, image_empty _⟩, fun x => rfl⟩
  · obtain ⟨x⟩ : Nonempty U := ConnectedSpace.toNonempty
    set Φ := planarChart (𝓡 2) x
    have hz : Φ x ∈ Φ.target := Φ.map_source (mem_planarChart_self x)
    refine homeomorphPreserves_of_planeSign_eq (G := Φ.symm) (z := Φ x) Φ.open_target
      Φ.continuousOn_symm Φ.symm.injOn hz ?_
    have hval : ∀ G : ℂ → U, planeSign (o.restrictOpens U) G (Φ x) =
        planeSign o (fun w => (G w : S)) (Φ x) := fun G => rfl
    have key := planeSign_homeomorph_comp (o := o) (o' := o) (h := φ.1)
      (G := fun w => (Φ.symm w : S)) φ.2.1 Φ.open_target
      (continuous_subtype_val.comp_continuousOn Φ.continuousOn_symm)
      (Subtype.val_injective.comp_injOn Φ.symm.injOn) hz
    rw [hval, hval]
    exact key
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-- Whatever is isotopic in `U` to the restriction of a homeomorphism extends to a homeomorphism
of its mapping class, which agrees with it on the removed points. -/
theorem exists_extension_of_mk_eq (hι : IsPuncturedSurface ι g n) (hfin : (U : Set S)ᶜ.Finite)
    (φ : homeoGroup o (∅ : Set S)) (φ' ψ' : homeoGroup (o.restrictOpens U) (∅ : Set U))
    (hφ : ∀ x : U, (φ'.1 x : S) = φ.1 x)
    (hψ : (QuotientGroup.mk ψ' : HomeoMod (o.restrictOpens U) (∅ : Set U)) =
      QuotientGroup.mk φ') :
    ∃ ψ : homeoGroup o (∅ : Set S), (∀ x : U, (ψ'.1 x : S) = ψ.1 x) ∧
      (∀ x ∉ U, ψ.1 x = φ.1 x) ∧
      (QuotientGroup.mk ψ : HomeoMod o (∅ : Set S)) = QuotientGroup.mk φ := by
  have := hι.isOfType.connectedSpace
  obtain ⟨F, hF0, hF1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (HomeoMod.mk_eq_mk_iff.1 hψ.symm)
  choose k _ hk using hF
  have hk0 : k 0 = φ'.1 := Homeomorph.ext fun x => (hk 0 x).trans (hF0 x)
  let h : I → U ≃ₜ U := fun t => φ'.1⁻¹ * k t
  have hkc : Continuous fun q : I × U => k q.1 q.2 := by simpa only [hk] using F.continuous
  have hc : Continuous fun q : I × U => h q.1 q.2 := φ'.1⁻¹.continuous.comp hkc
  have h0 : h 0 = 1 := by simp [h, hk0]
  obtain ⟨hT2, hlc, hlcn⟩ := Teichmuller.topology_of_isPuncturedSurface (hι.comp_val hfin)
  have hci := Teichmuller.continuous_symm_family h hc
  obtain ⟨H, hHc, hHU, hHP⟩ := exists_continuous_family_extension hι hfin h hc h0
  obtain ⟨H', hH'c, hH'U, hH'P⟩ := exists_continuous_family_extension hι hfin
    (fun t => (h t).symm) hci (by rw [h0]; rfl)
  let e : I → S ≃ₜ S := fun t =>
    { toFun := fun x => H (t, x)
      invFun := fun x => H' (t, x)
      left_inv := fun x => by
        change H' (t, H (t, x)) = x
        by_cases hx : x ∈ U
        · lift x to U using hx
          rw [hHU, hH'U, Homeomorph.symm_apply_apply]
        · rw [hHP t x hx, hH'P t x hx]
      right_inv := fun x => by
        change H (t, H' (t, x)) = x
        by_cases hx : x ∈ U
        · lift x to U using hx
          rw [hH'U, hHU, Homeomorph.apply_symm_apply]
        · rw [hH'P t x hx, hHP t x hx]
      continuous_toFun := hHc.comp (Continuous.prodMk_right t)
      continuous_invFun := hH'c.comp (Continuous.prodMk_right t) }
  have he : ∀ t (x : U), φ.1 (e t x) = k t x := fun t x => by
    change φ.1 (H (t, x)) = _
    rw [hHU, ← hφ]
    simp [h]
  have hiso : Homeomorph.IsotopicThrough ⊤ φ.1 (φ.1 * e 1) := by
    refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun q => φ.1 (H q), φ.1.continuous.comp hHc⟩,
      fun x => ?_, fun x => rfl, fun t => ⟨φ.1 * e t, Subgroup.mem_top _, fun x => rfl⟩⟩
    by_cases hx : x ∈ U
    · exact (he 0 ⟨x, hx⟩).trans (by rw [hk0, hφ])
    · exact congrArg φ.1 (hHP 0 x hx)
  obtain ⟨hmem, hclass⟩ := exists_mem_homeoGroup_of_isotopic φ hiso
  refine ⟨⟨φ.1 * e 1, hmem⟩, fun x => ?_, fun x hx => congrArg φ.1 (hHP 1 x hx), hclass⟩
  change _ = φ.1 (e 1 x)
  rw [he 1 x, show k 1 = ψ'.1 from Homeomorph.ext fun y => (hk 1 y).trans (hF1 y)]

/-- A mapping class which is periodic off a finite invariant set is periodic. -/
theorem isPeriodicClass_of_restrict (hι : IsPuncturedSurface ι g n) (hfin : (U : Set S)ᶜ.Finite)
    (φ : homeoGroup o (∅ : Set S)) (φ' : homeoGroup (o.restrictOpens U) (∅ : Set U))
    (hφ : ∀ x : U, (φ'.1 x : S) = φ.1 x)
    (h : IsPeriodicClass (QuotientGroup.mk φ' : HomeoMod (o.restrictOpens U) (∅ : Set U))) :
    IsPeriodicClass (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) := by
  obtain ⟨ψ', hψ', m, hm, hpow⟩ := h
  obtain ⟨ψ, hψU, -, hψ⟩ := exists_extension_of_mk_eq hι hfin φ φ' ψ' hφ hψ'
  refine ⟨ψ, hψ, m, hm, Subtype.ext (Homeomorph.ext fun x => ?_)⟩
  have hUm : ∀ (j : ℕ) (y : U), ((ψ ^ j).1 y : S) = (ψ' ^ j).1 y := fun j => by
    induction j with
    | zero => exact fun y => rfl
    | succ j ih =>
      intro y
      rw [pow_succ, pow_succ]
      exact (congrArg (ψ ^ j).1 (hψU y).symm).trans (ih _)
  have heq : EqOn (ψ ^ m).1 id (U : Set S) := fun y hy => by
    rw [hUm m ⟨y, hy⟩, hpow]
    rfl
  have := hι.isOfType.t2Space
  exact congrFun (Continuous.ext_on (dense_of_finite_compl hι hfin) (ψ ^ m).1.continuous
    continuous_id heq) x

end Surface

end
