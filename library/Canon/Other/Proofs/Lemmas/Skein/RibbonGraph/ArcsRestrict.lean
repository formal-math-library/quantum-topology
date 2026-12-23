import Canon.Other.Proofs.Lemmas.Analysis.SimpleZeros
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture

/-!
# Parts of pictures of arcs

Where each arc of a picture meets a region in finitely many intervals, the part of the picture in
the region, moved by a map that is smooth and injective near it, is again a picture of arcs. A
continuous function lies between two levels on finitely many intervals when it crosses both
transversally away from the ends.

## Main results

* `Canon.exists_finset_intervals`
* `Canon.Skein.RibbonPicture.IsOfArcs.isClosed_ribbonSet`
* `Canon.Skein.RibbonPicture.isOfArcs_map_restrict`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- A function that crosses two levels transversally, away from the ends of the unit interval,
lies between them on finitely many intervals of positive length. -/
theorem exists_finset_intervals {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn h (Icc 0 1))
    (hcross : ∀ t ∈ Icc (0 : ℝ) 1, h t = a ∨ h t = b → t ∈ Ioo (0 : ℝ) 1 ∧ deriv h t ≠ 0) :
    ∃ S : Finset (ℝ × ℝ), (∀ p ∈ S, p.1 < p.2) ∧
      {t ∈ Icc (0 : ℝ) 1 | h t ∈ Icc a b} = ⋃ p ∈ S, Icc p.1 p.2 := by
  classical
  have hfin : ∀ c, (c = a ∨ c = b) → {t ∈ Icc (0 : ℝ) 1 | h t = c}.Finite := fun c hcab => by
    have := finite_zeros_of_deriv_ne_zero (g := fun t => h t - c) (hc.sub continuousOn_const)
      fun z hz e => by
        rw [deriv_sub_const]
        exact (hcross z hz (by rw [sub_eq_zero.1 e]; exact hcab)).2
    simpa only [sub_eq_zero] using this
  set Z : Set ℝ := {0, 1} ∪ ({t ∈ Icc (0 : ℝ) 1 | h t = a} ∪ {t ∈ Icc (0 : ℝ) 1 | h t = b})
    with hZ
  have hZf : Z.Finite := (toFinite _).union ((hfin a (.inl rfl)).union (hfin b (.inr rfl)))
  set A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | h t ∈ Icc a b} with hA
  have hAc : IsClosed A := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc
  refine ⟨(hZf.toFinset ×ˢ hZf.toFinset).filter fun p => p.1 < p.2 ∧ Icc p.1 p.2 ⊆ A,
    fun p hp => (Finset.mem_filter.1 hp).2.1, Subset.antisymm ?_ (iUnion₂_subset fun p hp =>
      (Finset.mem_filter.1 hp).2.2)⟩
  refine Subset.trans ?_ (closure_minimal (?_ : A \ Z ⊆ _)
    (isClosed_biUnion_finset fun p _ => isClosed_Icc))
  · -- every point is a limit of such points that are no ends
    rintro t ⟨ht, hta, htb⟩
    rcases eq_or_lt_of_le hta with e | hta'
    · obtain ⟨hti, hd⟩ := hcross t ht (.inl e.symm)
      refine mem_closure_iff_frequently.2 (frequently_iff.2 fun {U} hU => ?_)
      have hcont : ContinuousAt h t := hc.continuousAt (Icc_mem_nhds hti.1 hti.2)
      have hV : U ∩ ({s | h s < b} ∩ Ioo 0 1) ∩ (Z \ {t})ᶜ ∈ 𝓝 t :=
        inter_mem (inter_mem hU (inter_mem (hcont.eventually_lt continuousAt_const (e ▸ hab))
          (Ioo_mem_nhds hti.1 hti.2))) ((hZf.sdiff.isClosed.isOpen_compl).mem_nhds (by simp))
      obtain ⟨δ, ⟨hδ, hδ'⟩, hpos⟩ := (((exists_mul_neg_of_deriv_ne_zero (g := fun s => h s - a)
        (z := t) (by simp [e]) (by simpa using hd)).and
          ((((continuous_const.sub continuous_id).tendsto' 0 t (sub_zero t)).mono_left
              nhdsWithin_le_nhds).eventually hV |>.and
            ((((continuous_const.add continuous_id).tendsto' 0 t (add_zero t)).mono_left
              nhdsWithin_le_nhds).eventually hV))).and self_mem_nhdsWithin).exists
      have hpos : (0 : ℝ) < δ := hpos
      have : 0 < h (t - δ) - a ∨ 0 < h (t + δ) - a := by
        rcases mul_neg_iff.1 hδ with ⟨p, -⟩ | ⟨-, p⟩
        exacts [.inl p, .inr p]
      obtain ⟨s, hs, hne, hsa⟩ : ∃ s, s ∈ U ∩ ({s | h s < b} ∩ Ioo 0 1) ∩ (Z \ {t})ᶜ ∧
          s ≠ t ∧ a < h s := by
        rcases this with p | p
        exacts [⟨t - δ, hδ'.1, by linarith, by linarith⟩, ⟨t + δ, hδ'.2, by linarith, by linarith⟩]
      exact ⟨s, hs.1.1, ⟨Ioo_subset_Icc_self hs.1.2.2, hsa.le, hs.1.2.1.le⟩,
        fun hz => hs.2 ⟨hz, hne⟩⟩
    rcases eq_or_lt_of_le htb with e | htb'
    · obtain ⟨hti, hd⟩ := hcross t ht (.inr e)
      refine mem_closure_iff_frequently.2 (frequently_iff.2 fun {U} hU => ?_)
      have hcont : ContinuousAt h t := hc.continuousAt (Icc_mem_nhds hti.1 hti.2)
      have hV : U ∩ ({s | a < h s} ∩ Ioo 0 1) ∩ (Z \ {t})ᶜ ∈ 𝓝 t :=
        inter_mem (inter_mem hU (inter_mem (continuousAt_const.eventually_lt hcont
          (e ▸ hab : a < h t)) (Ioo_mem_nhds hti.1 hti.2)))
            ((hZf.sdiff.isClosed.isOpen_compl).mem_nhds (by simp))
      obtain ⟨δ, ⟨hδ, hδ'⟩, hpos⟩ := (((exists_mul_neg_of_deriv_ne_zero (g := fun s => h s - b)
        (z := t) (by simp [e]) (by simpa using hd)).and
          ((((continuous_const.sub continuous_id).tendsto' 0 t (sub_zero t)).mono_left
              nhdsWithin_le_nhds).eventually hV |>.and
            ((((continuous_const.add continuous_id).tendsto' 0 t (add_zero t)).mono_left
              nhdsWithin_le_nhds).eventually hV))).and self_mem_nhdsWithin).exists
      have hpos : (0 : ℝ) < δ := hpos
      have : h (t - δ) - b < 0 ∨ h (t + δ) - b < 0 := by
        rcases mul_neg_iff.1 hδ with ⟨-, p⟩ | ⟨p, -⟩
        exacts [.inr p, .inl p]
      obtain ⟨s, hs, hne, hsb⟩ : ∃ s, s ∈ U ∩ ({s | a < h s} ∩ Ioo 0 1) ∩ (Z \ {t})ᶜ ∧
          s ≠ t ∧ h s < b := by
        rcases this with p | p
        exacts [⟨t - δ, hδ'.1, by linarith, by linarith⟩, ⟨t + δ, hδ'.2, by linarith, by linarith⟩]
      exact ⟨s, hs.1.1, ⟨Ioo_subset_Icc_self hs.1.2.2, hs.1.2.1.le, hsb.le⟩,
        fun hz => hs.2 ⟨hz, hne⟩⟩
    refine mem_closure_iff_frequently.2 (frequently_iff.2 fun {U} hU => ?_)
    obtain ⟨O, hO, hOt⟩ := mem_nhdsWithin.1 (inter_mem (nhdsWithin_le_nhds hU)
      ((hc t ht).preimage_mem_nhdsWithin (Ioo_mem_nhds hta' htb')))
    obtain ⟨hOt, hsub⟩ := hOt
    have hne : ((O ∩ Ioo 0 1) \ Z).Nonempty := by
      have hne' : (O ∩ Ioo (0 : ℝ) 1).Nonempty := mem_closure_iff.1
        (by rw [closure_Ioo (zero_ne_one' ℝ)]; exact ht) O hO hOt
      exact ((infinite_of_mem_nhds hne'.choose ((hO.inter isOpen_Ioo).mem_nhds
        hne'.choose_spec)).sdiff hZf).nonempty
    obtain ⟨s, ⟨hsO, hsI⟩, hsZ⟩ := hne
    obtain ⟨hsU, hsab⟩ := hsub ⟨hsO, Ioo_subset_Icc_self hsI⟩
    exact ⟨s, hsU, ⟨Ioo_subset_Icc_self hsI, Ioo_subset_Icc_self hsab⟩, hsZ⟩
  rintro t ⟨⟨ht, htA⟩, htZ⟩
  have hZI : ∀ z ∈ Z, z ∈ Icc (0 : ℝ) 1 := by
    rintro z ((rfl | rfl) | hz | hz)
    exacts [left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, hz.1, hz.1]
  obtain ⟨p, ⟨hpZ, hpt⟩, hpmax⟩ := (hZf.inter_of_left (Iic t)).exists_maximal ⟨0, .inl (.inl rfl),
    ht.1⟩
  obtain ⟨q, ⟨hqZ, htq⟩, hqmin⟩ := (hZf.inter_of_left (Ici t)).exists_minimal ⟨1, .inl (.inr rfl),
    ht.2⟩
  have hpt' : p < t := lt_of_le_of_ne hpt fun e => htZ (e ▸ hpZ)
  have htq' : t < q := lt_of_le_of_ne htq fun e => htZ (e ▸ hqZ)
  have hfree : ∀ s ∈ Ioo p q, s ∉ Z := fun s hs hsZ => by
    rcases le_total s t with h' | h'
    · exact (hpmax ⟨hsZ, h'⟩ hs.1.le).not_gt hs.1
    · exact (hqmin ⟨hsZ, h'⟩ hs.2.le).not_gt hs.2
  have hI : Ioo p q ⊆ Icc 0 1 := fun s hs =>
    ⟨(hZI p hpZ).1.trans hs.1.le, hs.2.le.trans (hZI q hqZ).2⟩
  have hin : Ioo p q ⊆ A := fun s hs => by
    have hlev : ∀ u ∈ Ioo p q, h u ≠ a ∧ h u ≠ b := fun u hu =>
      ⟨fun e => hfree u hu (.inr (.inl ⟨hI hu, e⟩)), fun e => hfree u hu (.inr (.inr ⟨hI hu, e⟩))⟩
    have hconn := (isPreconnected_Ioo.image h (hc.mono hI)).ordConnected
    refine ⟨hI hs, ?_, ?_⟩
    · by_contra hlt
      obtain ⟨u, hu, e⟩ := hconn.out ⟨s, hs, rfl⟩ ⟨t, ⟨hpt', htq'⟩, rfl⟩
        ⟨(lt_of_not_ge hlt).le, htA.1⟩
      exact (hlev u hu).1 e
    · by_contra hlt
      obtain ⟨u, hu, e⟩ := hconn.out ⟨t, ⟨hpt', htq'⟩, rfl⟩ ⟨s, hs, rfl⟩
        ⟨htA.2, (lt_of_not_ge hlt).le⟩
      exact (hlev u hu).2 e
  have hpq : Icc p q ⊆ A := by
    rw [← closure_Ioo (hpt'.trans htq').ne]
    exact closure_minimal hin hAc
  exact mem_iUnion₂.2 ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨hZf.mem_toFinset.2 hpZ, hZf.mem_toFinset.2 hqZ⟩, hpt'.trans htq', hpq⟩, hpt, htq⟩

namespace Skein.RibbonPicture

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]

omit [IsManifold J ∞ N] in
/-- The ribbons of a picture of arcs cover a closed set. -/
theorem IsOfArcs.isClosed_ribbonSet [T2Space M] {P : RibbonPicture κ Coupon I M}
    (h : P.IsOfArcs) : IsClosed P.ribbonSet := by
  obtain ⟨n, b, x, hb, -, hP⟩ := h
  have e : P.ribbonSet = ⋃ i, (fun t => (b i t).proj) '' Icc 0 1 := by
    rw [ribbonSet, hP, image_iUnion]
    refine iUnion_congr fun i => Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨t, ht, r, -, rfl⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨t, ht, 1, one_pos, rfl⟩, rfl⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun i => (isCompact_Icc.image_of_continuousOn
    ((Bundle.contMDiff_proj (n := ∞) (IB := I) (TangentSpace I : M → Type _)).comp_contMDiffOn
      (hb i)).continuousOn).isClosed

/-- Where every arc meets a region in finitely many intervals, the part of the picture in the
region, moved by a map smooth and injective on an open set around it, is a picture of arcs. -/
theorem isOfArcs_map_restrict {P : RibbonPicture κ Coupon I M} {A : Type*} [Finite A]
    {b : A → ℝ → TangentBundle I M} {x : A → κ}
    (hb : ∀ i, ContMDiffOn 𝓘(ℝ) I.tangent ∞ (b i) (Icc 0 1))
    (hone : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (b i s).proj = (b j t).proj → b i s = b j t)
    (hP : P.ribbons = ⋃ i, strandRibbon (b i) (Icc 0 1) (x i))
    {f : M → N} {O U : Set M} (hO : IsOpen O) (hf : ContMDiffOn I J ∞ f O) (hinj : InjOn f O)
    (hU : U ⊆ O)
    (hint : ∀ i, ∃ S : Finset (ℝ × ℝ), (∀ p ∈ S, p.1 < p.2) ∧
      {t ∈ Icc (0 : ℝ) 1 | (b i t).proj ∈ U} = ⋃ p ∈ S, Icc p.1 p.2) :
    ((P.restrict U).map f : RibbonPicture κ Coupon J N).IsOfArcs := by
  choose S hlt hS using hint
  let c : (ι : Σ i, S i) → ℝ → ℝ := fun ι u => ι.2.1.1 + (ι.2.1.2 - ι.2.1.1) * u
  have hd : ∀ ι : Σ i, S i, 0 < ι.2.1.2 - ι.2.1.1 := fun ι => sub_pos.2 (hlt _ _ ι.2.2)
  have hmem : ∀ ι : Σ i, S i, ∀ u ∈ Icc (0 : ℝ) 1,
      c ι u ∈ Icc (0 : ℝ) 1 ∧ (b ι.1 (c ι u)).proj ∈ U := fun ι u hu => by
    refine (hS ι.1).symm.subset (mem_iUnion₂.2 ⟨ι.2.1, ι.2.2, ?_, ?_⟩) <;> simp only [c]
    · nlinarith [hu.1, hd ι]
    · nlinarith [hu.2, hd ι]
  have hcov : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (b i t).proj ∈ U →
      ∃ p : S i, ∃ u ∈ Icc (0 : ℝ) 1, c ⟨i, p⟩ u = t := fun i t ht htU => by
    obtain ⟨p, hp, htp⟩ := mem_iUnion₂.1 ((hS i).subset ⟨ht, htU⟩)
    have hd' := sub_pos.2 (hlt i p hp)
    refine ⟨⟨p, hp⟩, (t - p.1) / (p.2 - p.1), ⟨div_nonneg (by linarith [htp.1]) hd'.le,
      (div_le_one hd').2 (by linarith [htp.2])⟩, ?_⟩
    show p.1 + (p.2 - p.1) * _ = t
    field_simp
    ring
  have hsmc : ∀ ι : Σ i, S i,
      ContMDiffOn 𝓘(ℝ) I.tangent ∞ (b ι.1 ∘ c ι) (Icc 0 1) := fun ι =>
    (hb ι.1).comp ((by fun_prop : ContDiff ℝ ∞ (c ι)).contMDiff.contMDiffOn)
      fun u hu => (hmem ι u hu).1
  have htan : ContMDiffOn I.tangent J.tangent ∞ (tangentMap I J f)
      (Bundle.TotalSpace.proj ⁻¹' O) :=
    ((hf.contMDiffOn_tangentMapWithin le_rfl hO.uniqueMDiffOn)).congr fun p hp =>
      (tangentMapWithin_eq_tangentMap (hO.uniqueMDiffOn _ hp)
        ((hf.contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp))).symm
  have hone' : ∀ ι κ' : Σ i, S i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      f (b ι.1 (c ι s)).proj = f (b κ'.1 (c κ' t)).proj → b ι.1 (c ι s) = b κ'.1 (c κ' t) :=
    fun ι κ' s hs t ht e => hone _ _ _ (hmem ι s hs).1 _ (hmem κ' t ht).1
      (hinj (hU (hmem ι s hs).2) (hU (hmem κ' t ht).2) e)
  refine isOfArcs_of_finite (b := fun ι : Σ i, S i => tangentMap I J f ∘ b ι.1 ∘ c ι)
    (x := fun ι : Σ i, S i => x ι.1) (fun ι => ?_)
    (fun ι κ' s hs t ht e => congrArg (tangentMap I J f) (hone' ι κ' s hs t ht ?_)) ?_
  · exact htan.comp (hsmc ι) fun u hu => hU (hmem ι u hu).2
  · exact e
  have key : ∀ ι : Σ i, S i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      (tangentMap I J f ⟨(b ι.1 (c ι u)).proj, (r * (ι.2.1.2 - ι.2.1.1)) •
        (mfderivWithin 𝓘(ℝ) I (fun v => (b ι.1 v).proj) (Icc 0 1) (c ι u) (1 : ℝ) : E)⟩).2 =
      r • (mfderivWithin 𝓘(ℝ) J (fun v => ((tangentMap I J f ∘ b ι.1 ∘ c ι) v).proj) (Icc 0 1) u
        (1 : ℝ) : E') := fun ι u hu r => by
    obtain ⟨hcu, hUu⟩ := hmem ι u hu
    have hγ : MDifferentiableWithinAt 𝓘(ℝ) I (fun v => (b ι.1 v).proj) (Icc 0 1) (c ι u) :=
      (((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp_contMDiffOn
        (hb ι.1)) _ hcu).mdifferentiableWithinAt (by simp)
    have hun : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) u :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one u hu)
    have hc' : HasDerivAt (c ι) (ι.2.1.2 - ι.2.1.1) u :=
      (((hasDerivAt_id' u).const_mul _).const_add _).congr_deriv (mul_one _)
    have hfd : MDifferentiableAt I J f (b ι.1 (c ι u)).proj :=
      (hf.contMDiffAt (hO.mem_nhds (hU hUu))).mdifferentiableAt (by simp)
    have h1 := ((hfd.hasMFDerivAt.comp_hasMFDerivWithinAt (c ι u) hγ.hasMFDerivWithinAt).comp u
      hc'.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt fun v hv => (hmem ι v hv).1).mfderivWithin hun
    show mfderiv I J f (b ι.1 (c ι u)).proj _ = _
    rw [show (fun v => ((tangentMap I J f ∘ b ι.1 ∘ c ι) v).proj) =
      (f ∘ fun v => (b ι.1 v).proj) ∘ c ι from rfl, h1]
    refine (map_smul _ _ _).trans ?_
    rw [mul_smul]
    congr 1
    refine (map_smul (mfderiv I J f (b ι.1 (c ι u)).proj) _ _).symm.trans
      (congrArg (mfderiv I J f (b ι.1 (c ι u)).proj) ?_)
    refine (map_smul (mfderivWithin 𝓘(ℝ) I (fun v => (b ι.1 v).proj) (Icc 0 1) (c ι u))
      _ _).symm.trans
      (congrArg (mfderivWithin 𝓘(ℝ) I (fun v => (b ι.1 v).proj) (Icc 0 1) (c ι u)) ?_)
    exact (mul_one (ι.2.1.2 - ι.2.1.1)).trans (one_mul (ι.2.1.2 - ι.2.1.1)).symm
  refine Set.ext fun d => ⟨?_, fun hd' => ?_⟩
  · rintro ⟨e, ⟨he, heU⟩, rfl⟩
    obtain ⟨i, t, ht, r, hr, rfl⟩ := mem_iUnion.1 (hP.subset he)
    obtain ⟨p, u, hu, rfl⟩ := hcov i t ht heU
    refine mem_iUnion.2 ⟨⟨i, p⟩, u, hu, r / _, div_pos hr (hd ⟨i, p⟩), ?_⟩
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
    exact (congrArg (fun a : ℝ => (tangentMap I J f ⟨(b i (c ⟨i, p⟩ u)).proj, a •
      (mfderivWithin 𝓘(ℝ) I (fun v => (b i v).proj) (Icc 0 1) (c ⟨i, p⟩ u) (1 : ℝ) : E)⟩).2)
      (div_mul_cancel₀ r (hd ⟨i, p⟩).ne').symm).trans (key ⟨i, p⟩ u hu _)
  · obtain ⟨ι, u, hu, r, hr, rfl⟩ := mem_iUnion.1 hd'
    obtain ⟨hcu, hUu⟩ := hmem ι u hu
    refine ⟨_, ⟨hP.symm.subset (mem_iUnion.2
      ⟨ι.1, c ι u, hcu, r * _, mul_pos hr (hd ι), rfl⟩), hUu⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
    exact key ι u hu r

end Skein.RibbonPicture

end Canon

end
