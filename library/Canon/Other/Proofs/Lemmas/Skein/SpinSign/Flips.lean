import Canon.Other.Proofs.Lemmas.Skein.SpinSign.LinkGerm
import Canon.Other.Proofs.Lemmas.Topology.SignJumps
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Set.Infinite

/-!
# Flips of root atlases

The flips may be read off in any chart, so they are not changed by a further compatible chart.
Changing the signs of all choices by one function of the point moves the flips but keeps their
parity: the signs of the jumps of such a function multiply to one round each component.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {L : FramedLink I M} {A : Set (RootChart M)} {J : Finset M}

lemma IsCompatible.exists_tendsto {c c' : RootChart M} {z : M} (h : IsCompatible L c c' z) :
    ∃ Q : C(Circle, Circle), ∀ (l : Filter M) (b : Circle), l ≤ 𝓝 z →
      Tendsto c'.root l (𝓝 b) → Tendsto c.root l (𝓝 (Q b)) := by
  obtain ⟨Q, -, -, hQ⟩ := h
  refine ⟨Q, fun l b hl hb => ?_⟩
  have := (hQ.mono_left hl).mul ((Q.continuous.tendsto b).comp hb)
  simpa using this

/-- Choices continuous along a set for one chart are so for every compatible one. -/
lemma IsCompatible.continuousWithinAt {c c' : RootChart M} {z : M} (h : IsCompatible L c c' z)
    {s : Set M} (hs : ContinuousWithinAt c'.root s z) : ContinuousWithinAt c.root s z := by
  obtain ⟨Q, hQ⟩ := h.exists_tendsto
  have hz : Tendsto c.root (pure z) (𝓝 (Q (c'.root z))) :=
    hQ _ _ (pure_le_nhds z) (tendsto_pure_nhds _ z)
  rw [ContinuousWithinAt, tendsto_nhds_unique (tendsto_pure_nhds c.root z) hz]
  exact hQ _ _ nhdsWithin_le_nhds hs

/-- The flips of an atlas may be read off in one chart at each point. -/
lemma IsFlipSet.of_forall_exists (hA : IsRootAtlas L A) (hsub : (J : Set M) ⊆ L.image)
    (h : ∀ z ∈ L.image, ∃ c ∈ A, z ∈ c.domain ∧
      (z ∉ J → ContinuousWithinAt c.root L.image z) ∧
      (z ∈ J → ∀ b, ¬Tendsto c.root (𝓝[L.image \ {z}] z) (𝓝 b))) :
    IsFlipSet L A J := by
  refine ⟨hsub, fun c hc z hz hzL hzJ => ?_, fun c hc z hz hzJ b hb => ?_⟩
  · obtain ⟨c', hc', hz', hcont, -⟩ := h z hzL
    exact (hA.isCompatible c hc c' hc' z hz hz').continuousWithinAt (hcont hzJ)
  · obtain ⟨c', hc', hz', -, hno⟩ := h z (hsub hzJ)
    obtain ⟨Q, hQ⟩ := (hA.isCompatible c' hc' c hc z hz' hz).exists_tendsto
    exact hno hzJ _ (hQ _ _ nhdsWithin_le_nhds hb)

/-- A further compatible chart has the same flips. -/
lemma IsFlipSet.insert {c : RootChart M} (hJ : IsFlipSet L A J) (hA : IsRootAtlas L A)
    (hA' : IsRootAtlas L (insert c A)) : IsFlipSet L (insert c A) J := by
  refine .of_forall_exists hA' hJ.subset fun z hz => ?_
  obtain ⟨c', hc', hz'⟩ := hA.exists_mem z
  exact ⟨c', mem_insert_of_mem c hc', hz', fun h => hJ.continuousWithinAt c' hc' z hz' hz h,
    hJ.not_tendsto c' hc' z hz'⟩

/-- A chart with the signs of its choices changed by a function of the point. -/
def RootChart.relabel (c : RootChart M) (ε : M → Circle) : RootChart M :=
  { c with root := fun y => ε y * c.root y }

lemma IsRootAtlas.relabel (hA : IsRootAtlas L A) {ε : M → Circle} (hε : ∀ z, ε z ^ 2 = 1) :
    IsRootAtlas L ((fun c => c.relabel ε) '' A) := by
  refine ⟨?_, fun z => ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    have h := hA.isRootChart c hc
    refine ⟨h.contMDiffOn, h.fn_eq_zero_iff, h.surjective, fun z hz hzL => ?_, fun p hp hpz => ?_⟩
    · exact (mul_pow _ _ _).trans (by rw [hε, one_mul]; exact h.root_sq z hz hzL)
    · exact (mul_pow _ _ _).trans (by rw [hε, one_mul]; exact h.root_sq_framing p hp hpz)
  · obtain ⟨c, hc, hz⟩ := hA.exists_mem z
    exact ⟨_, mem_image_of_mem _ hc, hz⟩
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ z hz hz'
    obtain ⟨Q, hodd, hlift, hlim⟩ := hA.isCompatible c hc c' hc' z hz hz'
    refine ⟨Q, hodd, hlift, hlim.congr fun y => ?_⟩
    show _ = ε y * c.root y * (Q (ε y * c'.root y))⁻¹
    rcases circle_eq_one_or_eq_neg_one (hε y) with e | e <;> simp [e, hodd, inv_neg]

section Finite

variable [T2Space M]

lemma nhdsWithin_image_neBot {z : M} (hz : z ∈ L.image) : (𝓝[L.image \ {z}] z).NeBot := by
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hz
  exact map_curve_nhdsWithin_ne L i t ▸ map_neBot

/-- Off a finite set of points a punctured neighbourhood avoids. -/
lemma eventually_notMem_finset (D : Finset M) (z : M) (s : Set M) :
    ∀ᶠ y in 𝓝[s \ {z}] z, y ∉ D := by
  classical
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((D.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds
        (by simp : z ∈ ((D.erase z : Set M))ᶜ))]
    with y hy hy' h
  exact hy' (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hy.2, h⟩))

lemma continuousAt_comp_curve {f : M → Circle} {i : Fin L.numComponents} {u : ℝ}
    (h : ContinuousWithinAt f L.image (L.curve i u)) : ContinuousAt (f ∘ L.curve i) u := by
  rw [ContinuousWithinAt, ← map_curve_nhds, tendsto_map'_iff] at h
  exact h

lemma eventually_continuousAt_comp_curve {f : M → Circle} {i : Fin L.numComponents} {t : ℝ}
    (D : Finset M) {W : Set M} (hW : W ∈ 𝓝 (L.curve i t))
    (h : ∀ y ∈ L.image, y ∈ W → y ∉ D → ContinuousWithinAt f L.image y) :
    ∀ᶠ u in 𝓝[≠] t, ContinuousAt (f ∘ L.curve i) u := by
  have h1 : ∀ᶠ u in 𝓝[≠] t, L.curve i u ∉ D := by
    have := eventually_notMem_finset D (L.curve i t) L.image
    rwa [← map_curve_nhdsWithin_ne, eventually_map] at this
  filter_upwards [h1, ((L.contMDiff_curve i).continuous.continuousAt.eventually_mem hW).filter_mono
    nhdsWithin_le_nhds] with u hu hu'
  exact continuousAt_comp_curve (h _ (curve_mem_image L i u) hu' hu)

/-- Round the components the signs of the jumps of a map with square one multiply to one. -/
theorem prod_jumpSign_link {ε : M → Circle} (hε : ∀ z, ε z ^ 2 = 1) (D : Finset M)
    (hD : (D : Set M) ⊆ L.image)
    (hc : ∀ z ∈ L.image, z ∉ D → ContinuousWithinAt ε L.image z) :
    ∏ z ∈ D, jumpSign ε (𝓝[L.image \ {z}] z) = 1 := by
  classical
  have hex : ∀ z : D, ∃ i, ∃ t, L.curve i t = z.1 := fun z =>
    FramedLink.mem_image.1 (hD z.2)
  choose g t₀ hg using hex
  rw [← Finset.prod_coe_sort, ← Finset.prod_fiberwise Finset.univ g]
  refine Finset.prod_eq_one fun i _ => ?_
  have hinj : ∀ c : ℝ, InjOn (L.curve i) (Ico c (c + 1)) := fun c u hu v hv he => by
    obtain ⟨-, k, hk⟩ := L.isFramedLinkBand.injective i i u v he
    have hk1 : (-1 : ℝ) < k := by linarith [hu.2, hv.1]
    have hk2 : (k : ℝ) < 1 := by linarith [hu.1, hv.2]
    obtain rfl : k = 0 := by
      have a : (-1 : ℤ) < k := by exact_mod_cast hk1
      have b : k < 1 := by exact_mod_cast hk2
      omega
    simp [hk]
  obtain ⟨c, hc₀⟩ : ∃ c, L.curve i c ∉ D := by
    obtain ⟨y, ⟨c, -, rfl⟩, hy⟩ :=
      (((Ico_infinite zero_lt_one).image (zero_add (1 : ℝ) ▸ hinj 0)).sdiff D.finite_toSet).nonempty
    exact ⟨c, hy⟩
  have hfin : (Ioo c (c + 1) ∩ L.curve i ⁻¹' D).Finite :=
    Finite.of_finite_image (D.finite_toSet.subset (by rintro _ ⟨u, hu, rfl⟩; exact hu.2))
      ((hinj c).mono (inter_subset_left.trans Ioo_subset_Ico_self))
  have hend : L.curve i (c + 1) = L.curve i c := L.periodic_curve i c
  have hprod := prod_jumpSign (e := ε ∘ L.curve i) (fun u => hε _) hfin.toFinset c (c + 1)
    (by linarith) (fun u hu => (hfin.mem_toFinset.1 hu).1) fun u hu hnot =>
      continuousAt_comp_curve (hc _ (curve_mem_image L i u) fun hmem => hnot (hfin.mem_toFinset.2
        ⟨⟨hu.1.lt_of_ne fun e => hc₀ (by rwa [e]),
          hu.2.lt_of_ne fun e => hc₀ (by rwa [← hend, ← e])⟩, hmem⟩))
  rw [comp_apply, comp_apply, hend, ← sq, hε] at hprod
  rw [← hprod]
  refine (Finset.prod_bij (fun u hu => (⟨L.curve i u, (hfin.mem_toFinset.1 hu).2⟩ : D))
    (fun u hu => ?_) (fun u hu v hv e => ?_) (fun z hz => ?_) fun u hu => ?_).symm
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    let z : D := ⟨L.curve i u, (hfin.mem_toFinset.1 hu).2⟩
    exact (L.isFramedLinkBand.injective (g z) i (t₀ z) u (hg z)).1
  · exact hinj c (Ioo_subset_Ico_self (hfin.mem_toFinset.1 hu).1)
      (Ioo_subset_Ico_self (hfin.mem_toFinset.1 hv).1) (congrArg Subtype.val e)
  · obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hz
    obtain ⟨u, hu, he⟩ := (L.periodic_curve (g z)).exists_mem_Ico one_pos (t₀ z) c
    have hzu : L.curve (g z) u = z.1 := he.symm.trans (hg z)
    have hne : u ≠ c := fun e => hc₀ (by rw [← e, hzu]; exact z.2)
    exact ⟨u, hfin.mem_toFinset.2 ⟨⟨hu.1.lt_of_ne' hne, hu.2⟩, by simp [hzu]⟩, Subtype.ext hzu⟩
  · show _ = jumpSign ε _
    rw [← map_curve_nhdsWithin_ne, jumpSign_map]

open Classical in
/-- Changing signs by a function that is continuous along the link off a finite set keeps the
parity of the flips, once its values at finitely many points are adjusted. -/
theorem IsRootAtlas.exists_relabel [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3)
    (hA : IsRootAtlas L A) (hJ : IsFlipSet L A J) {ε : M → Circle} (hε : ∀ z, ε z ^ 2 = 1)
    {D : Finset M} (hD : ∀ z ∈ L.image, z ∉ D → ContinuousWithinAt ε L.image z) :
    ∃ (ε' : M → Circle) (J' : Finset M), (∀ z, ε' z ^ 2 = 1) ∧
      (∀ z, z ∉ D ∪ J → ε' z = ε z) ∧ (∀ z, z ∉ L.image → ε' z = ε z) ∧ J' ⊆ D ∪ J ∧
      IsRootAtlas L ((fun c => c.relabel ε') '' A) ∧
      IsFlipSet L ((fun c => c.relabel ε') '' A) J' ∧ (-1 : ℤˣ) ^ J'.card = (-1) ^ J.card := by
  choose c hc hzc using hA.exists_mem
  let l : M → Filter M := fun z => 𝓝[L.image \ {z}] z
  let f : M → M → Circle := fun z y => ε y * (c z).root y
  let S : Finset M := (D ∪ J).filter (· ∈ L.image)
  have hS : ∀ z ∈ L.image, z ∉ S → z ∉ D ∧ z ∉ J := fun z hz h =>
    ⟨fun h' => h (Finset.mem_filter.2 ⟨Finset.mem_union_left _ h', hz⟩),
      fun h' => h (Finset.mem_filter.2 ⟨Finset.mem_union_right _ h', hz⟩)⟩
  let ε' : M → Circle := fun z =>
    if h : z ∈ S ∧ ∃ b, Tendsto (f z) (l z) (𝓝 b) then h.2.choose / (c z).root z else ε z
  have hcont : ∀ z, ∀ y ∈ L.image, y ∈ (c z).domain → y ∉ S →
      ContinuousWithinAt (f z) L.image y := fun z y hy hyd hyS =>
    (hD y hy (hS y hy hyS).1).mul
      (hJ.continuousWithinAt _ (hc z) y hyd hy (hS y hy hyS).2)
  have hε' : ∀ z, ε' z ^ 2 = 1 := fun z => by
    simp only [ε']
    split_ifs with h
    · have hzL : z ∈ L.image := (Finset.mem_filter.1 h.1).2
      have := nhdsWithin_image_neBot hzL
      have hsq : Tendsto (fun y => (c z).root y ^ 2) (l z) (𝓝 ((c z).root z ^ 2)) :=
        ((hA.isRootChart _ (hc z)).continuousWithinAt_root_sq hE (hzc z) hzL).mono sdiff_subset
      have h2 : Tendsto (fun y => (c z).root y ^ 2) (l z) (𝓝 (h.2.choose ^ 2)) :=
        (h.2.choose_spec.pow 2).congr fun y => by simp only [f, mul_pow, hε, one_mul]
      rw [div_pow, tendsto_nhds_unique h2 hsq, div_self']
    · exact hε z
  have hoff : ∀ z, z ∉ S → ε' z = ε z := fun z hz => dif_neg fun h => hz h.1
  have hnear : ∀ z, ∀ᶠ y in l z, ε' y * (c z).root y = f z y := fun z => by
    filter_upwards [eventually_notMem_finset S z L.image] with y hy
    rw [hoff y hy]
  let J' : Finset M := S.filter fun z => jumpSign (f z) (l z) = -1
  have hA' := hA.relabel hε'
  refine ⟨ε', J', hε', fun z hz => hoff z fun h => hz (Finset.mem_filter.1 h).1,
    fun z hz => hoff z fun h => hz (Finset.mem_filter.1 h).2,
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), hA',
    IsFlipSet.of_forall_exists hA' (fun z hz => (Finset.mem_filter.1
      (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).1).2) fun z hzL => ?_, ?_⟩
  · refine ⟨_, mem_image_of_mem _ (hc z), hzc z, fun hz => ?_, fun hz b hb => ?_⟩
    · show ContinuousWithinAt (fun y => ε' y * (c z).root y) L.image z
      rw [← continuousWithinAt_sdiff_self]
      have key : ∀ b, Tendsto (f z) (l z) (𝓝 b) → ε' z * (c z).root z = b →
          ContinuousWithinAt (fun y => ε' y * (c z).root y) (L.image \ {z}) z := fun b hb e => by
        rw [ContinuousWithinAt, e]
        exact hb.congr' ((hnear z).mono fun y hy => hy.symm)
      by_cases hzS : z ∈ S
      · have hlim : ∃ b, Tendsto (f z) (l z) (𝓝 b) := jumpSign_eq_one_iff.1
          ((jumpSign_eq_one_or _ _).resolve_right fun h => hz (Finset.mem_filter.2 ⟨hzS, h⟩))
        refine key _ hlim.choose_spec ?_
        simp only [ε', dif_pos (And.intro hzS hlim)]
        exact div_mul_cancel _ _
      · exact key _ ((hcont z z hzL (hzc z) hzS).mono sdiff_subset) (by rw [hoff z hzS])
    · refine neg_one_ne_one_circle ?_
      rw [← (Finset.mem_filter.1 hz).2]
      exact jumpSign_of_tendsto (hb.congr' (hnear z))
  · have hmul : ∀ z ∈ S, jumpSign (f z) (l z) =
        jumpSign ε (l z) * jumpSign (c z).root (l z) := fun z hz => by
      obtain ⟨i, t, hit⟩ := FramedLink.mem_image.1 (Finset.mem_filter.1 hz).2
      obtain rfl : z = L.curve i t := hit.symm
      simp only [l, ← map_curve_nhdsWithin_ne, jumpSign_map]
      exact jumpSign_mul (fun u => hε _)
        (eventually_continuousAt_comp_curve D univ_mem fun y hy _ h => hD y hy h)
        (by
          have := (hA.isRootChart _ (hc (L.curve i t))).continuousWithinAt_root_sq hE (hzc _)
            (curve_mem_image L i t)
          rw [ContinuousWithinAt, ← map_curve_nhds, tendsto_map'_iff] at this
          exact this)
        (eventually_continuousAt_comp_curve J ((c _).domain.isOpen.mem_nhds (hzc _))
          fun y hy hyd h => hJ.continuousWithinAt _ (hc _) y hyd hy h)
    have hJr : ∀ z ∈ S, jumpSign (c z).root (l z) = if z ∈ J then -1 else 1 := fun z hz => by
      split_ifs with h
      · exact if_neg fun ⟨b, hb⟩ => hJ.not_tendsto _ (hc z) z (hzc z) h b hb
      · exact jumpSign_of_tendsto ((hJ.continuousWithinAt _ (hc z) z (hzc z)
          (Finset.mem_filter.1 hz).2 h).mono sdiff_subset)
    have h1 : ∏ z ∈ S, jumpSign (f z) (l z) = (-1) ^ J.card := by
      rw [Finset.prod_congr rfl hmul, Finset.prod_mul_distrib, prod_jumpSign_link hε S
        (fun z hz => (Finset.mem_filter.1 hz).2) (fun z hz h => hD z hz (hS z hz h).1), one_mul,
        Finset.prod_congr rfl hJr, ← Finset.prod_filter, Finset.prod_const]
      congr 2
      ext z
      exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_union_right _ h, hJ.subset h⟩, h⟩⟩
    have h2 : ∏ z ∈ S, jumpSign (f z) (l z) = (-1) ^ J'.card := by
      have hite : ∀ z ∈ S, jumpSign (f z) (l z) =
          if jumpSign (f z) (l z) = -1 then -1 else 1 := fun z _ => by
        rcases jumpSign_eq_one_or (f z) (l z) with h | h <;>
          simp [h, neg_one_ne_one_circle.symm]
      rw [Finset.prod_congr rfl hite, ← Finset.prod_filter, Finset.prod_const]
    have h3 : ((-1 : ℂ)) ^ J'.card = (-1) ^ J.card := by
      simpa using congrArg (fun u : Circle => (u : ℂ)) (h2.symm.trans h1)
    have hiff : Even J'.card ↔ Even J.card := by
      rw [← neg_one_pow_eq_one_iff_even (R := ℂ) (by norm_num), h3,
        neg_one_pow_eq_one_iff_even (by norm_num)]
    rcases Nat.even_or_odd J'.card with h | h
    · rw [h.neg_one_pow, (hiff.1 h).neg_one_pow]
    · rw [h.neg_one_pow, (Nat.not_even_iff_odd.1 fun h' => Nat.not_odd_iff_even.2 (hiff.2 h') h)
        |>.neg_one_pow]

end Finite

end Canon.Skein
