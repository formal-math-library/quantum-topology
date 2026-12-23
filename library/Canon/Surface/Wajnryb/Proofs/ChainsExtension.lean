/-
A homeomorphism carrying one full chain onto another.
-/
import Canon.Surface.Wajnryb.Proofs.ChainsPlumbing
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Extending the map between plumbed strips

Two chains of equally many curves with plumbed strips have neighbourhoods carried onto one another
by the map of the strips.  When both complements are planes, the part of a plane far out lies in
the neighbourhood, and by the Schoenflies theorem the map extends over the disc left out.  So an
orientation-preserving homeomorphism carries the one chain onto the other, parameter by parameter.

## Main results

* `Surface.exists_homeomorph_plane_extension`: extending a map given far out in the plane.
* `Surface.ChainPlumbing.exists_homeomorph`: the homeomorphism.
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Surface

/-- An embedding of the outer part of the plane with closed unbounded image extends to a
homeomorphism of the plane, which carries the disc onto what is left. -/
theorem exists_homeomorph_plane_extension {R : ℝ} (hR : 0 < R) {q : ℂ → ℂ} {V : Set ℂ}
    (hAV : {z : ℂ | R ≤ ‖z‖} ⊆ V) (hc : ContinuousOn q V) (hi : InjOn q V)
    (hclosed : IsClosed (q '' {z : ℂ | R ≤ ‖z‖}))
    (hunb : ¬ Bornology.IsBounded (q '' {z : ℂ | R ≤ ‖z‖})) :
    ∃ G : ℂ ≃ₜ ℂ, EqOn G q (sphere 0 R) ∧ G '' ball 0 R = (q '' {z : ℂ | R ≤ ‖z‖})ᶜ := by
  set A : Set ℂ := {z : ℂ | R ≤ ‖z‖}
  set J' := q '' sphere 0 R
  have hsA : sphere (0 : ℂ) R ⊆ A := fun z hz => (mem_sphere_zero_iff_norm.1 hz).ge
  have hOA : (closedBall (0 : ℂ) R)ᶜ ⊆ A := fun z hz => by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
    exact hz.le
  have hsplit : A = sphere (0 : ℂ) R ∪ (closedBall (0 : ℂ) R)ᶜ := by
    ext z
    simp only [A, mem_ofPred_eq, mem_union, mem_sphere_zero_iff_norm, mem_compl_iff,
      mem_closedBall_zero_iff, not_le]
    exact ⟨fun h => h.eq_or_lt.imp Eq.symm id, fun h => h.elim (fun e => e.ge) le_of_lt⟩
  have hJ : Jordan.IsJordanCurve (sphere (0 : ℂ) R) :=
    ⟨fun u => (R : ℂ) * u, by fun_prop, fun u v h => Subtype.ext
      (mul_left_cancel₀ (by exact_mod_cast hR.ne') h), by
      ext z
      simp only [mem_range, mem_sphere_zero_iff_norm]
      constructor
      · rintro ⟨u, rfl⟩; simp [abs_of_pos hR, Circle.norm_coe]
      · intro hz
        refine ⟨⟨z / R, mem_sphere_zero_iff_norm.2 ?_⟩, mul_div_cancel₀ z (by exact_mod_cast hR.ne')⟩
        simp [hz, abs_of_pos hR, div_self hR.ne']⟩
  have hJ' : Jordan.IsJordanCurve J' := by
    obtain ⟨γ, hγ, hγi, hγr⟩ := hJ
    refine ⟨q ∘ γ, hc.comp_continuous hγ fun u => hAV (hsA (hγr ▸ mem_range_self u)),
      fun u v h => hγi (hi (hAV (hsA (hγr ▸ mem_range_self u))) (hAV (hsA (hγr ▸ mem_range_self v))) h),
      by rw [range_comp, hγr]⟩
  obtain ⟨G, hG⟩ := Jordan.exists_homeomorph_plane hJ hJ' (hc.mono (hsA.trans hAV))
    (hi.mono (hsA.trans hAV)) rfl
  have hout : ∀ O : Set ℂ, IsOpen O → IsPreconnected O → Disjoint O J' → IsClosed (O ∪ J') →
      ¬ Bornology.IsBounded O → O = Jordan.outside J' := by
    intro O hO hOc hd hcl hb
    have hsub : O ⊆ Jordan.outside J' := fun a ha => ⟨disjoint_left.1 hd ha, fun hbd =>
      hb (hbd.subset (hOc.subset_connectedComponentIn ha fun b hb' => disjoint_left.1 hd hb'))⟩
    refine hsub.antisymm ((Jordan.isPreconnected_outside hJ'.isCompact).subset_left_of_subset_union
      hO hcl.isOpen_compl (disjoint_compl_right.mono_left subset_union_left) (fun a ha => ?_) ?_)
    · by_cases h : a ∈ O
      · exact .inl h
      · exact .inr fun hu => hu.elim h ha.1
    · obtain ⟨a, ha⟩ : O.Nonempty := nonempty_iff_ne_empty.2 fun h => hb (by simp [h])
      exact ⟨a, hsub ha, ha⟩
  have hbd : Bornology.IsBounded J' := hJ'.isCompact.isBounded
  have e1 : q '' (closedBall (0 : ℂ) R)ᶜ = Jordan.outside J' := by
    refine hout _ (Canon.isOpen_image_of_planeCharts Canon.hasPlaneCharts_plane
      Canon.hasPlaneCharts_plane isClosed_closedBall.isOpen_compl (hc.mono (hOA.trans hAV))
      (hi.mono (hOA.trans hAV))) ((Jordan.isPreconnected_compl_closedBall 0 R).image _
      (hc.mono (hOA.trans hAV))) ?_ ?_ fun hb => hunb ?_
    · refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
      exact hz (hi (hAV (hsA hw)) (hAV (hOA hz)) h ▸ sphere_subset_closedBall hw)
    · rw [union_comm, ← image_union, ← hsplit]
      exact hclosed
    · rw [hsplit, image_union]
      exact hbd.union hb
  have hGs : G '' sphere 0 R = J' := image_congr hG
  have e2 : G '' (closedBall (0 : ℂ) R)ᶜ = Jordan.outside J' := by
    refine hout _ (G.isOpenMap _ isClosed_closedBall.isOpen_compl)
      ((Jordan.isPreconnected_compl_closedBall 0 R).image _ G.continuous.continuousOn) ?_ ?_
      fun hb => ?_
    · rw [← hGs]
      exact disjoint_image_of_injective G.injective
        (disjoint_compl_left.mono_right sphere_subset_closedBall)
    · rw [← hGs, union_comm, ← image_union, ← hsplit]
      exact G.isClosedMap _ (isClosed_le continuous_const continuous_norm)
    · have hu : Bornology.IsBounded (univ : Set ℂ) := by
        rw [show (univ : Set ℂ) = G '' (closedBall 0 R) ∪ G '' (closedBall 0 R)ᶜ by
          rw [← image_union, union_compl_self, image_univ, G.surjective.range_eq]]
        exact ((isCompact_closedBall _ _).image G.continuous).isBounded.union hb
      obtain ⟨C, hC⟩ := hu.exists_norm_le
      have := hC ((|C| + 1 : ℝ) : ℂ) (mem_univ _)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
      exact this.not_gt (lt_add_of_le_of_pos (le_abs_self C) zero_lt_one)
  have hGA : G '' A = q '' A := by
    rw [hsplit, image_union, image_union, hGs, e1, e2]
  refine ⟨G, hG, ?_⟩
  rw [← hGA, ← G.image_compl]
  congr 1
  ext z
  simp [A]

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) 1 S'] {o : Manifold.Orientation (𝓡 2) S} {o' : Manifold.Orientation (𝓡 2) S'}
  {c : ℕ → Set S} {c' : ℕ → Set S'} {n : ℕ}

namespace ChainPlumbing

variable (P : ChainPlumbing o c n) (P' : ChainPlumbing o' c' n) {δ : ℝ}

/-- The union of the strips of height less than `δ`. -/
def nbhd (δ : ℝ) : Set S :=
  ⋃ i ∈ Finset.Icc 1 n, P.strip i '' {z | |z.im| < δ}

/-- A strip is injective near each of its points of height less than one. -/
theorem exists_injOn (i : ℕ) {z : ℂ} (hz : |z.im| < 1) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ InjOn (P.strip i) U := by
  refine ⟨{w | |w.re - z.re| < 1 / 4 ∧ |w.im| < 1},
    (isOpen_lt (by fun_prop : Continuous fun w : ℂ => |w.re - z.re|) continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous fun w : ℂ => |w.im|) continuous_const),
    ⟨by simp, hz⟩, fun v hv w hw h => ?_⟩
  obtain ⟨k, rfl⟩ := P.injective_mod i v w hv.2.le hw.2.le h
  have h2 := hw.1
  simp only [Complex.add_re, Complex.intCast_re] at h2
  have hlt : |(k : ℝ)| < 1 :=
    abs_lt.2 ⟨by linarith [abs_lt.1 hv.1, abs_lt.1 h2], by linarith [abs_lt.1 hv.1, abs_lt.1 h2]⟩
  obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  simp

/-- A strip carries open sets of height less than one to open sets. -/
theorem isOpen_image (hX : Canon.HasPlaneCharts S) (i : ℕ) {W : Set ℂ} (hW : IsOpen W)
    (hW1 : W ⊆ {z | |z.im| < 1}) : IsOpen (P.strip i '' W) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨U, hU, hzU, hUi⟩ := P.exists_injOn i (hW1 hz)
  exact ⟨P.strip i '' (W ∩ U), image_mono inter_subset_left,
    Canon.isOpen_image_of_planeCharts Canon.hasPlaneCharts_plane hX (hW.inter hU)
      (P.continuous i).continuousOn (hUi.mono inter_subset_right), z, ⟨hz, hzU⟩, rfl⟩

/-- Two strips of one chain which give one point give one point in the other chain as well. -/
theorem strip_eq_strip (hδ : δ ≤ P.width) (hδ' : δ ≤ P'.width)
    {i j : ℕ} (hi : i ∈ Finset.Icc 1 n) (hj : j ∈ Finset.Icc 1 n) {p q : ℂ} (hp : |p.im| < δ)
    (hq : |q.im| < δ) (h : P.strip i p = P.strip j q) : P'.strip i p = P'.strip j q := by
  wlog hij : i ≤ j generalizing i j p q
  · exact (this hj hi hq hp h.symm (le_of_not_ge hij)).symm
  rw [Finset.mem_Icc] at hi hj
  rcases hij.eq_or_lt with rfl | hlt
  · obtain ⟨k, rfl⟩ := P.injective_mod i p q
      (by linarith [P.width_le]) (by linarith [P.width_le]) h
    rw [P'.periodic]
  · obtain ⟨rfl, z, a, b, hzr, -, rfl, rfl⟩ :=
      P.overlap i j hi.1 hlt hj.2 p q (hp.trans_le hδ) (hq.trans_le hδ) h
    simp at hp hq
    rw [P'.periodic, P'.periodic]
    exact (P'.cross i hi.1 hj.2 z (hp.trans_le hδ') (hq.trans_le hδ')).symm

variable [T2Space S] [CompactSpace S] [ConnectedSpace S] [T2Space S']

/-- **A homeomorphism between full chains.** Two chains with plumbed strips whose complements are
planes are carried onto one another, parameter by parameter, by a homeomorphism preserving
orientation. -/
theorem exists_homeomorph (hn : 1 ≤ n) (hX : Canon.HasPlaneCharts S)
    (hU : Nonempty (ℂ ≃ₜ ↥(⋃ i ∈ Finset.Icc 1 n, c i)ᶜ))
    (hU' : Nonempty (ℂ ≃ₜ ↥(⋃ i ∈ Finset.Icc 1 n, c' i)ᶜ)) :
    ∃ h : S ≃ₜ S', o.HomeomorphPreserves o' h ∧
      ∀ i, 1 ≤ i → i ≤ n → ∀ x : ℝ, h (P.strip i x) = P'.strip i x := by
  classical
  obtain ⟨e⟩ := hU
  obtain ⟨e'⟩ := hU'
  set δ := min P.width P'.width
  have hδ : 0 < δ := lt_min P.width_pos P'.width_pos
  have hδ1 : δ < 1 := lt_of_le_of_lt ((min_le_left _ _).trans P.width_le) (by norm_num)
  set N := P.nbhd δ
  set band : Set ℂ := {z | |z.im| < δ}
  have hband : IsOpen band :=
    isOpen_lt (by fun_prop : Continuous fun w : ℂ => |w.im|) continuous_const
  have hband1 : band ⊆ {z | |z.im| < 1} := fun z hz => lt_trans hz hδ1
  have hmemN : ∀ {x}, x ∈ N ↔ ∃ i ∈ Finset.Icc 1 n, ∃ z ∈ band, P.strip i z = x := fun {x} => by
    simp [N, nbhd, band]
  obtain ⟨f, hf⟩ : ∃ f : S → S', ∀ i ∈ Finset.Icc 1 n, ∀ z ∈ band,
      f (P.strip i z) = P'.strip i z := by
    have hne : Nonempty S' := ⟨P'.strip 1 0⟩
    refine ⟨fun x => if hx : ∃ i ∈ Finset.Icc 1 n, ∃ z ∈ band, P.strip i z = x then
      P'.strip hx.choose hx.choose_spec.2.choose else Classical.arbitrary S',
      fun i hi z hz => ?_⟩
    have hx : ∃ i' ∈ Finset.Icc 1 n, ∃ z' ∈ band, P.strip i' z' = P.strip i z :=
      ⟨i, hi, z, hz, rfl⟩
    simp only [dif_pos hx]
    exact P.strip_eq_strip P' (min_le_left _ _) (min_le_right _ _) hx.choose_spec.1 hi
      hx.choose_spec.2.choose_spec.1 hz hx.choose_spec.2.choose_spec.2
  have hfi : InjOn f N := by
    intro x hx y hy h
    obtain ⟨i, hi, z, hz, rfl⟩ := hmemN.1 hx
    obtain ⟨j, hj, w, hw, rfl⟩ := hmemN.1 hy
    rw [hf i hi z hz, hf j hj w hw] at h
    exact P'.strip_eq_strip P (min_le_right _ _) (min_le_left _ _) hi hj hz hw h
  have hNo : IsOpen N := isOpen_biUnion fun i _ => P.isOpen_image hX i hband hband1
  have hfc : ContinuousOn f N := by
    refine (continuousOn_open_iff hNo).2 fun V hV => ?_
    have : N ∩ f ⁻¹' V = ⋃ i ∈ Finset.Icc 1 n, P.strip i '' (band ∩ P'.strip i ⁻¹' V) := by
      ext x
      simp only [mem_iUnion, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨hxN, hxV⟩
        obtain ⟨i, hi, z, hz, rfl⟩ := hmemN.1 hxN
        exact ⟨i, hi, z, ⟨hz, hf i hi z hz ▸ hxV⟩, rfl⟩
      · rintro ⟨i, hi, z, ⟨hz, hzV⟩, rfl⟩
        exact ⟨hmemN.2 ⟨i, hi, z, hz, rfl⟩, (hf i hi z hz).symm ▸ hzV⟩
    rw [this]
    exact isOpen_biUnion fun i _ => P.isOpen_image hX i (hband.inter (hV.preimage (P'.continuous i)))
      (inter_subset_left.trans hband1)
  set Γ := ⋃ i ∈ Finset.Icc 1 n, c i
  set Γ' := ⋃ i ∈ Finset.Icc 1 n, c' i
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ band := fun x => by simp [band, hδ]
  have hΓN : Γ ⊆ N := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
    obtain ⟨h1, hin⟩ := Finset.mem_Icc.1 hi
    rw [← P.range_core i h1 hin] at hxi
    obtain ⟨t, rfl⟩ := hxi
    exact hmemN.2 ⟨i, hi, t, hreal t, rfl⟩
  have hfΓ : f '' Γ = Γ' := by
    simp only [Γ, Γ', image_iUnion₂]
    refine iUnion₂_congr fun i hi => ?_
    obtain ⟨h1, hin⟩ := Finset.mem_Icc.1 hi
    rw [← P.range_core i h1 hin, ← P'.range_core i h1 hin, ← range_comp]
    exact congrArg range (funext fun t => hf i hi t (hreal t))
  have hper : ∀ i, Function.Periodic (fun x : ℝ => P.strip i x) 1 := fun i x => by
    simpa using P.periodic i x 1
  have hper' : ∀ i, Function.Periodic (fun x : ℝ => P'.strip i x) 1 := fun i x => by
    simpa using P'.periodic i x 1
  have hΓ : IsCompact Γ := Finset.isCompact_biUnion _ fun i hi => by
    rw [← P.range_core i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2,
      ← (hper i).image_Icc one_pos 0]
    exact isCompact_Icc.image ((P.continuous i).comp Complex.continuous_ofReal)
  have hΓ' : IsCompact Γ' := Finset.isCompact_biUnion _ fun i hi => by
    rw [← P'.range_core i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2,
      ← (hper' i).image_Icc one_pos 0]
    exact isCompact_Icc.image ((P'.continuous i).comp Complex.continuous_ofReal)
  set j : ℂ → S := fun z => (e z : S)
  set j' : ℂ → S' := fun z => (e' z : S')
  have hj : IsOpenEmbedding j :=
    hΓ.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hj' : IsOpenEmbedding j' :=
    hΓ'.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp e'.isOpenEmbedding
  have hjr : range j = Γᶜ := by
    rw [show j = Subtype.val ∘ e from rfl, range_comp, e.surjective.range_eq, image_univ,
      Subtype.range_coe]
  have hj'r : range j' = Γ'ᶜ := by
    rw [show j' = Subtype.val ∘ e' from rfl, range_comp, e'.surjective.range_eq, image_univ,
      Subtype.range_coe]
  -- the plane outside a big disc lies in the neighbourhood
  obtain ⟨R, hR, hK⟩ : ∃ R, 0 < R ∧ j ⁻¹' Nᶜ ⊆ ball 0 R := by
    have hKc : IsCompact (j ⁻¹' Nᶜ) := hj.isInducing.isCompact_iff.2 (by
      rw [image_preimage_eq_inter_range, hjr, inter_eq_left.2 (compl_subset_compl.2 hΓN)]
      exact hNo.isClosed_compl.isCompact)
    obtain ⟨R, hR, hK⟩ := hKc.isBounded.subset_ball_lt 0 0
    exact ⟨R, hR, hK⟩
  set A : Set ℂ := {z | R ≤ ‖z‖}
  have hA : A ⊆ j ⁻¹' N := fun z hz => by
    by_contra h
    exact absurd (mem_ball_zero_iff.1 (hK h)) (not_lt.2 hz)
  have hoff : ∀ z ∈ j ⁻¹' N, f (j z) ∈ range j' := fun z hz => by
    rw [hj'r, ← hfΓ]
    rintro ⟨x, hx, hxe⟩
    exact (hjr ▸ mem_range_self z : j z ∈ Γᶜ) (hfi (hΓN hx) hz hxe ▸ hx)
  let J' := hj'.toOpenPartialHomeomorph j'
  set q : ℂ → ℂ := fun z => J'.symm (f (j z))
  have hjq : ∀ z ∈ j ⁻¹' N, j' (q z) = f (j z) := fun z hz =>
    IsOpenEmbedding.toOpenPartialHomeomorph_right_inv j' hj' (hoff z hz)
  set M : Set S := (j '' ball 0 R)ᶜ
  have hMc : IsCompact M := (hj.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hM : M = Γ ∪ j '' A := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset ?_ ?_)
    · by_cases hxΓ : x ∈ Γ
      · exact .inl hxΓ
      · obtain ⟨z, rfl⟩ : x ∈ range j := hjr ▸ hxΓ
        exact .inr ⟨z, not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, rfl⟩, rfl⟩
    · rintro x hx ⟨z, -, rfl⟩
      exact (hjr ▸ mem_range_self z : j z ∈ Γᶜ) hx
    · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
      exact not_lt.2 hz (hj.injective hwz ▸ mem_ball_zero_iff.1 hw)
  have hMN : M ⊆ N := hM ▸ union_subset hΓN (image_subset_iff.2 hA)
  have hfM : IsCompact (f '' M) := hMc.image_of_continuousOn (hfc.mono hMN)
  have hqA : j' '' (q '' A) = f '' M \ Γ' := by
    rw [hM, image_union, hfΓ, union_sdiff_left, image_image]
    have : Disjoint (f '' (j '' A)) Γ' := by
      refine disjoint_left.2 ?_
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ h
      exact (hj'r ▸ hoff z (hA hz) : f (j z) ∈ Γ'ᶜ) h
    rw [this.sdiff_eq_left, image_image]
    exact image_congr fun z hz => hjq z (hA hz)
  have hqA' : q '' A = j' ⁻¹' (f '' M) := by
    rw [← preimage_image_eq (q '' A) hj'.injective, hqA, preimage_sdiff,
      show j' ⁻¹' Γ' = ∅ from eq_empty_iff_forall_notMem.2 fun z hz =>
        (hj'r ▸ mem_range_self z : j' z ∈ Γ'ᶜ) hz, sdiff_empty]
  have hqclosed : IsClosed (q '' A) := hqA' ▸ hfM.isClosed.preimage hj'.continuous
  have hqunb : ¬ Bornology.IsBounded (q '' A) := fun hb => by
    have h1 : IsCompact (j' '' (q '' A)) :=
      (isCompact_of_isClosed_isBounded hqclosed hb).image hj'.continuous
    have h2 : IsClosed (j '' A) := by
      have hclos := (hfc.mono hMN).preimage_isClosed_of_isClosed hMc.isClosed h1.isClosed
      have heq : M ∩ f ⁻¹' (j' '' (q '' A)) = j '' A := by
        rw [hqA]
        ext x
        constructor
        · rintro ⟨hx, -, hxΓ⟩
          rw [hM] at hx
          exact hx.resolve_left fun h => hxΓ (hfΓ ▸ mem_image_of_mem f h)
        · rintro ⟨z, hz, rfl⟩
          exact ⟨hM ▸ .inr (mem_image_of_mem j hz), mem_image_of_mem f (hM ▸ .inr
            (mem_image_of_mem j hz)), (hj'r ▸ hoff z (hA hz) : f (j z) ∈ Γ'ᶜ)⟩
      rwa [heq] at hclos
    have hAc : IsCompact A := hj.isInducing.isCompact_iff.2 h2.isCompact
    obtain ⟨C, hC⟩ := hAc.isBounded.exists_norm_le
    have := hC ((|C| + R : ℝ) : ℂ) (by
      show R ≤ ‖((|C| + R : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact le_add_of_nonneg_left (abs_nonneg C))
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    exact this.not_gt (lt_add_of_le_of_pos (le_abs_self C) hR)
  obtain ⟨G, hGs, hGb⟩ := exists_homeomorph_plane_extension hR (q := q) hA
    ((J'.symm.continuousOn).comp (hfc.comp hj.continuous.continuousOn fun z hz => hz)
      fun z hz => by
        show f (j z) ∈ (hj'.toOpenPartialHomeomorph j').target
        rw [hj'.toOpenPartialHomeomorph_target]
        exact hoff z hz)
    (fun a ha b hb h => hj.injective (hfi ha hb (by rw [← hjq a ha, ← hjq b hb, h])))
    hqclosed hqunb
  let J := hj.toOpenPartialHomeomorph j
  let H : S → S' := fun x => if x ∈ M then f x else j' (G (J.symm x))
  have hHj : ∀ z, ‖z‖ ≤ R → H (j z) = j' (G z) := fun z hz => by
    have hJ : J.symm (j z) = z := hj.toOpenPartialHomeomorph_left_inv
    by_cases hm : j z ∈ M
    · have hzs : z ∈ sphere (0 : ℂ) R := mem_sphere_zero_iff_norm.2
        (hz.antisymm (not_lt.1 fun h => hm ⟨z, mem_ball_zero_iff.2 h, rfl⟩))
      have hzA : z ∈ A := (mem_sphere_zero_iff_norm.1 hzs).ge
      simp only [H, if_pos hm]
      rw [hGs hzs, hjq z (hA hzA)]
    · simp only [H, if_neg hm, hJ]
  have hcov : M ∪ j '' closedBall 0 R = univ := eq_univ_of_forall fun x => by
    by_cases hm : x ∈ M
    · exact .inl hm
    · obtain ⟨z, hz, rfl⟩ := not_not.1 hm
      exact .inr ⟨z, ball_subset_closedBall hz, rfl⟩
  have hball : ∀ x ∉ M, ∃ z ∈ ball (0 : ℂ) R, j z = x ∧ H x = j' (G z) ∧
      j' (G z) ∉ f '' M := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := not_not.1 hx
    refine ⟨z, hz, rfl, hHj z (mem_ball_zero_iff.1 hz).le, fun hmem => ?_⟩
    have hGz : G z ∈ (q '' A)ᶜ := hGb ▸ mem_image_of_mem G hz
    exact hGz (hqA' ▸ hmem)
  have hHc : Continuous H := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ((hfc.mono hMN).congr fun x hx => if_pos hx) ?_
      hMc.isClosed ((isCompact_closedBall _ _).image hj.continuous).isClosed
    refine ((hj'.continuous.comp G.continuous).comp_continuousOn
      (J.symm.continuousOn.mono ?_)).congr ?_
    · rintro _ ⟨z, -, rfl⟩
      show j z ∈ (hj.toOpenPartialHomeomorph j).target
      rw [hj.toOpenPartialHomeomorph_target]
      exact mem_range_self z
    · rintro _ ⟨z, hz, rfl⟩
      show H (j z) = j' (G (J.symm (j z)))
      rw [show J.symm (j z) = z from hj.toOpenPartialHomeomorph_left_inv,
        hHj z (mem_closedBall_zero_iff.1 hz)]
  have hHb : Bijective H := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ M <;> by_cases hy : y ∈ M
      · simp only [H, if_pos hx, if_pos hy] at h
        exact hfi (hMN hx) (hMN hy) h
      · obtain ⟨z, -, -, hz, hn'⟩ := hball y hy
        exact absurd (hz ▸ h ▸ ⟨x, hx, (if_pos hx).symm⟩ : j' (G z) ∈ f '' M) hn'
      · obtain ⟨z, -, -, hz, hn'⟩ := hball x hx
        exact absurd (hz ▸ h.symm ▸ ⟨y, hy, (if_pos hy).symm⟩ : j' (G z) ∈ f '' M) hn'
      · obtain ⟨z, -, rfl, hz, -⟩ := hball x hx
        obtain ⟨w, -, rfl, hw, -⟩ := hball y hy
        rw [hz, hw] at h
        rw [G.injective (hj'.injective h)]
    · by_cases hy : y ∈ f '' M
      · obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, if_pos hx⟩
      · have hyΓ : y ∉ Γ' := fun h => hy (image_mono (hM ▸ subset_union_left) (hfΓ ▸ h))
        obtain ⟨w, rfl⟩ : y ∈ range j' := hj'r ▸ hyΓ
        obtain ⟨z, hz, rfl⟩ : w ∈ G '' ball 0 R := hGb.symm ▸ fun hw => hy (hqA' ▸ hw : w ∈ _)
        exact ⟨j z, hHj z (mem_ball_zero_iff.1 hz).le⟩
  let h : S ≃ₜ S' :=
    (show Continuous (Equiv.ofBijective H hHb) from hHc).homeoOfEquivCompactToT2
  have hcore : ∀ i, 1 ≤ i → i ≤ n → ∀ x : ℝ, h (P.strip i x) = P'.strip i x := fun i h1 hin x => by
    have hi : i ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨h1, hin⟩
    have hmem : P.strip i x ∈ M := hM ▸ .inl (mem_iUnion₂.2
      ⟨i, hi, P.range_core i h1 hin ▸ mem_range_self x⟩)
    show H (P.strip i x) = _
    simp only [H, if_pos hmem]
    exact hf i hi x (hreal x)
  refine ⟨h, ?_, hcore⟩
  obtain ⟨U, hU, hU0, hUi⟩ := P.exists_injOn 1 (z := 0) (by simp)
  refine homeomorphPreserves_of_planeSign_eq (G := P.strip 1) hU (P.continuous 1).continuousOn hUi
    hU0 ?_
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), P.strip 1 z ∈ (j '' closedBall 0 R)ᶜ := by
    refine (P.continuous 1).continuousAt.eventually (((isCompact_closedBall _ _).image
      hj.continuous).isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨z, -, hz⟩
    have hΓ0 : P.strip 1 (0 : ℂ) ∈ Γ := mem_iUnion₂.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩,
      P.range_core 1 le_rfl hn ▸ ⟨0, by simp⟩⟩
    exact (hjr ▸ mem_range_self z : j z ∈ Γᶜ) (hz ▸ hΓ0)
  have hev : h ∘ P.strip 1 =ᶠ[𝓝 0] P'.strip 1 := by
    filter_upwards [hnear, hband.mem_nhds (show (0 : ℂ) ∈ band by simp [band, hδ])] with z hz hzb
    have hmem : P.strip 1 z ∈ M := fun ⟨w, hw, hwz⟩ => hz ⟨w, ball_subset_closedBall hw, hwz⟩
    show H (P.strip 1 z) = _
    simp only [H, if_pos hmem]
    exact hf 1 (Finset.mem_Icc.2 ⟨le_rfl, hn⟩) z hzb
  rw [planeSign_congr hev, P.planeSign_eq_one 1 le_rfl hn 0 (by simp),
    P'.planeSign_eq_one 1 le_rfl hn 0 (by simp)]

end ChainPlumbing

end Surface
