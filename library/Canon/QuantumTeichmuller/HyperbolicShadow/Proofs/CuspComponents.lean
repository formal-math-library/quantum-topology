/-
The components over the punctured discs in the universal cover of a punctured surface.
-/
import Canon.Bridge.Proofs.Surface.HomotopicallyAperiodic.SimpleCurve
import Canon.FareySet.IdealTriangulation
import Canon.Lemmas.Covering.LoopLines
import Canon.Lemmas.FareySet.LiftEnds
import Canon.Lemmas.Surface.PuncturedBasis.Basic
import Canon.Lemmas.Surface.SurfaceGroupCentre
import Canon.Lemmas.Surface.TypeCircle
import Mathlib.Analysis.Complex.CoveringMap

/-!
# The cusps of the preimages of punctured discs

Round every puncture of a surface take an open disc.  A component of the preimage of these
punctured discs in the universal cover is the lift of a left half plane, so it runs into one
cusp, and it is the only component that reaches every neighbourhood of this cusp.  A deck
transformation other than the identity preserves at most one component, so a lift of a power of
a homeomorphism that keeps the discs and commutes with it keeps that component.  When the
homeomorphism is homotopically aperiodic, a deck transformation commuting with such a lift does
preserve a component.

## Main results

* `FareySet.IdealTriangulation.component_eq_of_smul_mem`
* `FareySet.IdealTriangulation.image_component_eq_of_smul_mem`
* `FareySet.IdealTriangulation.exists_smul_mem_component`
* `FareySet.IdealTriangulation.injective_circleLift`
-/

open Filter Set Function Topology Metric

noncomputable section

namespace FareySet

/-- The points of `S` that `j` sends into one of the open unit discs. -/
def puncturedDiscs {S Y : Type*} {k : ℕ} (j : S → Y)
    (D : Fin k → EuclideanSpace ℝ (Fin 2) → Y) : Set S :=
  {s | ∃ i v, ‖v‖ < 1 ∧ j s = D i v}

/-- The exponential, as a map from the complex plane to the Euclidean plane. -/
def expPlane (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (Complex.exp z)

/-- The exponential into the Euclidean plane is continuous. -/
theorem continuous_expPlane : Continuous expPlane :=
  Complex.orthonormalBasisOneI.repr.continuous.comp Complex.continuous_exp

/-- The exponential into the Euclidean plane is open. -/
theorem isOpenMap_expPlane : IsOpenMap expPlane :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenMap.comp Complex.isOpenMap_exp

/-- The exponential into the Euclidean plane misses the origin. -/
theorem expPlane_ne_zero (z : ℂ) : expPlane z ≠ 0 := fun h =>
  Complex.exp_ne_zero z (Complex.orthonormalBasisOneI.repr.injective
    (h.trans (map_zero _).symm))

/-- The length of the exponential is the exponential of the real part. -/
theorem norm_expPlane (z : ℂ) : ‖expPlane z‖ = Real.exp z.re := by
  rw [expPlane, LinearIsometryEquiv.norm_map, Complex.norm_exp]

/-- Every vector but the origin is an exponential. -/
theorem exists_expPlane_eq {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ z, expPlane z = v := by
  refine ⟨Complex.log (Complex.orthonormalBasisOneI.repr.symm v), ?_⟩
  rw [expPlane, Complex.exp_log fun h => hv ?_, LinearIsometryEquiv.apply_symm_apply]
  exact Complex.orthonormalBasisOneI.repr.symm.injective (h.trans (map_zero _).symm)

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G C E : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {π : E → S}
  {cusp : C → Filter E} {ι : Type*} {Y : Type*} [TopologicalSpace Y] {k : ℕ} {j : S → Y}
  {D : Fin k → EuclideanSpace ℝ (Fin 2) → Y}

omit [TopologicalSpace S] in
/-- A point of a punctured disc is not at a centre. -/
theorem mem_range_of_ne_zero (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i i' => Disjoint (range (D i)) (range (D i')))
    (hj : range j = (range fun i => D i 0)ᶜ) (i : Fin k) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) : D i v ∈ range j := by
  rw [hj]
  rintro ⟨i', h⟩
  rcases eq_or_ne i' i with rfl | hne
  · exact hv ((hD _).injective h).symm
  · exact disjoint_left.1 (hdisj hne) ⟨0, rfl⟩ ⟨v, h.symm⟩

/-- The complement of the punctured discs is compact. -/
theorem isCompact_compl_puncturedDiscs [CompactSpace Y] (hje : IsOpenEmbedding j)
    (hD : ∀ i, IsOpenEmbedding (D i)) (hj : range j = (range fun i => D i 0)ᶜ) :
    IsCompact (puncturedDiscs j D)ᶜ := by
  let K : Set Y := (⋃ i, D i '' ball 0 1)ᶜ
  have hK : IsCompact K :=
    (isOpen_iUnion fun i => (hD i).isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hKj : K ⊆ range j := fun y hy => by
    rw [hj]
    rintro ⟨i, rfl⟩
    exact hy (mem_iUnion.2 ⟨i, 0, mem_ball_self one_pos, rfl⟩)
  have hset : (puncturedDiscs j D)ᶜ = j ⁻¹' K := by
    ext s
    simp only [K, puncturedDiscs, mem_compl_iff, mem_ofPred_eq, mem_preimage, mem_iUnion,
      mem_image, mem_ball_zero_iff, eq_comm (a := j s)]
  rw [hset]
  exact (hje.isEmbedding.isInducing.isCompact_preimage_iff hKj).2 hK

/-- **A component over the punctured discs is a half plane running into one cusp**, which is
fixed by the deck transformations that preserve the component, and no other component reaches
every neighbourhood of this cusp. -/
theorem exists_cusp_of_component [T2Space Y] [CompactSpace Y]
    (T : IdealTriangulation G π cusp ι) (hje : IsOpenEmbedding j)
    (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i i' => Disjoint (range (D i)) (range (D i')))
    (hj : range j = (range fun i => D i 0)ᶜ) {e : E} (he : π e ∈ puncturedDiscs j D) :
    ∃ c : C, (∀ B ∈ cusp c, (B ∩ connectedComponentIn (π ⁻¹' puncturedDiscs j D) e).Nonempty) ∧
      ∀ a : G, a • e ∈ connectedComponentIn (π ⁻¹' puncturedDiscs j D) e → a • c = c := by
  let U : Set ℂ := {z | z.re < 0}
  have hUo : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hUc : Convex ℝ U := convex_halfSpace_lt Complex.reLm.isLinear 0
  have hUne : U.Nonempty := ⟨-1, by simp [U]⟩
  have : ContractibleSpace U := hUc.contractibleSpace hUne
  have : LocallyPathConnectedSpace U := hUo.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  have hp := T.isQuotientCoveringMap
  have := hp.toContinuousConstSMul
  have hπ : Continuous π := hp.isCoveringMap.continuous
  -- the half plane over one disc
  choose Q hQ using fun (i : Fin k) (z : U) =>
    mem_range_of_ne_zero hD hdisj hj i (expPlane_ne_zero z.1)
  have hmap : ∀ i, IsOpenMap fun z : U => D i (expPlane z.1) := fun i =>
    (hD i).isOpenMap.comp (isOpenMap_expPlane.comp hUo.isOpenEmbedding_subtypeVal.isOpenMap)
  have hQc : ∀ i, Continuous (Q i) := fun i => hje.isEmbedding.continuous_iff.2 <| by
    rw [show j ∘ Q i = fun z : U => D i (expPlane z.1) from funext (hQ i)]
    exact (hD i).continuous.comp (continuous_expPlane.comp continuous_subtype_val)
  have hQo : ∀ i, IsOpenMap (Q i) := fun i V hV => by
    have h : Q i '' V = j ⁻¹' ((fun z : U => D i (expPlane z.1)) '' V) := by
      rw [show (fun z : U => D i (expPlane z.1)) = j ∘ Q i from (funext (hQ i)).symm, image_comp,
        preimage_image_eq _ hje.injective]
    rw [h]
    exact (hmap i V hV).preimage hje.continuous
  have hQA : ∀ i z, Q i z ∈ puncturedDiscs j D := fun i z =>
    ⟨i, expPlane z.1, by rw [norm_expPlane, Real.exp_lt_one_iff]; exact z.2, hQ i z⟩
  have hQs : ∀ s ∈ puncturedDiscs j D, ∃ i z, Q i z = s := fun s hs => by
    obtain ⟨i, v, hv, hsv⟩ := hs
    have hv0 : v ≠ 0 := by
      rintro rfl
      have hr : j s ∈ range j := mem_range_self s
      rw [hj] at hr
      exact hr ⟨i, hsv.symm⟩
    obtain ⟨z, rfl⟩ := exists_expPlane_eq hv0
    rw [norm_expPlane, Real.exp_lt_one_iff] at hv
    exact ⟨i, ⟨z, hv⟩, hje.injective ((hQ i _).trans hsv.symm)⟩
  have hQi : ∀ {i i'} {z z' : U}, Q i z = Q i' z' →
      i = i' ∧ ∃ n : ℤ, (z : ℂ) = (z' : ℂ) + n * (2 * Real.pi * Complex.I) :=
    fun {i i' z z'} h => by
    have h' : D i (expPlane z.1) = D i' (expPlane z'.1) := by rw [← hQ, ← hQ, h]
    obtain rfl : i = i' := by_contra fun hne =>
      disjoint_left.1 (hdisj hne) ⟨_, rfl⟩ ⟨_, h'.symm⟩
    exact ⟨rfl, Complex.exp_eq_exp_iff_exists_int.1
      (Complex.orthonormalBasisOneI.repr.injective ((hD i).injective h'))⟩
  -- translations of the half plane
  have hre : ∀ (z : ℂ) (n : ℤ), (z + n * (2 * Real.pi * Complex.I)).re = z.re := fun z n => by
    simp
  let shift : ℤ → U → U := fun n z => ⟨(z : ℂ) + n * (2 * Real.pi * Complex.I),
    show (_ : ℂ).re < 0 by rw [hre]; exact z.2⟩
  have hQshift : ∀ i n z, Q i (shift n z) = Q i z := fun i n z => hje.injective <| by
    rw [hQ, hQ]
    exact congrArg (fun w => D i (Complex.orthonormalBasisOneI.repr w))
      (Complex.exp_eq_exp_iff_exists_int.2 ⟨n, rfl⟩)
  have hshift : ∀ n, Continuous (shift n) := fun n =>
    (continuous_subtype_val.add continuous_const).subtype_mk _
  -- the lift through a point
  have hlift : ∀ x, π x ∈ puncturedDiscs j D → ∃ i, ∃ L : U → E,
      Continuous L ∧ (∀ z, π (L z) = Q i z) ∧ ∃ z, L z = x := fun x hx => by
    obtain ⟨i, z₀, hz₀⟩ := hQs _ hx
    obtain ⟨L, ⟨hL₀, hL⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
      ⟨Q i, hQc i⟩ z₀ x hz₀.symm
    exact ⟨i, L, L.continuous, congrFun hL, z₀, hL₀⟩
  have hopen : ∀ {i} {L : U → E}, Continuous L → (∀ z, π (L z) = Q i z) → IsOpen (range L) := by
    intro i L hL hLp
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨φ, hzφ, hφ⟩ := hp.isCoveringMap.isLocalHomeomorph (L z)
    have hV : IsOpen (L ⁻¹' φ.source) := φ.open_source.preimage hL
    refine mem_of_superset ((φ.open_source.inter ((hQo i _ hV).preimage hπ)).mem_nhds
      ⟨hzφ, z, hzφ, (hLp z).symm⟩) ?_
    rintro x ⟨hx, w, hw, hwx⟩
    exact ⟨w, φ.injOn hw hx (by rw [← hφ, hLp, hwx])⟩
  -- lifts that meet differ by a translation
  have hmeet : ∀ {i i'} {L M : U → E}, Continuous L → Continuous M → (∀ z, π (L z) = Q i z) →
      (∀ z, π (M z) = Q i' z) → ∀ {z w}, L z = M w → ∃ n, ∀ u, M u = L (shift n u) := by
    intro i i' L M hL hM hLp hMp z w h
    obtain ⟨rfl, n, hn⟩ := hQi (show Q i z = Q i' w by rw [← hLp, ← hMp, h])
    have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hUc.isPreconnected
    refine ⟨n, congrFun (hp.isCoveringMap.eq_of_comp_eq hM (hL.comp (hshift n))
      (funext fun u => ?_) w ?_)⟩
    · simp [hMp, hLp, hQshift]
    · show M w = L (shift n w)
      rw [show shift n w = z from Subtype.ext hn.symm, h]
  obtain ⟨i, L, hL, hLp, z₀, hz₀⟩ := hlift e he
  set W := connectedComponentIn (π ⁻¹' puncturedDiscs j D) e
  have hLA : range L ⊆ π ⁻¹' puncturedDiscs j D :=
    range_subset_iff.2 fun z => by rw [mem_preimage, hLp]; exact hQA i z
  have hW : W = range L := by
    have hLW : range L ⊆ W :=
      (isPreconnected_range hL).subset_connectedComponentIn ⟨z₀, hz₀⟩ hLA
    refine Subset.antisymm (fun x hx => ?_) hLW
    by_contra hxL
    let V : Set E := ⋃ (i' : Fin k) (M : {M : U → E // Continuous M ∧ (∀ z, π (M z) = Q i' z) ∧
      Disjoint (range M) (range L)}), range M.1
    have hV : IsOpen V := isOpen_iUnion fun i' => isOpen_iUnion fun M => hopen M.2.1 M.2.2.1
    have hsub : W ⊆ range L ∪ V := fun y hy => by
      by_cases hyL : y ∈ range L
      · exact Or.inl hyL
      obtain ⟨i', M, hM, hMp, w, hw⟩ := hlift y
        (connectedComponentIn_subset (π ⁻¹' puncturedDiscs j D) e hy)
      refine Or.inr (mem_iUnion₂.2 ⟨i', ⟨M, hM, hMp, disjoint_left.2 ?_⟩, w, hw⟩)
      rintro _ ⟨u, rfl⟩ ⟨z, hz⟩
      obtain ⟨n, hn⟩ := hmeet hL hM hLp hMp hz
      exact hyL ⟨shift n w, (hn w).symm.trans hw⟩
    exact hxL (isPreconnected_connectedComponentIn.subset_left_of_subset_union (hopen hL hLp) hV
      (disjoint_left.2 fun y hy hyV => by
        obtain ⟨i', M, hM⟩ := mem_iUnion₂.1 hyV
        exact disjoint_left.1 M.2.2.2 hM hy)
      hsub ⟨e, mem_connectedComponentIn he, z₀, hz₀⟩ hx)
  -- the end of the half plane
  let l : Filter U := comap (fun z : U => (z : ℂ).re) atBot
  have hlb : l.HasBasis (fun _ : ℝ => True) fun R => {z : U | (z : ℂ).re ∈ Iic R} :=
    atBot_basis.comap _
  have : l.NeBot := hlb.neBot_iff.2 fun {R} _ =>
    ⟨⟨((min R (-1) : ℝ) : ℂ), show _ < (0 : ℝ) by
      rw [Complex.ofReal_re]; exact (min_le_right _ _).trans_lt (by norm_num)⟩,
      show _ ≤ R by rw [Complex.ofReal_re]; exact min_le_left _ _⟩
  have hlc : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t := fun s hs => by
    obtain ⟨R, -, hR⟩ := hlb.mem_iff.1 hs
    refine ⟨_, hlb.mem_of_mem (i := min R (-1)) trivial,
      fun z (hz : (z : ℂ).re ≤ min R (-1)) =>
        hR (show (z : ℂ).re ≤ R from hz.trans (min_le_left _ _)),
      IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    have himage : Subtype.val '' {z : U | (z : ℂ).re ∈ Iic (min R (-1))} =
        {z : ℂ | z.re ≤ min R (-1)} := by
      ext z
      refine ⟨fun ⟨w, hw, h⟩ => h ▸ hw, fun hz => ⟨⟨z, ?_⟩, hz, rfl⟩⟩
      show z.re < 0
      exact (hz.trans (min_le_right _ _)).trans_lt (by norm_num)
    rw [himage]
    exact (convex_halfSpace_le Complex.reLm.isLinear _).isPreconnected
  have hco : Tendsto (fun z => π (L z)) l (cocompact S) := by
    simp only [hLp]
    refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
    have h0 : Tendsto (fun z : U => D i (expPlane z.1)) l (𝓝 (D i 0)) := by
      refine ((hD i).continuous.tendsto 0).comp ?_
      have h := (Complex.orthonormalBasisOneI.repr.continuous.tendsto 0).comp
        (Complex.tendsto_exp_comap_re_atBot.comp
          (tendsto_comap_iff.2 (tendsto_comap : Tendsto (fun z : U => (z : ℂ).re) l atBot) :
            Tendsto (fun z : U => (z : ℂ)) l (comap Complex.re atBot)))
      rwa [map_zero] at h
    have hne : D i 0 ∉ j '' K := fun h => by
      have hr := image_subset_range j K h
      rw [hj] at hr
      exact hr ⟨i, rfl⟩
    filter_upwards [h0 ((hK.image hje.continuous).isClosed.isOpen_compl.mem_nhds hne)] with z hz
    exact fun h => hz ⟨_, h, hQ i z⟩
  obtain ⟨c, hc, -⟩ := T.existsUnique_tendsto_cusp hlc hL hco
  refine ⟨c, fun B hB => ?_, fun a ha => ?_⟩
  · obtain ⟨z, hz⟩ := Filter.nonempty_of_mem (mem_map.1 (hc hB))
    exact ⟨L z, hz, hW ▸ mem_range_self z⟩
  · obtain ⟨w, hw⟩ := hW ▸ ha
    obtain ⟨n, hn⟩ := hmeet hL (hL.const_smul a) hLp (fun z => (hp.map_smul a).trans (hLp z))
      (show L w = a • L z₀ by rw [hw, hz₀])
    have hsl : Tendsto (shift n) l l := tendsto_comap_iff.2
      ((tendsto_comap : Tendsto _ l atBot).congr fun z => (hre z n).symm)
    exact T.eq_of_tendsto_cusp (T.tendsto_smul_cusp a hc)
      ((hc.comp hsl).congr fun u => (hn u).symm)

/-- **(P1) A deck transformation other than the identity preserves at most one component over
the punctured discs.** -/
theorem component_eq_of_smul_mem [T2Space Y] [CompactSpace Y]
    (T : IdealTriangulation G π cusp ι) (hje : IsOpenEmbedding j)
    (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i i' => Disjoint (range (D i)) (range (D i')))
    (hj : range j = (range fun i => D i 0)ᶜ) {a : G} (ha : a ≠ 1) {e e' : E}
    (he : π e ∈ puncturedDiscs j D) (he' : π e' ∈ puncturedDiscs j D)
    (hae : a • e ∈ connectedComponentIn (π ⁻¹' puncturedDiscs j D) e)
    (hae' : a • e' ∈ connectedComponentIn (π ⁻¹' puncturedDiscs j D) e') :
    connectedComponentIn (π ⁻¹' puncturedDiscs j D) e' =
      connectedComponentIn (π ⁻¹' puncturedDiscs j D) e := by
  obtain ⟨c, hc, hfix⟩ := T.exists_cusp_of_component hje hD hdisj hj he
  obtain ⟨c', hc', hfix'⟩ := T.exists_cusp_of_component hje hD hdisj hj he'
  obtain rfl : c = c' :=
    by_contra fun h => ha (T.eq_one_of_smul_eq a c c' h (hfix a hae) (hfix' a hae'))
  obtain ⟨B, hB, hBA, hBc⟩ := T.exists_isPreconnected_cusp c (π ⁻¹' puncturedDiscs j D)
    ((T.tendsto_cusp c) (by
      simpa using (isCompact_compl_puncturedDiscs hje hD hj).compl_mem_cocompact))
  obtain ⟨x, hxB, hxW⟩ := hc B hB
  obtain ⟨x', hx'B, hx'W⟩ := hc' B hB
  rw [connectedComponentIn_eq hxW, connectedComponentIn_eq hx'W]
  exact (connectedComponentIn_eq (hBc.subset_connectedComponentIn hxB hBA hx'B)).symm

omit [TopologicalSpace Y] [TopologicalSpace E] [SimplyConnectedSpace E] in
/-- A map that keeps the discs keeps their punctured discs. -/
theorem preimage_puncturedDiscs_eq (hje : Injective j) (hne : ∀ s i, j s ≠ D i 0)
    (hmem : ∀ i v, v ≠ 0 → D i v ∈ range j) {f : S ≃ₜ S} {σ : Equiv.Perm (Fin k)}
    (hf : ∀ i s v, ‖v‖ ≤ 2 → j s = D i v → j (f s) = D (σ i) v) :
    f ⁻¹' puncturedDiscs j D = puncturedDiscs j D := by
  ext s
  constructor
  · rintro ⟨i, v, hv, h⟩
    obtain ⟨t, ht⟩ := hmem (σ⁻¹ i) v fun h0 => hne _ i (h0 ▸ h)
    have h' := hf _ t v (by linarith) ht
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h'
    exact ⟨_, v, hv, f.injective (hje (h'.trans h.symm)) ▸ ht⟩
  · rintro ⟨i, v, hv, h⟩
    exact ⟨σ i, v, hv, hf i s v (by linarith) h⟩

/-- **(P2) A lift of a power of a map that keeps the discs, commuting with a deck transformation
that preserves a component, keeps the component.** -/
theorem image_component_eq_of_smul_mem [T2Space Y] [CompactSpace Y]
    (T : IdealTriangulation G π cusp ι) (hje : IsOpenEmbedding j)
    (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i i' => Disjoint (range (D i)) (range (D i')))
    (hj : range j = (range fun i => D i 0)ᶜ) {f : S ≃ₜ S} {σ : Equiv.Perm (Fin k)}
    (hf : ∀ i s v, ‖v‖ ≤ 2 → j s = D i v → j (f s) = D (σ i) v) {a : G} (ha : a ≠ 1) {e : E}
    (he : π e ∈ puncturedDiscs j D)
    (hae : a • e ∈ connectedComponentIn (π ⁻¹' puncturedDiscs j D) e) (n : ℤ) (Φ : E ≃ₜ E)
    (hΦ : ∀ x, π (Φ x) = (f ^ n) (π x)) (hΦa : ∀ x, Φ (a • x) = a • Φ x) :
    Φ '' connectedComponentIn (π ⁻¹' puncturedDiscs j D) e =
      connectedComponentIn (π ⁻¹' puncturedDiscs j D) e := by
  have hne : ∀ s i, j s ≠ D i 0 := fun s i h => by
    have hr : j s ∈ range j := mem_range_self s
    rw [hj] at hr
    exact hr ⟨i, h.symm⟩
  have hA := preimage_puncturedDiscs_eq hje.injective hne
    (fun i v hv => mem_range_of_ne_zero hD hdisj hj i hv) hf
  have hA1 : ∀ s, f s ∈ puncturedDiscs j D ↔ s ∈ puncturedDiscs j D := Set.ext_iff.1 hA
  have hAn : ∀ (m : ℤ) s, (f ^ m) s ∈ puncturedDiscs j D ↔ s ∈ puncturedDiscs j D := by
    intro m
    induction m using Int.induction_on with
    | zero => exact fun s => Iff.rfl
    | succ m ih =>
      intro s
      rw [zpow_add_one, Homeomorph.mul_apply, ih, hA1]
    | pred m ih =>
      intro s
      rw [zpow_sub_one, Homeomorph.mul_apply, ih, ← hA1, ← Homeomorph.mul_apply, mul_inv_cancel,
        Homeomorph.one_apply]
  have him : Φ '' (π ⁻¹' puncturedDiscs j D) = π ⁻¹' puncturedDiscs j D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_preimage, hΦ, hAn]
      exact hy
    · intro hx
      refine ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
      rw [mem_preimage, ← hAn n, ← hΦ, Φ.apply_symm_apply]
      exact hx
  have hΦW := Φ.image_connectedComponentIn (show e ∈ π ⁻¹' puncturedDiscs j D from he)
  rw [him] at hΦW
  refine hΦW.trans (T.component_eq_of_smul_mem hje hD hdisj hj ha he ?_ hae ?_)
  · rw [hΦ, hAn]
    exact he
  · rw [← hΦW, ← hΦa]
    exact mem_image_of_mem Φ hae

/-- **(P3) For a homotopically aperiodic map, a deck transformation that commutes with a lift of
a positive power preserves a component over the punctured discs.** -/
theorem exists_smul_mem_component [T2Space Y] [CompactSpace Y]
    (T : IdealTriangulation G π cusp ι) (hje : IsOpenEmbedding j)
    (hD : ∀ i, IsOpenEmbedding (D i)) (hj : range j = (range fun i => D i 0)ᶜ) {f : S ≃ₜ S}
    (hap : f.IsHomotopicallyAperiodic) {m : ℕ} (hm : 0 < m) {a : G} (ha : a ≠ 1) (Φ : E ≃ₜ E)
    (hΦ : ∀ x, π (Φ x) = (f ^ m) (π x)) (hΦa : ∀ x, Φ (a • x) = a • Φ x) :
    ∃ e ∈ π ⁻¹' puncturedDiscs j D,
      a • e ∈ connectedComponentIn (π ⁻¹' puncturedDiscs j D) e := by
  have : T2Space S := hje.isEmbedding.t2Space
  have hp := T.isQuotientCoveringMap
  have := hp.toContinuousConstSMul
  have := hp.isCancelSMul
  obtain ⟨x₀⟩ : Nonempty E := PathConnectedSpace.nonempty
  let γ : Path x₀ (a • x₀) := PathConnectedSpace.somePath _ _
  obtain ⟨c, hc⟩ := FundamentalGroup.exists_circleMap
    ((γ.map hp.isCoveringMap.continuous).cast rfl (hp.map_smul a).symm)
  obtain ⟨L₀, b₀, hL₀, hb₀, hL₀p⟩ := hp.exists_loopLine c
  -- the line through `x₀`
  obtain ⟨b, hb⟩ : ∃ b : G, b • L₀ 0 = x₀ := hp.apply_eq_iff_mem_orbit.1 (by
    rw [hL₀p]
    simpa using (hc 0).symm)
  let L : ℝ → E := fun t => b • L₀ t
  have hL : Continuous L := hL₀.const_smul b
  have hLp : ∀ t, π (L t) = c (Circle.exp (2 * Real.pi * t)) := fun t =>
    (hp.map_smul b).trans (hL₀p t)
  have hLγ : (fun t : unitInterval => L t) = γ := hp.isCoveringMap.eq_of_comp_eq
    (hL.comp continuous_subtype_val) γ.continuous
    (funext fun t => (hLp t).trans (by rw [hc]; rfl)) 0
    (by show b • L₀ (0 : ℝ) = γ 0; rw [γ.source, hb])
  have hL0 : L 0 = x₀ := hb
  have hab : b * b₀ * b⁻¹ = a := by
    refine IsCancelSMul.right_cancel _ _ x₀ ?_
    have h1 : L ((1 : unitInterval) : ℝ) = γ 1 := congrFun hLγ 1
    rw [γ.target] at h1
    rw [← h1, ← hb, mul_smul, mul_smul, inv_smul_smul, ← hb₀]
    simp [L]
  have hLa : ∀ t, L (t + 1) = a • L t := fun t => by
    simp only [L, hb₀, ← hab, mul_smul, inv_smul_smul]
  -- the curve is neither null-homotopic nor moved off its class
  have hnull : ¬ c.Nullhomotopic := by
    rintro ⟨y, hy⟩
    obtain ⟨y₀, hy₀⟩ := hp.surjective y
    obtain ⟨d, hd⟩ := hp.exists_conj_of_homotopic hy hL hLa hLp (L' := fun _ => y₀)
      (γ' := 1) continuous_const (fun _ => (one_smul G y₀).symm) fun _ => hy₀
    exact ha (by simpa [eq_comm, mul_inv_eq_one] using hd)
  have hhom : ((((f ^ m : S ≃ₜ S) : C(S, S))).comp c).Homotopic c :=
    hp.homotopic_of_loopLines (L := fun t => Φ (L t)) (γ := a) (Φ.continuous.comp hL)
      (fun t => by rw [hLa, hΦa]) (fun t => by rw [hΦ, hLp]; rfl) hL hLa hLp
  obtain ⟨d, hd, c', hc', hcc'⟩ := by_contra fun h =>
    (Homeomorph.isHomotopicallyAperiodic_iff_forall_circle f).1 hap m hm c hnull h hhom
  obtain ⟨c'', hc'c, hout⟩ := Surface.exists_homotopic_forall_notMem hd hc'
    (isCompact_compl_puncturedDiscs hje hD hj)
  obtain ⟨M, hM, hMa, hMp⟩ := hp.exists_loopLine_of_homotopic (hcc'.trans hc'c) hL hLa hLp
  have hMA : range M ⊆ π ⁻¹' puncturedDiscs j D := range_subset_iff.2 fun t => by
    rw [mem_preimage, hMp]
    exact not_not.1 (hout _)
  refine ⟨M 0, hMA ⟨0, rfl⟩, ?_⟩
  exact (isPreconnected_range hM).subset_connectedComponentIn ⟨0, rfl⟩ hMA
    ⟨0 + 1, hMa 0⟩

omit [TopologicalSpace E] [SimplyConnectedSpace E] [MulAction G E] in
/-- The words of the punctures are not trivial unless the surface is a sphere with at most two
punctures. -/
theorem peripheralWord_ne_one {g m : ℕ} (hg : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) :
    Surface.peripheralWord g m i ≠ 1 := by
  induction i using Fin.lastCases with
  | cast i =>
    rw [Surface.peripheralWord_castSucc]
    exact FreeGroup.of_ne_one _
  | last =>
    rw [Surface.peripheralWord_last, ne_eq, inv_eq_one]
    intro h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [List.ofFn_zero, List.prod_nil, mul_one] at h
      exact Surface.surfaceRelator_ne_one (m := g) (by omega)
        (FreeGroup.map_injective Sum.inl_injective (h.trans (map_one _).symm))
    · have := congrArg (FreeGroup.lift
        (Sum.elim (fun _ => 1) fun _ => Multiplicative.ofAdd (1 : ℤ))) h
      rw [map_mul, map_list_prod, List.map_ofFn, List.prod_ofFn] at this
      have hr : ∀ w : FreeGroup (Fin g ⊕ Fin g),
          FreeGroup.lift (Sum.elim (fun _ => (1 : Multiplicative ℤ))
            fun _ : Fin m => Multiplicative.ofAdd (1 : ℤ)) (FreeGroup.map Sum.inl w) = 1 :=
        fun w => by induction w using FreeGroup.induction_on <;> simp_all
      simp [hr, ← ofAdd_nsmul, hm.ne'] at this

/-- **(P4) The lift of the circle round a puncture is injective.** -/
theorem injective_circleLift [T2Space Y] [CompactSpace Y] (T : IdealTriangulation G π cusp ι)
    (hje : IsOpenEmbedding j) (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i i' => Disjoint (range (D i)) (range (D i')))
    (hj : range j = (range fun i => D i 0)ᶜ) {g : ℕ} (hY : Surface.IsOfType Y g 0 0)
    (hg : 2 < 2 * g + k) {i : Fin k} {L : ℝ → E} (hL : Continuous L)
    (hLp : ∀ t : ℝ, j (π (L t)) = D i (Surface.circlePlane (Circle.exp (2 * Real.pi * t)))) :
    Injective L := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := i.2; omega⟩
  have hp := T.isQuotientCoveringMap
  have hmem : ∀ z, D i (Surface.circlePlane z) ∈ range j := fun z =>
    mem_range_of_ne_zero hD hdisj hj i (norm_ne_zero_iff.1
      (by rw [Surface.norm_circlePlane]; exact one_ne_zero))
  let c : C(Circle, S) := ⟨fun z => hje.isEmbedding.toHomeomorph.symm ⟨_, hmem z⟩,
    hje.isEmbedding.toHomeomorph.symm.continuous.comp
      (((hD i).continuous.comp Surface.continuous_circlePlane).subtype_mk _)⟩
  have hcj : ∀ z, j (c z) = D i (Surface.circlePlane z) := fun z =>
    congrArg Subtype.val (hje.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hLc : ∀ t, π (L t) = c (Circle.exp (2 * Real.pi * t)) := fun t =>
    hje.injective ((hLp t).trans (hcj _).symm)
  obtain ⟨γ, hγ⟩ := hp.exists_smul_eq_of_comp_eq (f₁ := fun t => L (t + 1)) (f₂ := L)
    (hL.comp (continuous_add_const 1)) hL fun t => by
      rw [hLc, hLc, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hγ1 : γ ≠ 1 := by
    rintro rfl
    have hnull : c.Nullhomotopic := ⟨π (L 0), hp.homotopic_of_loopLines hL hγ hLc
      (L' := fun _ => L 0) continuous_const (fun _ => (one_smul G (L 0)).symm) fun _ => rfl⟩
    obtain ⟨ψ, hψ⟩ := Surface.exists_mulEquiv_freeGroup_punctured hY hje.isEmbedding hD
      (fun i i' h => (hdisj h).mono (image_subset_range _ _) (image_subset_range _ _)) hj
      (π (L 0))
    obtain ⟨ε, hε⟩ := hψ i
    have h1 := (hε c hcj).eq_one_iff_nullhomotopic.2 hnull
    rw [MulEquiv.map_eq_one_iff] at h1
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact peripheralWord_ne_one hg i (by simpa using h1)
    · exact peripheralWord_ne_one hg i (by simpa using h1)
  have hpow : ∀ (n : ℕ) (t : ℝ), L (t + n) = γ ^ n • L t := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro t; rw [Nat.cast_succ, ← add_assoc, hγ, ih, pow_succ', mul_smul]
  intro s t hst
  wlog hle : s ≤ t generalizing s t
  · exact (this hst.symm (le_of_not_ge hle)).symm
  have h := congrArg (fun x => j (π x)) hst
  simp only [hLp] at h
  have h' : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) :=
    Surface.injective_circlePlane ((hD i).injective h)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h'.symm
  have ht : t = s + n := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0)
    (by rw [hn]; ring)
  lift n to ℕ using (by exact_mod_cast (by linarith : (0 : ℝ) ≤ n))
  rw [Int.cast_natCast] at ht
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp [ht]
  · rw [ht, hpow] at hst
    have := hp.isCancelSMul
    exact absurd (T.eq_one_of_pow_eq_one γ n hnpos.ne'
      (IsCancelSMul.right_cancel _ _ (L s) (by rw [one_smul]; exact hst.symm))) hγ1

end IdealTriangulation

end FareySet

end
