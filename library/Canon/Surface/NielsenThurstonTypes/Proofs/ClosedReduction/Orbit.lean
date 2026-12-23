/-
A periodic orbit reducible by curves which die in the closed surface shrinks.
-/
import Canon.Surface.CurveGraph
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.Discs
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.Pushes
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.Reducible

/-!
# Shrinking a periodic orbit

Let `φ` be a homeomorphism of a closed oriented smooth surface `M` which is not simply connected,
`Q` a periodic orbit and let `φ` permute, up to free homotopy in `M ∖ Q`, finitely many disjoint
curves of `M ∖ Q`, essential there and pairwise not isotopic there, all contractible in `M`.  An
isotopy fixing `Q` makes `φ` permute the curves exactly; the discs of one cycle of them are
disjoint and cover `Q`, each with at least two points.  One point of each disc is a shorter orbit
`Q₂` of a map isotopic to `φ`, which agrees with the isotoped map off the discs, and the surface
less `Q₂` deforms off the discs.

## Main results

* `Surface.HasSmallerOrbit`: what is found.
* `Surface.exists_smaller_orbit`: the shorter orbit.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

/-- In a finite set of disjoint closed sets a connected set of their union lies in one. -/
theorem exists_subset_of_isPreconnected_sUnion {X : Type*} [TopologicalSpace X]
    {𝒞 : Set (Set X)} (hfin : 𝒞.Finite) (hcl : ∀ C ∈ 𝒞, IsClosed C) (hd : 𝒞.Pairwise Disjoint)
    {A : Set X} (hA : IsPreconnected A) (hne : A.Nonempty) (h : A ⊆ ⋃₀ 𝒞) :
    ∃ C ∈ 𝒞, A ⊆ C := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨C, hC, hxC⟩ := h hx
  refine ⟨C, hC, (isPreconnected_iff_subset_of_disjoint_closed.1 hA C (⋃₀ (𝒞 \ {C})) (hcl C hC)
    (sUnion_eq_biUnion ▸ hfin.sdiff.isClosed_biUnion fun D hD => hcl D hD.1) ?_ ?_).resolve_right
    fun h' => ?_⟩
  · intro y hy
    obtain ⟨D, hD, hyD⟩ := h hy
    rcases eq_or_ne D C with rfl | hne
    exacts [Or.inl hyD, Or.inr ⟨D, ⟨hD, hne⟩, hyD⟩]
  · rw [eq_empty_iff_forall_notMem]
    rintro y ⟨-, hyC, D, ⟨hD, hne⟩, hyD⟩
    exact Set.disjoint_left.1 (hd hD hC hne) hyD hyC
  · obtain ⟨D, ⟨hD, hne⟩, hxD⟩ := h' hx
    exact Set.disjoint_left.1 (hd hD hC hne) hxD hxC

/-- If a set is comparable with its image under an iterate of a map and returns to itself, it
equals that image. -/
theorem image_iterate_eq_of_subset {X : Type*} (f : X → X) {A : Set X} {d L : ℕ} (hL : 0 < L)
    (hA : f^[L] '' A = A) (h : A ⊆ f^[d] '' A ∨ f^[d] '' A ⊆ A) : f^[d] '' A = A := by
  have hiter : ∀ n, f^[n * L] '' A = A := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, iterate_add, image_comp, hA, ih]
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  rcases h with h | h
  · refine h.antisymm' ?_
    have hmono : ∀ n, f^[d] '' A ⊆ f^[(n + 1) * d] '' A := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        refine ih.trans ?_
        rw [Nat.succ_mul (n + 1) d, iterate_add f ((n + 1) * d) d, image_comp]
        exact image_mono h
    have := hmono L
    rwa [mul_comm, hiter] at this
  · refine h.antisymm ?_
    have hmono : ∀ n, f^[(n + 1) * d] '' A ⊆ f^[d] '' A := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        refine subset_trans ?_ ih
        rw [Nat.succ_mul (n + 1) d, iterate_add f ((n + 1) * d) d, image_comp]
        exact image_mono h
    have := hmono L
    rwa [mul_comm, hiter] at this

/-- An isotopy `G` fixing `Q` and an isotopy `G₂` turn `φ` into a map `ψ` and a map `φ₂` with an
orbit `Q₂` of fewer points of `Q`, which agree on an open set `V` off `Q`, invariant under `ψ`,
into which the complement of `Q₂` deforms, `V` staying in itself. -/
def HasSmallerOrbit {M : Type*} [TopologicalSpace M] (φ : M ≃ₜ M) (Q : Set M) : Prop :=
  ∃ (G G₂ : I → M ≃ₜ M) (Q₂ V : Set M),
    (Continuous (fun p : I × M => G p.1 p.2) ∧ G 0 = Homeomorph.refl M ∧
      ∀ t, ∀ q ∈ Q, G t q = q) ∧
    (Continuous (fun p : I × M => G₂ p.1 p.2) ∧ G₂ 0 = Homeomorph.refl M) ∧
    (Q₂ ⊆ Q ∧ Q₂.Nonempty ∧ Q₂.ncard < Q.ncard ∧ φ.trans (G₂ 1) '' Q₂ = Q₂ ∧
      ∀ q ∈ Q₂, ∀ q' ∈ Q₂, ∃ k, (φ.trans (G₂ 1))^[k] q = q') ∧
    (IsOpen V ∧ V ⊆ Qᶜ ∧ φ.trans (G 1) '' V = V ∧ EqOn (φ.trans (G₂ 1)) (φ.trans (G 1)) V) ∧
    ∃ K : C(I × ↥Q₂ᶜ, ↥Q₂ᶜ), (∀ z, K (0, z) = z) ∧ (∀ z, (K (1, z) : M) ∈ V) ∧
      ∀ t (z : ↥Q₂ᶜ), (z : M) ∈ V → (K (t, z) : M) ∈ V

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- A curve essential off a finite set is not contractible off it. -/
theorem not_isContractibleCurve_of_isEssentialCurve (o : Manifold.Orientation (𝓡 2) M)
    {Q : Set M} (hQ : Q.Finite) {C : Set M} (hCQ : C ⊆ Qᶜ)
    (h : IsEssentialCurve ((↑) ⁻¹' C : Set ↥Qᶜ)) :
    ¬ IsContractibleCurve ((↑) ⁻¹' C : Set ↥Qᶜ) := by
  intro hc
  have hscc : IsSimpleClosedCurve C := by
    have := h.1.image (e := ((↑) : ↥Qᶜ → M)) IsEmbedding.subtypeVal
    rwa [image_preimage_eq_of_subset (Subtype.range_coe.symm ▸ hCQ)] at this
  obtain ⟨e, heQ, heB, heC⟩ := hc.exists_disc_chart o hQ hscc hCQ
  obtain ⟨ι, hι, hιe, hιC⟩ := exists_plane_disc e heB
  have hcard := two_le_ncard_inter_disc hι hQ (hιC.trans heC) hCQ h.2.1 h.2.2
  have : Q ∩ ι '' closedBall 0 1 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨hxQ, z, -, rfl⟩
    exact heQ (hιe (mem_range_self z)) hxQ
  simp [this] at hcard

/-- Curves of `M ∖ Q` freely homotopic there are isotopic there, if not contractible there. -/
theorem isotopicB_of_curveHomotopic (o : Manifold.Orientation (𝓡 2) M) {Q : Set M}
    (hQ : Q.Finite) {C D : Set M} (hCQ : C ⊆ Qᶜ) (hDQ : D ⊆ Qᶜ)
    (hnull : ¬ IsContractibleCurve ((↑) ⁻¹' C : Set ↥Qᶜ))
    (h : CurveHomotopic ((↑) ⁻¹' C : Set ↥Qᶜ) ((↑) ⁻¹' D)) :
    IsotopicB ((↑) ⁻¹' C : Set ↥Qᶜ) ((↑) ⁻¹' D) := by
  obtain ⟨G, hG, g0, gQ, g1⟩ := exists_isotopy_image_iUnion_of_curveHomotopic o hQ (n := 1)
    (C := fun _ => C) (D := fun _ => D) Subsingleton.pairwise Subsingleton.pairwise
    (fun _ => hCQ) (fun _ => hDQ) (fun _ => hnull) fun _ => h
  simp only [iUnion_const] at g1
  obtain ⟨R, hR, r0, hRC⟩ := exists_restrict_isotopy hG g0 gQ
  have := isotopicB_image_of_isotopy hR r0 ((↑) ⁻¹' C : Set ↥Qᶜ)
  rwa [(hRC C hCQ).2, g1] at this

variable [ConnectedSpace M]

/-- **A periodic orbit reducible by curves which die in the surface shrinks.** -/
theorem exists_smaller_orbit (o : Manifold.Orientation (𝓡 2) M) (hM : ¬ SimplyConnectedSpace M)
    (φ : M ≃ₜ M) {Q : Set M} (hQ : Q.Finite) (hφQ : φ '' Q = Q)
    (horb : ∀ q ∈ Q, ∀ q' ∈ Q, ∃ k, φ^[k] q = q')
    {𝒞 : Set (Set M)} (hne : 𝒞.Nonempty) (hfin : 𝒞.Finite) (hCQ : ∀ C ∈ 𝒞, C ⊆ Qᶜ)
    (hd : 𝒞.Pairwise Disjoint) (hess : ∀ C ∈ 𝒞, IsEssentialCurve ((↑) ⁻¹' C : Set ↥Qᶜ))
    (hiso : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, IsotopicB ((↑) ⁻¹' C : Set ↥Qᶜ) ((↑) ⁻¹' D) → C = D)
    (hperm : ∀ C ∈ 𝒞, ∃ D ∈ 𝒞,
      CurveHomotopic ((↑) ⁻¹' (φ '' C) : Set ↥Qᶜ) ((↑) ⁻¹' D))
    (hnull : ∀ C ∈ 𝒞, IsContractibleCurve C) :
    HasSmallerOrbit φ Q := by
  classical
  have hnn := fun C hC =>
    not_isContractibleCurve_of_isEssentialCurve o hQ (hCQ C hC) (hess C hC)
  have hscc : ∀ C ∈ 𝒞, IsSimpleClosedCurve C := fun C hC => by
    obtain ⟨γ, hγ, hγr, -⟩ := hnull C hC
    exact ⟨γ, hγ, hγr⟩
  -- the permutation up to homotopy is injective
  have hmem : ∀ z, z ∈ Qᶜ ↔ φ z ∈ Qᶜ := fun z => not_congr
    ⟨fun hz => hφQ.subset (mem_image_of_mem φ hz), fun hz => by
      obtain ⟨w, hw, hwz⟩ := hφQ.symm.subset hz
      exact φ.injective hwz ▸ hw⟩
  let φQ : ↥Qᶜ ≃ₜ ↥Qᶜ := φ.subtype hmem
  have hφsub : ∀ C ∈ 𝒞, φ '' C ⊆ Qᶜ := by
    rintro C hC _ ⟨z, hz, rfl⟩
    exact (hmem z).1 (hCQ C hC hz)
  have himg : ∀ C ⊆ Qᶜ, φQ '' ((↑) ⁻¹' C) = ((↑) ⁻¹' (φ '' C) : Set ↥Qᶜ) := fun C hC => by
    ext z
    exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ ⟨w, hw, rfl⟩,
      fun ⟨w, hw, hwz⟩ => ⟨⟨w, hC hw⟩, hw, Subtype.ext hwz⟩⟩
  choose! π hπ hπh using hperm
  have hπinj : InjOn π 𝒞 := by
    intro C hC C' hC' h
    refine hiso C hC C' hC' (isotopicB_of_curveHomotopic o hQ (hCQ C hC) (hCQ C' hC') (hnn C hC) ?_)
    have h1 := ((hπh C hC).trans (h ▸ (hπh C' hC').symm)).image φQ.symm.isEmbedding
    simpa only [← himg C (hCQ C hC), ← himg C' (hCQ C' hC'), ← image_comp,
      Homeomorph.symm_comp_self, image_id] using h1
  have hπsurj : π '' 𝒞 = 𝒞 :=
    eq_of_subset_of_ncard_le (image_subset_iff.2 hπ) (by rw [hπinj.ncard_image]) hfin
  -- an isotopy fixing `Q` makes the permutation exact
  have := hfin.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin 𝒞
  obtain ⟨G, hG, g0, gQ, g1⟩ := exists_isotopy_image_iUnion_of_curveHomotopic o hQ
    (C := fun i => φ '' (e.symm i).1) (D := fun i => π (e.symm i).1)
    (fun i k hik => (disjoint_image_iff φ.injective).2 (hd (e.symm i).2 (e.symm k).2
      fun h => hik (e.symm.injective (Subtype.ext h))))
    (fun i k hik => hd (hπ _ (e.symm i).2) (hπ _ (e.symm k).2)
      fun h => hik (e.symm.injective (Subtype.ext (hπinj (e.symm i).2 (e.symm k).2 h))))
    (fun i => hφsub _ (e.symm i).2) (fun i => hCQ _ (hπ _ (e.symm i).2))
    (fun i h => hnn _ (e.symm i).2 <| by
      rw [← himg _ (hCQ _ (e.symm i).2)] at h
      exact (isContractibleCurve_image_homeomorph φQ _).1 h)
    (fun i => hπh _ (e.symm i).2)
  set ψ : M ≃ₜ M := φ.trans (G 1) with hψ
  have hψU : ψ '' ⋃₀ 𝒞 = ⋃₀ 𝒞 := by
    have e1 : ⋃₀ 𝒞 = ⋃ i, (e.symm i).1 := by
      rw [sUnion_eq_iUnion]
      exact (e.symm.surjective.iUnion_comp fun C : 𝒞 => C.1).symm
    have e2 : ⋃₀ 𝒞 = ⋃ i, π (e.symm i).1 := by
      conv_lhs => rw [← hπsurj, sUnion_image]
      rw [biUnion_eq_iUnion]
      exact (e.symm.surjective.iUnion_comp fun C : 𝒞 => π C.1).symm
    rw [hψ, show ⇑(φ.trans (G 1)) = G 1 ∘ φ from rfl, image_comp]
    conv_rhs => rw [e2, ← g1]
    rw [e1, image_iUnion]
  have hψC : ∀ C ∈ 𝒞, ψ '' C ∈ 𝒞 := by
    intro C hC
    have hcl : ∀ D ∈ 𝒞, IsClosed D := fun D hD => (hscc D hD).isCompact.isClosed
    obtain ⟨D, hD, hCD⟩ := exists_subset_of_isPreconnected_sUnion hfin hcl hd
      (((hscc C hC).isConnected.isPreconnected).image _ ψ.continuous.continuousOn)
      ((hscc C hC).isConnected.nonempty.image _)
      ((image_mono (subset_sUnion_of_mem hC)).trans hψU.subset)
    obtain ⟨C', hC', hDC'⟩ := exists_subset_of_isPreconnected_sUnion hfin hcl hd
      (((hscc D hD).isConnected.isPreconnected).image _ ψ.symm.continuous.continuousOn)
      ((hscc D hD).isConnected.nonempty.image _)
      ((image_mono (subset_sUnion_of_mem hD)).trans
        (by conv_lhs => rw [← hψU, ← image_comp, Homeomorph.symm_comp_self, image_id]))
    have hCC' : C ⊆ C' := fun z hz => hDC' ⟨ψ z, hCD ⟨z, hz, rfl⟩, ψ.symm_apply_apply z⟩
    obtain rfl : C = C' := by
      by_contra hne
      obtain ⟨z, hz⟩ := (hscc C hC).isConnected.nonempty
      exact Set.disjoint_left.1 (hd hC hC' hne) hz (hCC' hz)
    rwa [hCD.antisymm fun z hz => ⟨ψ.symm z, hDC' ⟨z, hz, rfl⟩, ψ.apply_symm_apply z⟩]
  have hψφ : ∀ q ∈ Q, ψ q = φ q := fun q hq => gQ 1 _ (hφQ.subset (mem_image_of_mem φ hq))
  have hψQ : ∀ q ∈ Q, ψ q ∈ Q := fun q hq => (hψφ q hq).symm ▸ hφQ.subset (mem_image_of_mem φ hq)
  have hψit : ∀ k, ∀ q ∈ Q, ψ^[k] q = φ^[k] q ∧ ψ^[k] q ∈ Q := fun k => by
    induction k with
    | zero => exact fun q hq => ⟨rfl, hq⟩
    | succ k ih =>
      intro q hq
      rw [iterate_succ_apply', iterate_succ_apply', ← (ih q hq).1, hψφ _ (ih q hq).2]
      exact ⟨rfl, (hψφ _ (ih q hq).2) ▸ hψQ _ (ih q hq).2⟩
  -- the disc of one curve, centred at a point of `Q`
  obtain ⟨C₀, hC₀⟩ := hne
  have hnull₀ : IsContractibleCurve ((↑) ⁻¹' C₀ : Set ↥((∅ : Set M)ᶜ)) := by
    let j : M ≃ₜ ↥((∅ : Set M)ᶜ) :=
      (Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr compl_empty.symm)
    rw [show ((↑) ⁻¹' C₀ : Set ↥((∅ : Set M)ᶜ)) = j '' C₀ from Set.ext fun z =>
      ⟨fun hz => ⟨z.1, hz, Subtype.ext rfl⟩, fun ⟨w, hw, hwz⟩ => hwz ▸ hw⟩]
    exact (isContractibleCurve_image_homeomorph j C₀).2 (hnull C₀ hC₀)
  obtain ⟨ch, -, hchB, hchC⟩ := hnull₀.exists_disc_chart o finite_empty (hscc C₀ hC₀) (by simp)
  obtain ⟨κ, hκ, -, hκC⟩ := exists_plane_disc ch hchB
  have hκC₀ : κ '' sphere 0 1 = C₀ := hκC.trans hchC
  obtain ⟨q₀, hq₀Q, hq₀D⟩ : (Q ∩ κ '' closedBall 0 1).Nonempty := by
    refine nonempty_of_ncard_ne_zero ?_
    have := two_le_ncard_inter_disc hκ hQ hκC₀ (hCQ C₀ hC₀) (hess C₀ hC₀).2.1 (hess C₀ hC₀).2.2
    omega
  obtain ⟨b, hb, hbq⟩ := hq₀D
  have hb1 : ‖b‖ < 1 := by
    rcases (mem_closedBall_zero_iff.1 hb).lt_or_eq with h | h
    · exact h
    · exact absurd hq₀Q (hCQ C₀ hC₀ (hκC₀ ▸ ⟨b, mem_sphere_zero_iff_norm.2 h, hbq⟩))
  let T := Complex.orthonormalBasisOneI.repr
  let P : ℂ ≃ₜ ℂ := T.toHomeomorph.trans
    ((pushHomeomorph (T b) (by rwa [LinearIsometryEquiv.norm_map])).trans T.symm.toHomeomorph)
  have hP0 : P 0 = b := by
    show T.symm (pushMap (T b) (T 0)) = b
    rw [map_zero, pushMap_zero, LinearIsometryEquiv.symm_apply_apply]
  have hPfix : ∀ z : ℂ, 1 ≤ ‖z‖ → P z = z := fun z hz => by
    show T.symm (pushMap (T b) (T z)) = z
    rw [pushMap_of_one_le_norm _ (by rwa [LinearIsometryEquiv.norm_map]),
      LinearIsometryEquiv.symm_apply_apply]
  have hPS : P '' sphere 0 1 = sphere 0 1 := by
    conv_rhs => rw [← image_id (sphere (0 : ℂ) 1)]
    exact image_congr fun z hz => hPfix z (mem_sphere_zero_iff_norm.1 hz).ge
  set ι : ℕ → ℂ → M := fun i => ψ^[i] ∘ κ ∘ P with hι
  have hιe : ∀ i, IsOpenEmbedding (ι i) := fun i => by
    induction i with
    | zero => exact hκ.comp P.isOpenEmbedding
    | succ i ih =>
      rw [hι] at ih ⊢
      simp only [iterate_succ']
      exact ψ.isOpenEmbedding.comp ih
  set D : ℕ → Set M := fun i => ι i '' closedBall 0 1 with hD
  have hDit : ∀ i, D i = ψ^[i] '' D 0 := fun i => by
    simp only [hD, hι, image_comp, iterate_zero, image_id]
  have hι0 : ι 0 '' sphere 0 1 = C₀ := by
    rw [show ι 0 = κ ∘ P from rfl, image_comp, hPS, hκC₀]
  have hsph : ∀ i, ι i '' sphere 0 1 = ψ^[i] '' C₀ := fun i => by
    rw [← hι0]
    simp only [hι, image_comp, iterate_zero, image_id]
  have hCi : ∀ i, ψ^[i] '' C₀ ∈ 𝒞 := fun i => by
    induction i with
    | zero => simpa using hC₀
    | succ i ih =>
      rw [iterate_succ', image_comp]
      exact hψC _ ih
  -- the period of the curve
  have hper : ∃ L, 0 < L ∧ ψ^[L] '' C₀ = C₀ := by
    obtain ⟨a, -, c, -, hac, heq⟩ := Set.infinite_univ.exists_lt_map_eq_of_mapsTo
      (f := fun k : ℕ => ψ^[k] '' C₀) (fun k _ => hCi k) hfin
    refine ⟨c - a, Nat.sub_pos_of_lt hac, image_injective.2 (ψ.injective.iterate a) ?_⟩
    rw [← image_comp, ← iterate_add, Nat.add_sub_cancel' hac.le]
    exact heq.symm
  set L := Nat.find hper with hLdef
  obtain ⟨hL0, hLC⟩ := Nat.find_spec hper
  have hDL : ψ^[L] '' D 0 = D 0 := by
    rw [← hDit]
    exact disc_eq_of_sphere_eq hM (hιe 0) (hιe L) (by rw [hsph, hsph, hLC, iterate_zero, image_id])
  have hdistinct : ∀ i j, i < j → j < L → ψ^[i] '' C₀ ≠ ψ^[j] '' C₀ := by
    intro i j hij hjL h
    refine Nat.find_min hper (m := j - i) (by omega) ⟨by omega, ?_⟩
    refine image_injective.2 (ψ.injective.iterate i) ?_
    rw [← image_comp, ← iterate_add, Nat.add_sub_cancel' hij.le, h]
  have hdis : ∀ i j, i < j → j < L → Disjoint (D i) (D j) := by
    intro i j hij hjL
    have hjd : D j = ψ^[j - i] '' D i := by
      rw [hDit i, hDit j, ← image_comp (ψ^[j - i]) (ψ^[i]), ← iterate_add,
        Nat.sub_add_cancel hij.le]
    have hiL : ψ^[L] '' D i = D i := by
      rw [hDit i, ← image_comp, ← iterate_add, add_comm, iterate_add, image_comp, hDL]
    have hneq : D j ≠ D i → ¬ (D i ⊆ D j ∨ D j ⊆ D i) := fun hne h =>
      hne (hjd ▸ image_iterate_eq_of_subset ψ hL0 hiL (hjd ▸ h))
    have hcirc : Disjoint (ι i '' sphere 0 1) (ι j '' sphere 0 1) := by
      rw [hsph, hsph]
      exact hd (hCi i) (hCi j) (hdistinct i j hij hjL)
    have hsb : ∀ k l, D k ⊆ ι l '' ball 0 1 → D k ⊆ D l ∧ D l ≠ D k := fun k l h =>
      ⟨h.trans (image_mono ball_subset_closedBall), fun he => by
        have h1 : ι l 1 ∈ D l := mem_image_of_mem _ (by simp)
        obtain ⟨z, hz, hz'⟩ := h (he ▸ h1)
        rw [(hιe l).injective hz'] at hz
        simp at hz⟩
    rcases disc_subset_or_disjoint hM (hιe i) (hιe j) hcirc with h | h | h
    · exact absurd (Or.inl (hsb i j h).1) (hneq (hsb i j h).2)
    · exact absurd (Or.inr (hsb j i h).1) (hneq (hsb j i h).2.symm)
    · exact h
  have hdisL : Pairwise (Disjoint on fun i : Fin L => D i) := fun i j hij => by
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
    · exact hdis i j h j.2
    · exact (hdis j i h i.2).symm
  have hperiod : ∀ k, D k = D (k % L) := fun k => by
    rw [hDit k, hDit (k % L)]
    conv_lhs => rw [← Nat.mod_add_div k L, iterate_add, image_comp]
    congr 1
    generalize k / L = d
    induction d with
    | zero => simp
    | succ d ih => rw [Nat.mul_succ, iterate_add, image_comp, hDL, ih]
  -- the orbit `q i` of the centres
  set q : ℕ → M := fun i => ι i 0 with hq
  have hq0 : q 0 = q₀ := by
    show κ (P 0) = q₀
    rw [hP0, hbq]
  have hqit : ∀ i, q i = ψ^[i] q₀ := fun i => by
    rw [← hq0]
    rfl
  have hqQ : ∀ i, q i ∈ Q := fun i => hqit i ▸ (hψit i q₀ hq₀Q).2
  have hqD : ∀ i, q i ∈ D i := fun i => mem_image_of_mem _ (mem_closedBall_self zero_le_one)
  set Q₂ : Set M := range fun i : Fin L => q i with hQ₂
  have hsub : Q₂ ⊆ Q := by
    rintro _ ⟨i, rfl⟩
    exact hqQ i
  -- every point of `Q` is in a disc
  have hQD : ∀ p ∈ Q, ∃ i : Fin L, p ∈ D i := by
    intro p hp
    obtain ⟨k, rfl⟩ := horb q₀ hq₀Q p hp
    refine ⟨⟨k % L, Nat.mod_lt _ hL0⟩, ?_⟩
    show φ^[k] q₀ ∈ D (k % L)
    rw [← (hψit k q₀ hq₀Q).1, ← hqit, ← hperiod]
    exact hqD k
  have hlt : Q₂.ncard < Q.ncard := by
    refine ncard_lt_ncard (ssubset_iff_subset_ne.2 ⟨hsub, fun heq => ?_⟩) hQ
    have h2 := two_le_ncard_inter_disc (hιe 0) hQ hι0 (hCQ C₀ hC₀) (hess C₀ hC₀).2.1
      (hess C₀ hC₀).2.2
    have : Q ∩ D 0 ⊆ {q 0} := by
      rintro p ⟨hp, hpD⟩
      rw [← heq] at hp
      obtain ⟨i, rfl⟩ := hp
      rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · simp [h]
      · exact absurd (hqD i) (Set.disjoint_left.1 (hdis 0 i h i.2) hpD)
    have := ncard_le_ncard this (finite_singleton _)
    rw [ncard_singleton] at this
    simp only [hD] at this
    omega
  -- the push into the centre
  obtain ⟨a, ha, haq⟩ : ψ^[L] q₀ ∈ D 0 := by
    rw [← hqit, ← Nat.mod_self L, ← hperiod]
    exact hqD L
  have ha1 : ‖a‖ < 1 := by
    rcases (mem_closedBall_zero_iff.1 ha).lt_or_eq with h | h
    · exact h
    · have : ψ^[L] q₀ ∈ C₀ := hι0 ▸ ⟨a, mem_sphere_zero_iff_norm.2 h, haq⟩
      exact absurd (hψit L q₀ hq₀Q).2 (hCQ C₀ hC₀ this)
  obtain ⟨H, hH, hH0, hH1, hHfix⟩ := exists_isotopy_push_to_centre (hιe 0) ha1
  set V : Set M := (⋃ i : Fin L, D i)ᶜ with hV
  have hVD : ∀ z ∈ V, z ∉ D 0 := fun z hz h => hz (mem_iUnion.2 ⟨⟨0, hL0⟩, h⟩)
  have hψD : ψ '' (⋃ i : Fin L, D i) = ⋃ i : Fin L, D i := by
    have hstep : ∀ i, ψ '' D i = D ((i + 1) % L) := fun i => by
      rw [← hperiod, hDit i, hDit (i + 1), ← image_comp, iterate_succ']
    rw [image_iUnion]
    refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun i => ?_)
    · rw [hstep]
      exact subset_iUnion (fun k : Fin L => D k) ⟨_, Nat.mod_lt _ hL0⟩
    · refine Subset.trans ?_ (subset_iUnion (fun k : Fin L => ψ '' D k)
        ⟨(i + (L - 1)) % L, Nat.mod_lt _ hL0⟩)
      rw [hstep, Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel hL0, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.2]
  have hψV : ψ '' V = V := by rw [hV, ψ.image_compl, hψD]
  refine ⟨G, fun t => (G t).trans (H t), Q₂, V, ⟨hG, g0, gQ⟩,
    ⟨hH.comp (continuous_fst.prodMk hG), Homeomorph.ext fun z => by simp [g0, hH0]⟩,
    ⟨hsub, ⟨_, ⟨0, hL0⟩, rfl⟩, hlt, ?_⟩,
    ⟨(isClosed_iUnion_of_finite fun i : Fin L => isClosed_disc (hιe i)).isOpen_compl, ?_, hψV, ?_⟩,
    ?_⟩
  · -- the new map turns the centres
    set φ₂ : M ≃ₜ M := φ.trans ((G 1).trans (H 1)) with hφ₂
    have hφ₂v : ∀ z, φ₂ z = H 1 (ψ z) := fun z => rfl
    have hstep : ∀ i, i < L → φ₂ (q i) = q ((i + 1) % L) := by
      intro i hi
      rw [hφ₂v, hqit, ← iterate_succ_apply' ψ]
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
      · rw [Nat.mod_eq_of_lt h, hqit]
        refine hHfix 1 _ fun hmem => ?_
        rw [← hqit] at hmem
        exact Set.disjoint_left.1 (hdis 0 (i + 1) (by omega) h) hmem (hqD _)
      · rw [show i + 1 = L from h, Nat.mod_self, show i.succ = L from h]
        rw [← haq, hH1]
    have hiter : ∀ (i : ℕ), i < L → ∀ k, φ₂^[k] (q i) = q ((i + k) % L) := fun i hi k => by
      induction k with
      | zero => simp [Nat.mod_eq_of_lt hi]
      | succ k ih =>
        rw [iterate_succ_apply', ih, hstep _ (Nat.mod_lt _ hL0), Nat.mod_add_mod, add_assoc]
    refine ⟨?_, ?_⟩
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨⟨((i : ℕ) + 1) % L, Nat.mod_lt _ hL0⟩, (hstep i i.2).symm⟩
      · rintro _ ⟨i, rfl⟩
        refine ⟨_, ⟨⟨((i : ℕ) + (L - 1)) % L, Nat.mod_lt _ hL0⟩, rfl⟩, ?_⟩
        rw [hstep _ (Nat.mod_lt _ hL0), Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel hL0,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      refine ⟨L - i + j, (hiter i i.2 _).trans ?_⟩
      rw [← add_assoc, Nat.add_sub_cancel' i.2.le, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
  · intro z hz hzQ
    obtain ⟨i, hi⟩ := hQD z hzQ
    exact hz (mem_iUnion.2 ⟨i, hi⟩)
  · intro z hz
    exact hHfix 1 _ (hVD _ (hψV.subset (mem_image_of_mem ψ hz)))
  · obtain ⟨K, k0, k1, ks⟩ := exists_homotopy_off_discs (fun i : Fin L => hιe i) hdisL
    have hmemV : ∀ m : M, m ∈ V ↔ ∀ i : Fin L, m ∉ D i := fun m => by
      simp only [hV, mem_compl_iff, mem_iUnion, not_exists]
    exact ⟨K, k0, fun z => (hmemV _).2 (k1 z),
      fun t z hz => (hmemV _).2 (ks t z ((hmemV _).1 hz))⟩

end Surface
