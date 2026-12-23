import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Topology.Plane.PunctureCharts

/-!
# The group of a component with at most one end beyond each side

If beyond each side of a component of the punctured plane cut along cores of bands there is at
most one end, the group of the component maps onto that of the punctured plane, and the kernel is
carried by the sides with no end beyond them.

## Main results

* `Canon.AxisPunctures.exists_hom_union`: a piece glued along a cyclic collar;
* `Canon.AxisPunctures.surjective_and_exists_comp_of_subsingleton_farEnds`.
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon.AxisPunctures

variable {n : ℕ}

/-- Points of the plane have small simply connected neighbourhoods in open sets. -/
theorem exists_simplyConnected_nhds_plane {U : Set ℂ} (hU : IsOpen U) (z : U) :
    ∀ O ∈ 𝓝 z, ∃ N : Set U, IsOpen N ∧ z ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N :=
  exists_simplyConnected_subtype hU (fun x _ O hO => by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hO
    have : ContractibleSpace (ball x ε) :=
      (convex_ball x ε).contractibleSpace ⟨x, mem_ball_self hε⟩
    exact ⟨ball x ε, isOpen_ball, mem_ball_self hε, hsub, inferInstance⟩) z

/-- The inclusion of a set in itself is the identity on loops. -/
theorem map_setInclusion_self {Y : Set ℂ} (h : Y ⊆ Y) (y : Y) (z : FundamentalGroup Y y) :
    FundamentalGroup.map (setInclusion h) y z = z := by
  induction z using Path.Homotopic.Quotient.ind with | mk p => rfl

/-- Inclusions compose on loops. -/
theorem map_setInclusion_trans {Y A Z : Set ℂ} (h : Y ⊆ A) (h' : A ⊆ Z) (y : Y)
    (z : FundamentalGroup Y y) :
    FundamentalGroup.map (setInclusion h') (setInclusion h y)
        (FundamentalGroup.map (setInclusion h) y z) =
      FundamentalGroup.map (setInclusion (h.trans h')) y z := by
  induction z using Path.Homotopic.Quotient.ind with | mk p => rfl

/-- If the group of a set maps onto that of an open piece, it maps onto that of the union with a
further piece whose group is covered by that of a cyclic intersection, and homomorphisms respecting
the intersection extend. -/
theorem exists_hom_union {A W Y : Set ℂ} (hA : IsOpen A) (hW : IsOpen W) (hAc : IsPathConnected A)
    (hWc : IsPathConnected W) (hVc : IsPathConnected (A ∩ W)) (hYA : Y ⊆ A)
    (x : (A ∩ W : Set ℂ)) (hxY : (x : ℂ) ∈ Y) (γ : FundamentalGroup (A ∩ W : Set ℂ) x)
    (hγ : ∀ z, ∃ k : ℤ, z = γ ^ k)
    (hsA : Surjective (FundamentalGroup.map (setInclusion hYA) ⟨x, hxY⟩))
    (hsW : Surjective (FundamentalGroup.map (setInclusion (inter_subset_right (s := A))) x))
    {G : Type*} [Group G] (χA : FundamentalGroup A ⟨x, x.2.1⟩ →* G)
    (hker : ∀ k : ℤ, FundamentalGroup.map (setInclusion (inter_subset_right (s := A))) x (γ ^ k) = 1
      → χA (FundamentalGroup.map (setInclusion inter_subset_left) x (γ ^ k)) = 1) :
    Surjective (FundamentalGroup.map (setInclusion (hYA.trans (subset_union_left (t := W))))
        ⟨x, hxY⟩) ∧
      ∃ χ : FundamentalGroup (A ∪ W : Set ℂ) ⟨x, Or.inl x.2.1⟩ →* G, ∀ z,
        χ (FundamentalGroup.map (setInclusion (subset_union_left (s := A) (t := W)))
          (⟨x, x.2.1⟩ : A) z) = χA z := by
  classical
  set U := A ∪ W
  let A' : Set U := Subtype.val ⁻¹' A
  let W' : Set U := Subtype.val ⁻¹' W
  let ψV : FundamentalGroup (A ∩ W : Set ℂ) x →* G :=
    χA.comp (FundamentalGroup.map (setInclusion inter_subset_left) x)
  have hkerle : (FundamentalGroup.map (setInclusion (inter_subset_right (s := A))) x).ker ≤
      ψV.ker := fun z hz => by
    obtain ⟨k, rfl⟩ := hγ z
    exact hker k hz
  let χW : FundamentalGroup W ⟨x, x.2.2⟩ →* G :=
    (FundamentalGroup.map (setInclusion (inter_subset_right (s := A))) x).liftOfSurjective hsW
      ⟨ψV, hkerle⟩
  have hχW : ∀ z, χW (FundamentalGroup.map (setInclusion (inter_subset_right (s := A))) x z) =
      ψV z := fun z => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z
  have hc : ∀ {C : Set ℂ}, C ⊆ U → IsPathConnected C →
      IsPathConnected (Subtype.val ⁻¹' C : Set U) := fun {C} hC h => by
    rw [IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe, inter_eq_right.2 hC]
    exact h
  let fA : C(A', A) := ⟨fun a => ⟨a.1.1, a.2⟩, by fun_prop⟩
  let fW : C(W', W) := ⟨fun a => ⟨a.1.1, a.2⟩, by fun_prop⟩
  let gA : C(A, A') := ⟨fun a => ⟨⟨a.1, Or.inl a.2⟩, a.2⟩, by fun_prop⟩
  let gW : C(W, W') := ⟨fun a => ⟨⟨a.1, Or.inr a.2⟩, a.2⟩, by fun_prop⟩
  let gI : C((A ∩ W : Set ℂ), (A' ∩ W' : Set U)) :=
    ⟨fun a => ⟨⟨a.1, Or.inl a.2.1⟩, a.2⟩, by fun_prop⟩
  let fI : C((A' ∩ W' : Set U), (A ∩ W : Set ℂ)) := ⟨fun a => ⟨a.1.1, a.2⟩, by fun_prop⟩
  have hcyc : ∀ z, ∃ k : ℤ, z = FundamentalGroup.map gI x γ ^ k := fun z => by
    obtain ⟨k, hk⟩ := hγ (FundamentalGroup.map fI (gI x) z)
    refine ⟨k, ?_⟩
    rw [← map_zpow, ← hk]
    induction z using Path.Homotopic.Quotient.ind with | mk p => rfl
  obtain ⟨hgen, χ, hχA, -⟩ := exists_hom_of_two_open (X := U) (A := A') (B := W')
    (hA.preimage continuous_subtype_val) (hW.preimage continuous_subtype_val) (fun z => z.2)
    (hc subset_union_left hAc) (hc subset_union_right hWc)
    (hc (inter_subset_left.trans subset_union_left) hVc)
    (exists_simplyConnected_nhds_plane (hA.union hW)) (gI x) _ hcyc
    (χA.comp (FundamentalGroup.map fA (gA ⟨(x : ℂ), x.2.1⟩)))
    (χW.comp (FundamentalGroup.map fW (gW ⟨(x : ℂ), x.2.2⟩)))
    (by
      have h := (hχW γ).symm
      induction γ using Path.Homotopic.Quotient.ind with | mk p => exact h)
  refine ⟨fun z => ?_, χ, fun z => ?_⟩
  · refine hgen (FundamentalGroup.map
      (setInclusion (hYA.trans (subset_union_left (t := W)))) ⟨x, hxY⟩).range (fun z => ?_)
      (fun z => ?_) z
    · obtain ⟨w, hw⟩ := hsA (FundamentalGroup.map fA (gA ⟨(x : ℂ), x.2.1⟩) z)
      refine ⟨w, (map_setInclusion_trans hYA subset_union_left _ w).symm.trans ?_⟩
      rw [hw]
      induction z using Path.Homotopic.Quotient.ind with | mk p => rfl
    · obtain ⟨v, hv⟩ := hsW (FundamentalGroup.map fW (gW ⟨(x : ℂ), x.2.2⟩) z)
      obtain ⟨w, hw⟩ := hsA (FundamentalGroup.map (setInclusion inter_subset_left) x v)
      refine ⟨w, (map_setInclusion_trans hYA subset_union_left _ w).symm.trans ?_⟩
      rw [hw]
      have e : FundamentalGroup.map (setInclusion (subset_union_left (t := W))) ⟨(x : ℂ), x.2.1⟩
          (FundamentalGroup.map (setInclusion inter_subset_left) x v) =
          FundamentalGroup.map (setInclusion (subset_union_right (s := A))) ⟨(x : ℂ), x.2.2⟩
            (FundamentalGroup.map (setInclusion (inter_subset_right (s := A))) x v) := by
        induction v using Path.Homotopic.Quotient.ind with | mk p => rfl
      refine e.trans ?_
      rw [hv]
      induction z using Path.Homotopic.Quotient.ind with | mk p => rfl
  · have h := hχA (FundamentalGroup.map gA ⟨(x : ℂ), x.2.1⟩ z)
    induction z using Path.Homotopic.Quotient.ind with | mk p => exact h

variable {ι : Type*} [Finite ι] {B : ι → ℝ × ℝ → ℂ}

/-- With at most one end beyond each side of a component, the inclusion of the component is onto
on fundamental groups, and a homomorphism killing the sides with no end beyond them factors
through it. -/
theorem surjective_and_exists_comp_of_subsingleton_farEnds
    (hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j))
    (hd : Pairwise (Disjoint on fun j => range (B j))) (hn : ∀ j, range (B j) ⊆ complement n)
    {Y : Set ℂ} {y₀ : Y} (hY : Y = connectedComponentIn (complement n ∩ coreCompl B) y₀)
    (hsub : Y ⊆ complement n)
    (h1 : ∀ k : ι × Bool, B k.1 (0, coreSide k.2) ∈ Y → (farEnds n (B k.1) k.2).Subsingleton)
    {G : Type*} [Group G] (ψ : FundamentalGroup Y y₀ →* G)
    (hψ : ∀ k : ι × Bool, B k.1 (0, coreSide k.2) ∈ Y → farEnds n (B k.1) k.2 = ∅ →
      ∃ (u : ℝ) (h : ∀ t, B k.1 (t, u) ∈ Y) (a : FundamentalGroup Y y₀),
        0 < coreSide k.2 * u ∧ IsLoopClass a (cls (edgeLoop (hB k.1) u h)) ∧ ψ a = 1) :
    Surjective (FundamentalGroup.map (setInclusion hsub) y₀) ∧
      ∃ χ : FundamentalGroup (complement n) (setInclusion hsub y₀) →* G,
        ψ = χ.comp (FundamentalGroup.map (setInclusion hsub) y₀) := by
  classical
  cases nonempty_fintype ι
  have hy : (y₀ : ℂ) ∈ complement n ∩ coreCompl B :=
    connectedComponentIn_nonempty_iff.1 (hY ▸ ⟨_, y₀.2⟩)
  have hU := isOpen_complement_inter_coreCompl (n := n) hB
  have hYo : IsOpen Y := hY ▸ hU.connectedComponentIn
  have hYc : IsPathConnected Y := (hYo.isConnected_iff_isPathConnected).1
    ⟨⟨_, y₀.2⟩, hY ▸ isPreconnected_connectedComponentIn⟩
  let S : Finset (ι × Bool) := Finset.univ.filter fun k => B k.1 (0, coreSide k.2) ∈ Y
  let Zset : Finset (ι × Bool) → Set ℂ := fun T =>
    {z ∈ complement n | ∀ k ∈ S, k ∉ T → z ∈ sideRegion (B k.1) k.2}
  have hS : ∀ k, k ∈ S ↔ B k.1 (0, coreSide k.2) ∈ Y := fun k => by simp [S]
  suffices main : ∀ T : Finset (ι × Bool), T ⊆ S → ∀ Z, Z = Zset T →
      IsOpen Z ∧ IsPathConnected Z ∧ ∃ hYZ : Y ⊆ Z,
        Surjective (FundamentalGroup.map (setInclusion hYZ) y₀) ∧
        ∃ χ : FundamentalGroup Z (setInclusion hYZ y₀) →* G,
          ∀ w, χ (FundamentalGroup.map (setInclusion hYZ) y₀ w) = ψ w by
    obtain ⟨-, -, hYZ, hsurj, χ, hχ⟩ := main S subset_rfl (complement n) (subset_antisymm
      (fun z hz => ⟨hz, fun k hk hk' => absurd hk hk'⟩) fun z hz => hz.1)
    exact ⟨hsurj, χ, MonoidHom.ext fun w => (hχ w).symm⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ Z hZ
    obtain rfl : Z = Y := by
      rw [hZ]
      conv_rhs => rw [hY, connectedComponentIn_eq_iInter hB hd hn hy, ← hY]
      ext z
      simp [Zset, hS]
    refine ⟨hYo, hYc, subset_rfl, fun z => ⟨z, map_setInclusion_self _ _ z⟩, ψ, fun w => ?_⟩
    exact congrArg ψ (map_setInclusion_self _ _ w)
  | @insert k T hkT ih =>
    intro hTS Z hZ
    obtain ⟨hAo, hAc, hYA, hsA, χA, hχA⟩ :=
      ih ((Finset.subset_insert k T).trans hTS) _ rfl
    have hk : B k.1 (0, coreSide k.2) ∈ Y := (hS k).1 (hTS (Finset.mem_insert_self k T))
    have hkc := hY ▸ hk
    obtain ⟨W, V, h, ρ, hV, hVW, hWo, hWc, hWn, hcov, hint, hVband, hWsub, hVc, hgen, hsW, hinj,
      hclass⟩ := exists_farChart (hB k.1) (hn k.1) (h1 k hk)
    have hband : B k.1 '' (univ ×ˢ {u : ℝ | 0 < coreSide k.2 * u}) ⊆ Y := by
      rintro _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
      exact hY.symm ▸ apply_mem_component hB hd hn hkc t hu
    have hAW : Zset T ∩ W = V := by
      refine subset_antisymm (fun z hz => ?_) fun z hz =>
        ⟨hYA (hband (hVband hz)), hVW hz⟩
      rw [← hint]
      exact ⟨hz.2, hz.1.2 k (hTS (Finset.mem_insert_self k T)) hkT⟩
    subst hAW
    have hZ' : Zset T ∪ W = Z := by
      rw [hZ]
      refine subset_antisymm (union_subset (fun z hz => ⟨hz.1, fun k' hk' hk'T =>
        hz.2 k' hk' fun h => hk'T (Finset.mem_insert_of_mem h)⟩) fun z hz => ⟨hWn hz,
          fun k' hk' hk'T => ?_⟩) fun z hz => ?_
      · have hne : k ≠ k' := fun h => hk'T (h ▸ Finset.mem_insert_self k T)
        have hk'c := hY ▸ (hS k').1 hk'
        have hfar := farSide_subset hB hd hn hne hkc hk'c
        rcases hWsub hz with hz' | ⟨⟨t, u⟩, rfl⟩
        · exact hfar (Or.inl hz')
        rcases eq_or_ne u 0 with rfl | hu
        · exact hfar (Or.inr ⟨t, rfl⟩)
        rcases (mul_ne_zero (coreSide_ne_zero k.2) hu).lt_or_gt with hu' | hu'
        · refine hfar (Or.inl (apply_mem_sideRegion (hB k.1) t ?_))
          cases hs : k.2 <;> simp [coreSide, hs] at hu' ⊢ <;> linarith
        · exact component_subset_sideRegion hk'c (apply_mem_component hB hd hn hkc t hu')
      · by_cases hzk : z ∈ sideRegion (B k.1) k.2
        · refine Or.inl ⟨hz.1, fun k' hk' hk'T => ?_⟩
          by_cases hkk : k' = k
          · subst hkk; exact hzk
          · exact hz.2 k' hk' (by simp [hkk, hk'T])
        · refine Or.inr (hcov ⟨?_, hz.1⟩)
          by_cases hzc : z ∈ range fun t => B k.1 (t, 0)
          · exact Or.inr hzc
          · exact Or.inl ((mem_sideRegion_or (hB k.1) hzc k.2).resolve_left hzk)
    subst hZ'
    set x : (Zset T ∩ W : Set ℂ) := ⟨_, hV 0⟩
    have hxY : (x : ℂ) ∈ Y := hband (hVband (hV 0))
    have hpc : PathConnectedSpace Y := isPathConnected_iff_pathConnectedSpace.1 hYc
    let q : Path y₀ (⟨x, hxY⟩ : Y) := PathConnectedSpace.somePath _ _
    let eY := FundamentalGroup.fundamentalGroupMulEquivOfPath q
    let eA := FundamentalGroup.fundamentalGroupMulEquivOfPath (q.map (setInclusion hYA).continuous)
    have hnat : ∀ w, FundamentalGroup.map (setInclusion hYA) ⟨x, hxY⟩ (eY w) =
        eA (FundamentalGroup.map (setInclusion hYA) y₀ w) := fun w => map_equivOfPath _ q w
    have hsA' : Surjective (FundamentalGroup.map (setInclusion hYA) ⟨x, hxY⟩) := fun z => by
      obtain ⟨w, hw⟩ := hsA (eA.symm z)
      exact ⟨eY w, by rw [hnat, hw]; exact eA.apply_symm_apply z⟩
    let χx : FundamentalGroup (Zset T) ⟨x, x.2.1⟩ →* G := χA.comp eA.symm.toMonoidHom
    set γ := FundamentalGroup.fromPath (cls (circleImageLoop h ρ hV))
    have hker : ∀ m : ℤ,
        FundamentalGroup.map (setInclusion (inter_subset_right (s := Zset T))) x (γ ^ m) = 1 →
          χx (FundamentalGroup.map (setInclusion inter_subset_left) x (γ ^ m)) = 1 := by
      intro m hm
      rcases (farEnds n (B k.1) k.2).eq_empty_or_nonempty with he | he
      · obtain ⟨u, hu, a, hupos, ha, hψa⟩ := hψ k hk he
        have hc : ∀ t, h (circlePoint 0 ρ t) ∈ Y := fun t => hband (hVband (hV t))
        have hlc := hclass Y y₀ a u hu hband hc hupos ha
        have hγY : IsLoopClass
            (FundamentalGroup.fromPath (cls (circleImageLoop h ρ hc)) : FundamentalGroup Y ⟨x, hxY⟩)
            (cls (circleImageLoop h ρ hc)) := by
          refine ⟨Quotient.refl _, Or.inl ?_⟩
          rw [Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_refl,
            ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
            Path.Homotopic.Quotient.trans_refl]
        have hb := hγY.base q.symm
        rw [equivOfPath_symm] at hb
        have h0 : ψ (eY.symm (FundamentalGroup.fromPath (cls (circleImageLoop h ρ hc)))) = 1 := by
          obtain ⟨g, hg | hg⟩ := hlc.exists_conj hb <;>
            simp only [eY, hg, map_mul, map_inv, hψa, inv_one, mul_one, mul_inv_cancel]
        suffices hγ1 : χx (FundamentalGroup.map (setInclusion inter_subset_left) x γ) = 1 by
          rw [map_zpow, map_zpow, hγ1, one_zpow]
        show χA (eA.symm _) = 1
        have e : FundamentalGroup.map (setInclusion inter_subset_left) x γ =
            FundamentalGroup.map (setInclusion hYA) ⟨x, hxY⟩
              (FundamentalGroup.fromPath (cls (circleImageLoop h ρ hc))) := rfl
        rw [e, ← eY.apply_symm_apply (FundamentalGroup.fromPath (cls (circleImageLoop h ρ hc))),
          hnat, MulEquiv.symm_apply_apply, hχA]
        exact h0
      · have h' : γ ^ m = 1 := hinj he (hm.trans (map_one _).symm)
        rw [h', map_one, map_one]
    obtain ⟨hsurj, χ, hχ⟩ := exists_hom_union hAo hWo hAc hWc hVc hYA x hxY γ hgen hsA' hsW χx hker
    let eZ := FundamentalGroup.fundamentalGroupMulEquivOfPath
      (q.map (setInclusion (hYA.trans (subset_union_left (t := W)))).continuous)
    have hnatZ : ∀ w,
        FundamentalGroup.map (setInclusion (hYA.trans (subset_union_left (t := W)))) ⟨x, hxY⟩
            (eY w) =
          eZ (FundamentalGroup.map (setInclusion (hYA.trans (subset_union_left (t := W)))) y₀ w) :=
      fun w => map_equivOfPath _ q w
    refine ⟨hAo.union hWo, hAc.union hWc ⟨x, x.2⟩, hYA.trans subset_union_left, fun z => ?_,
      χ.comp eZ.toMonoidHom, fun w => ?_⟩
    · obtain ⟨w, hw⟩ := hsurj (eZ z)
      refine ⟨eY.symm w, eZ.injective ?_⟩
      rw [← hnatZ, MulEquiv.apply_symm_apply, hw]
    · show χ (eZ _) = ψ w
      rw [← hnatZ]
      refine (congrArg χ (map_setInclusion_trans hYA subset_union_left _ (eY w)).symm).trans ?_
      refine (hχ _).trans ?_
      show χA (eA.symm _) = ψ w
      rw [hnat, MulEquiv.symm_apply_apply, hχA]

end Canon.AxisPunctures

end
