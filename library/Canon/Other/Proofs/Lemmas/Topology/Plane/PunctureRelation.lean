import Canon.Other.Proofs.Lemmas.Topology.Plane.PunctureParity
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The relation of the boundary of a component, counted modulo two

In a group of exponent two the classes of the sides of a component of the punctured plane cut
along cores of bands and of the circles at its ends have product one, and so a core is the
product of the elements of the ends beyond it.

## Main results

* `Canon.AxisPunctures.eq_one_of_bounded_sides`: the bounded sides and the punctures suffice;
* `Canon.AxisPunctures.prod_sides_mul_prod_ends_eq_one`: the relation;
* `Canon.AxisPunctures.map_eq_prod_farEnds`: a core.
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon.AxisPunctures

variable {n : ℕ} {ι : Type*} [Finite ι] {B : ι → ℝ × ℝ → ℂ}

omit [Finite ι] in
/-- A component has at most one side of each core. -/
theorem eq_of_fst_eq (hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j)) {y : ℂ} {k k' : ι × Bool}
    (h : B k.1 (0, coreSide k.2) ∈ connectedComponentIn (complement n ∩ coreCompl B) y)
    (h' : B k'.1 (0, coreSide k'.2) ∈ connectedComponentIn (complement n ∩ coreCompl B) y)
    (hj : k.1 = k'.1) : k = k' := by
  obtain ⟨j, s⟩ := k
  obtain ⟨j', s'⟩ := k'
  obtain rfl : j = j' := hj
  by_contra hne
  have hs : s' = !s := by cases s <;> cases s' <;> simp_all
  subst hs
  exact disjoint_left.1 (disjoint_sideRegion (hB j) s) (component_subset_sideRegion h h')
    (apply_mem_sideRegion (hB j) 0 (by simp [coreSide_mul_self]))

theorem complement_zero : complement 0 = univ := eq_univ_of_forall fun _ k => k.elim0

/-- The punctures that are ends of a component can be put back: a homomorphism killing their
circles factors through the group of the component with them. -/
theorem exists_comp_eq_filled (hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j))
    (hn : ∀ j, range (B j) ⊆ complement n)
    {Y : Set ℂ} {y₀ : Y} (hY : Y = connectedComponentIn (complement n ∩ coreCompl B) y₀)
    {Z : Set ℂ} (hZ : Z = connectedComponentIn (complement 0 ∩ coreCompl B) y₀)
    (hYZ : Y ⊆ Z) {G : Type*} [Group G] (ψ : FundamentalGroup Y y₀ →* G)
    (hψ : ∀ m : Fin n, IsEndIn Y (some m) →
      ∃ (r : ℝ) (hr : 0 < r) (h : ∀ r' ∈ Ioc 0 r, ∀ t, endPoint (some m) r' t ∈ Y)
        (a : FundamentalGroup Y y₀),
          IsLoopClass a (cls (endLoop (some m) r (h r ⟨hr, le_rfl⟩))) ∧ ψ a = 1) :
    ∃ χ : FundamentalGroup Z (setInclusion hYZ y₀) →* G,
      ψ = χ.comp (FundamentalGroup.map (setInclusion hYZ) y₀) := by
  classical
  have hy : (y₀ : ℂ) ∈ complement n ∩ coreCompl B :=
    connectedComponentIn_nonempty_iff.1 (hY ▸ ⟨_, y₀.2⟩)
  have hy0 : (y₀ : ℂ) ∈ complement 0 ∩ coreCompl B := ⟨fun k => k.elim0, hy.2⟩
  have hYo : IsOpen Y := hY ▸ (isOpen_complement_inter_coreCompl hB).connectedComponentIn
  have hZo : IsOpen Z := hZ ▸ (isOpen_complement_inter_coreCompl hB).connectedComponentIn
  have hYc : IsPathConnected Y := (hYo.isConnected_iff_isPathConnected).1
    ⟨⟨_, y₀.2⟩, hY ▸ isPreconnected_connectedComponentIn⟩
  have hpc : PathConnectedSpace Y := isPathConnected_iff_pathConnectedSpace.1 hYc
  let S : Finset (Fin n) := Finset.univ.filter fun m => IsEndIn Y (some m)
  let pts : Finset (Fin n) → Set ℂ := fun T => (fun m : Fin n => ((m : ℕ) : ℂ)) '' T
  -- the component with the punctures put back
  have hZY : Z = Y ∪ pts S := by
    have hsub : Z ∩ complement n ⊆ Y := by
      rw [hY]
      refine (isPreconnected_inter_complement hZo
        (hZ ▸ isPreconnected_connectedComponentIn)).subset_connectedComponentIn
        ⟨hYZ y₀.2, hy.1⟩ fun z hz => ⟨hz.2, ?_⟩
      exact (connectedComponentIn_subset _ _ (hZ ▸ hz.1)).2
    refine subset_antisymm (fun z hz => ?_) (union_subset hYZ ?_)
    · by_cases hzn : z ∈ complement n
      · exact Or.inl (hsub ⟨hz, hzn⟩)
      · obtain ⟨m, rfl⟩ : ∃ m : Fin n, z = ((m : ℕ) : ℂ) := by simpa [complement] using hzn
        exact Or.inr ⟨m, by simpa [S] using (isEndIn_some hZo hz).mono hsub, rfl⟩
    · rintro _ ⟨m, hm, rfl⟩
      obtain ⟨r, hr, hr'⟩ : IsEndIn Y (some m) := by simpa [S] using hm
      have hball : ball ((m : ℕ) : ℂ) r ⊆ coreCompl B := fun z hz j t ht => by
        rcases eq_or_ne z ((m : ℕ) : ℂ) with rfl | hne
        · exact hn j (mem_range_self _) m ht
        · have hz0 : 0 < ‖z - (m : ℕ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
          have hmem := hr' _ ⟨hz0, (mem_ball_iff_norm.1 hz).le⟩
            ((z - (m : ℕ)).arg / (2 * Real.pi))
          rw [endPoint, mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.norm_mul_exp_arg_mul_I,
            add_sub_cancel] at hmem
          exact (connectedComponentIn_subset _ _ (hY ▸ hmem)).2 j t ht
      have hr2 : endPoint (some m) (r / 2) 0 ∈ ball ((m : ℕ) : ℂ) r := by
        show circlePoint _ _ _ ∈ _
        rw [mem_ball_iff_norm, norm_circlePoint_sub, abs_of_pos (half_pos hr)]
        linarith
      rw [hZ, connectedComponentIn_eq (hZ ▸ hYZ (hr' (r / 2) ⟨half_pos hr, by linarith⟩ 0))]
      exact (convex_ball _ _).isPreconnected.subset_connectedComponentIn hr2
        (fun z hz => (⟨fun k => k.elim0, hball hz⟩ : z ∈ complement 0 ∩ coreCompl B))
        (mem_ball_self hr)
  suffices main : ∀ T : Finset (Fin n), T ⊆ S → ∀ W, W = Y ∪ pts T →
      IsOpen W ∧ IsPathConnected W ∧ ∃ hYW : Y ⊆ W,
        Surjective (FundamentalGroup.map (setInclusion hYW) y₀) ∧
        ∃ χ : FundamentalGroup W (setInclusion hYW y₀) →* G,
          ∀ w, χ (FundamentalGroup.map (setInclusion hYW) y₀ w) = ψ w by
    obtain ⟨-, -, hYW, -, χ, hχ⟩ := main S subset_rfl Z hZY
    exact ⟨χ, MonoidHom.ext fun w => (hχ w).symm⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ W hW
    obtain rfl : W = Y := by simp [hW, pts]
    exact ⟨hYo, hYc, subset_rfl, fun z => ⟨z, map_setInclusion_self _ _ z⟩, ψ, fun w =>
      congrArg ψ (map_setInclusion_self _ _ w)⟩
  | @insert m T hmT ih =>
    intro hTS W hW
    obtain ⟨hAo, hAc, hYA, hsA, χA, hχA⟩ := ih ((Finset.subset_insert m T).trans hTS) _ rfl
    have hmY : IsEndIn Y (some m) := by
      simpa [S] using hTS (Finset.mem_insert_self m T)
    obtain ⟨r, hr, hrY, a, ha, hψa⟩ := hψ m hmY
    set c : ℂ := ((m : ℕ) : ℂ)
    have hcA : c ∉ Y ∪ pts T := by
      rintro (hc | ⟨m', hm', he⟩)
      · exact (connectedComponentIn_subset _ _ (hY ▸ hc)).1 m rfl
      · exact hmT (Fin.ext (Nat.cast_injective (R := ℂ) he) ▸ hm')
    let h : ℂ ≃ₜ ℂ := Homeomorph.addLeft c
    set J := Ioo (0 : ℝ) r
    have hJ0 : J ⊆ Ioi 0 := fun x hx => hx.1
    have hVY : annulusImage h J ⊆ Y := by
      rintro _ ⟨z, hz, rfl⟩
      have := hrY ‖z‖ ⟨hz.1, hz.2.le⟩ (z.arg / (2 * Real.pi))
      rwa [endPoint, mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.norm_mul_exp_arg_mul_I] at this
    have hV : annulusImage h J = (Y ∪ pts T) ∩ ball c r := by
      ext z
      constructor
      · intro hz
        refine ⟨hYA (hVY hz), ?_⟩
        obtain ⟨w, hw, rfl⟩ := hz
        simpa [h] using hw.2
      · rintro ⟨hz, hzb⟩
        refine ⟨z - c, ⟨norm_pos_iff.2 (sub_ne_zero.2 fun h' => hcA (h' ▸ hz)), ?_⟩, by simp [h]⟩
        exact mem_ball_iff_norm.1 hzb
    have hρ : r / 2 ∈ J := ⟨half_pos hr, by linarith⟩
    have hm0 : ∀ t, h (circlePoint 0 (r / 2) t) ∈ (Y ∪ pts T) ∩ ball c r := fun t =>
      hV ▸ apply_circlePoint_mem (half_pos hr).le hρ t
    have hcyc : ∀ z : FundamentalGroup ((Y ∪ pts T) ∩ ball c r : Set ℂ) ⟨_, hm0 0⟩,
        ∃ k : ℤ, z = FundamentalGroup.fromPath (cls (circleImageLoop h (r / 2) hm0)) ^ k := by
      have hcyc := (exists_zpow_circleImage (h := h) hJ0 ordConnected_Ioo hρ
        fun t => apply_circlePoint_mem (half_pos hr).le hρ t).1
      revert hm0
      rw [← hV]
      exact fun _ => hcyc
    have hVc : IsPathConnected ((Y ∪ pts T) ∩ ball c r) :=
      hV ▸ isPathConnected_annulusImage hJ0 ordConnected_Ioo ⟨_, hρ⟩
    set x : ((Y ∪ pts T) ∩ ball c r : Set ℂ) := ⟨_, hm0 0⟩
    have hxY : (x : ℂ) ∈ Y := hVY (hV.symm ▸ hm0 0)
    have hcont : ContractibleSpace (ball c r) :=
      (convex_ball c r).contractibleSpace ⟨c, mem_ball_self hr⟩
    have hsW : Surjective (FundamentalGroup.map
        (setInclusion (inter_subset_right (s := Y ∪ pts T) (t := ball c r))) x) := fun z =>
      ⟨1, Subsingleton.elim _ _⟩
    let q : Path y₀ (⟨x, hxY⟩ : Y) := PathConnectedSpace.somePath _ _
    let eY := FundamentalGroup.fundamentalGroupMulEquivOfPath q
    let eA := FundamentalGroup.fundamentalGroupMulEquivOfPath (q.map (setInclusion hYA).continuous)
    have hnat : ∀ w, FundamentalGroup.map (setInclusion hYA) ⟨x, hxY⟩ (eY w) =
        eA (FundamentalGroup.map (setInclusion hYA) y₀ w) := fun w => map_equivOfPath _ q w
    have hsA' : Surjective (FundamentalGroup.map (setInclusion hYA) ⟨x, hxY⟩) := fun z => by
      obtain ⟨w, hw⟩ := hsA (eA.symm z)
      exact ⟨eY w, by rw [hnat, hw]; exact eA.apply_symm_apply z⟩
    let χx : FundamentalGroup (Y ∪ pts T : Set ℂ) ⟨x, x.2.1⟩ →* G :=
      χA.comp eA.symm.toMonoidHom
    set γ := FundamentalGroup.fromPath (cls (circleImageLoop h (r / 2) hm0))
    have hc : ∀ t, h (circlePoint 0 (r / 2) t) ∈ Y := fun t => hVY (hV.symm ▸ hm0 t)
    have hlc : IsLoopClass a (cls (circleImageLoop h (r / 2) hc)) :=
      ha.periodLoop_deform (F := fun p => endPoint (some m) ((1 - p.2) * r + p.2 * (r / 2)) p.1)
        (by unfold endPoint; fun_prop) (fun t s => endPoint_periodic _ _ t)
        (fun t s hs => hrY _ ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩ t) _ _ _
        (fun t => by simp) fun t => by simp [h, endPoint, circlePoint, c]
    have hγ1 : χx (FundamentalGroup.map (setInclusion inter_subset_left) x γ) = 1 := by
      have hγY : IsLoopClass
          (FundamentalGroup.fromPath (cls (circleImageLoop h (r / 2) hc)) :
            FundamentalGroup Y ⟨x, hxY⟩) (cls (circleImageLoop h (r / 2) hc)) := by
        refine ⟨Quotient.refl _, Or.inl ?_⟩
        rw [Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_refl,
          ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
          Path.Homotopic.Quotient.trans_refl]
      have hb := hγY.base q.symm
      rw [equivOfPath_symm] at hb
      have h0 : ψ (eY.symm (FundamentalGroup.fromPath (cls (circleImageLoop h (r / 2) hc)))) = 1 :=
          by
        obtain ⟨g, hg | hg⟩ := hlc.exists_conj hb <;>
          simp only [eY, hg, map_mul, map_inv, hψa, inv_one, mul_one, mul_inv_cancel]
      show χA (eA.symm _) = 1
      have e : FundamentalGroup.map (setInclusion inter_subset_left) x γ =
          FundamentalGroup.map (setInclusion hYA) ⟨x, hxY⟩
            (FundamentalGroup.fromPath (cls (circleImageLoop h (r / 2) hc))) := rfl
      rw [e, ← eY.apply_symm_apply
          (FundamentalGroup.fromPath (cls (circleImageLoop h (r / 2) hc))),
        hnat, MulEquiv.symm_apply_apply, hχA]
      exact h0
    obtain ⟨hsurj, χ, hχ⟩ := exists_hom_union hAo isOpen_ball hAc
      ((convex_ball c r).isPathConnected ⟨c, mem_ball_self hr⟩) hVc hYA x hxY γ hcyc hsA' hsW χx
      fun k _ => by rw [map_zpow, map_zpow, hγ1, one_zpow]
    have hWeq : (Y ∪ pts T) ∪ ball c r = W := by
      rw [hW]
      refine subset_antisymm (union_subset (union_subset_union_right _ (image_mono
        (Finset.coe_subset.2 (Finset.subset_insert m T)))) fun z hz => ?_) ?_
      · rcases eq_or_ne z c with rfl | hne
        · exact Or.inr ⟨m, Finset.mem_insert_self m T, rfl⟩
        · refine Or.inl (hVY ⟨z - c, ⟨norm_pos_iff.2 (sub_ne_zero.2 hne), ?_⟩, by simp [h]⟩)
          exact mem_ball_iff_norm.1 hz
      · rintro z (hz | ⟨m', hm', rfl⟩)
        · exact Or.inl (Or.inl hz)
        · rcases Finset.mem_insert.1 hm' with rfl | hm'
          · exact Or.inr (mem_ball_self hr)
          · exact Or.inl (Or.inr ⟨m', hm', rfl⟩)
    subst hWeq
    let eZ := FundamentalGroup.fundamentalGroupMulEquivOfPath
      (q.map (setInclusion (hYA.trans (subset_union_left (t := ball c r)))).continuous)
    have hnatZ : ∀ w, FundamentalGroup.map
        (setInclusion (hYA.trans (subset_union_left (t := ball c r)))) ⟨x, hxY⟩ (eY w) =
          eZ (FundamentalGroup.map
            (setInclusion (hYA.trans (subset_union_left (t := ball c r)))) y₀ w) :=
      fun w => map_equivOfPath _ q w
    refine ⟨hAo.union isOpen_ball,
      hAc.union ((convex_ball c r).isPathConnected ⟨c, mem_ball_self hr⟩) ⟨x, x.2⟩,
      hYA.trans subset_union_left, fun z => ?_, χ.comp eZ.toMonoidHom, fun w => ?_⟩
    · obtain ⟨w, hw⟩ := hsurj (eZ z)
      refine ⟨eY.symm w, eZ.injective ?_⟩
      rw [← hnatZ, MulEquiv.apply_symm_apply, hw]
    · show χ (eZ _) = ψ w
      rw [← hnatZ]
      refine (congrArg χ (map_setInclusion_trans hYA subset_union_left _ (eY w)).symm).trans ?_
      refine (hχ _).trans ?_
      show χA (eA.symm _) = ψ w
      rw [hnat, MulEquiv.symm_apply_apply, hχA]

/-- A homomorphism on a component that kills the sides with a bounded far part and the circles
round punctures is trivial. -/
theorem eq_one_of_bounded_sides (hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j))
    (hd : Pairwise (Disjoint on fun j => range (B j))) (hn : ∀ j, range (B j) ⊆ complement n)
    {Y : Set ℂ} {y₀ : Y} (hY : Y = connectedComponentIn (complement n ∩ coreCompl B) y₀)
    {G : Type*} [Group G] (ψ : FundamentalGroup Y y₀ →* G)
    (hside : ∀ k : ι × Bool, B k.1 (0, coreSide k.2) ∈ Y → none ∉ farEnds n (B k.1) k.2 →
      ∃ (u : ℝ) (h : ∀ t, B k.1 (t, u) ∈ Y) (a : FundamentalGroup Y y₀),
        0 < coreSide k.2 * u ∧ IsLoopClass a (cls (edgeLoop (hB k.1) u h)) ∧ ψ a = 1)
    (hend : ∀ m : Fin n, IsEndIn Y (some m) →
      ∃ (r : ℝ) (hr : 0 < r) (h : ∀ r' ∈ Ioc 0 r, ∀ t, endPoint (some m) r' t ∈ Y)
        (a : FundamentalGroup Y y₀),
          IsLoopClass a (cls (endLoop (some m) r (h r ⟨hr, le_rfl⟩))) ∧ ψ a = 1) :
    ψ = 1 := by
  set Z := connectedComponentIn (complement 0 ∩ coreCompl B) y₀ with hZ
  have hy : (y₀ : ℂ) ∈ complement n ∩ coreCompl B :=
    connectedComponentIn_nonempty_iff.1 (hY ▸ ⟨_, y₀.2⟩)
  have hYZ : Y ⊆ Z := by
    rw [hY, hZ]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hy)
      ((connectedComponentIn_subset _ _).trans fun z hz => ⟨fun k => k.elim0, hz.2⟩)
  obtain ⟨χ, hχ⟩ := exists_comp_eq_filled hB hn hY hZ hYZ ψ hend
  have hn0 : ∀ j, range (B j) ⊆ complement 0 := fun j => complement_zero.symm ▸ subset_univ _
  have hside0 : ∀ k : ι × Bool, B k.1 (0, coreSide k.2) ∈ Z → B k.1 (0, coreSide k.2) ∈ Y := by
    intro k hk
    have hYo : IsOpen Z := hZ ▸ (isOpen_complement_inter_coreCompl hB).connectedComponentIn
    rw [hY]
    exact (isPreconnected_inter_complement (n := n) hYo
      (hZ ▸ isPreconnected_connectedComponentIn)).subset_connectedComponentIn
      ⟨hYZ y₀.2, hy.1⟩ (fun z hz =>
        (⟨hz.2, (connectedComponentIn_subset _ _ (hZ ▸ hz.1)).2⟩ : z ∈ complement n ∩ coreCompl B))
      ⟨hk, hn k.1 (mem_range_self _)⟩
  obtain ⟨-, χ₀, hχ₀⟩ := surjective_and_exists_comp_of_subsingleton_farEnds hB hd hn0
    (y₀ := setInclusion hYZ y₀) hZ ((connectedComponentIn_subset _ _).trans inter_subset_left)
    (fun k _ => subsingleton_of_subsingleton) χ fun k hk he => by
      obtain ⟨u, hu, a, hpos, ha, hψa⟩ := hside k (hside0 k hk) (by
        rw [none_mem_farEnds_iff (hB k.1) (hn k.1)]
        rw [eq_empty_iff_forall_notMem] at he
        exact fun h => he none ((none_mem_farEnds_iff (hB k.1) (hn0 k.1) k.2).2 h))
      exact ⟨u, fun t => hYZ (hu t), FundamentalGroup.map (setInclusion hYZ) y₀ a, hpos,
        ha.map (setInclusion hYZ), by rw [← hψa, hχ]; rfl⟩
  have hconv : Convex ℝ (complement 0) := complement_zero.symm ▸ convex_univ
  have hcont : ContractibleSpace (complement 0) :=
    hconv.contractibleSpace ⟨_, (base 0).2⟩
  ext w
  rw [hχ, hχ₀]
  show χ₀ _ = 1
  rw [Subsingleton.elim (FundamentalGroup.map _ _ (FundamentalGroup.map _ _ w)) 1, map_one]

/-- In a group of exponent two the sides and the ends of a component have product one. -/
theorem prod_sides_mul_prod_ends_eq_one (hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j))
    (hd : Pairwise (Disjoint on fun j => range (B j))) (hn : ∀ j, range (B j) ⊆ complement n)
    {Y : Set ℂ} {y₀ : Y} (hY : Y = connectedComponentIn (complement n ∩ coreCompl B) y₀)
    {A : Type*} [CommGroup A] (hA : ∀ a : A, a * a = 1) (ψ : FundamentalGroup Y y₀ →* A)
    {S : Finset (ι × Bool)} (hS : ∀ k, k ∈ S ↔ B k.1 (0, coreSide k.2) ∈ Y)
    {L : Finset (Option (Fin n))} (hL : ∀ l, l ∈ L ↔ IsEndIn Y l)
    {a : ι × Bool → FundamentalGroup Y y₀} {c : Option (Fin n) → FundamentalGroup Y y₀}
    (ha : ∀ k ∈ S, ∃ (u : ℝ) (h : ∀ t, B k.1 (t, u) ∈ Y),
      0 < coreSide k.2 * u ∧ IsLoopClass (a k) (cls (edgeLoop (hB k.1) u h)))
    (hc : ∀ l ∈ L, ∃ (r : ℝ) (hr : 0 < r) (h : ∀ r' ∈ Ioc 0 r, ∀ t, endPoint l r' t ∈ Y),
      IsLoopClass (c l) (cls (endLoop l r (h r ⟨hr, le_rfl⟩)))) :
    (∏ k ∈ S, ψ (a k)) * ∏ l ∈ L, ψ (c l) = 1 := by
  classical
  have hy : (y₀ : ℂ) ∈ complement n ∩ coreCompl B :=
    connectedComponentIn_nonempty_iff.1 (hY ▸ ⟨_, y₀.2⟩)
  have hkc : ∀ k ∈ S,
      B k.1 (0, coreSide k.2) ∈ connectedComponentIn (complement n ∩ coreCompl B) (y₀ : ℂ) :=
    fun k hk => hY ▸ (hS k).1 hk
  have hYn : Y ⊆ complement n := hY ▸ (connectedComponentIn_subset _ _).trans inter_subset_left
  -- the inner sides and punctures, each with a point
  let out : ι × Bool → Prop := fun k => none ∈ farEnds n (B k.1) k.2
  have hout : ∀ k, out k ↔ ∃ R, ∀ z : ℂ, R < ‖z‖ → z ∈ sideRegion (B k.1) (!k.2) := fun k =>
    none_mem_farEnds_iff (hB k.1) (hn k.1) k.2
  set S₀ := S.filter fun k => ¬out k
  set L₀ : Finset (Fin n) := Finset.univ.filter fun m => some m ∈ L
  let pt : ι × Bool → ℂ := fun k => B k.1 (0, -(2 * coreSide k.2))
  have hpt : ∀ k, pt k ∈ sideRegion (B k.1) (!k.2) := fun k =>
    apply_mem_sideRegion (hB k.1) 0 (by cases k.2 <;> simp [coreSide])
  have hptY : ∀ k ∈ S, pt k ∉ Y := fun k hk h => disjoint_left.1 (disjoint_sideRegion (hB k.1) k.2)
    (component_subset_sideRegion (hkc k hk) (hY ▸ h)) (hpt k)
  have hmY : ∀ m : Fin n, ((m : ℕ) : ℂ) ∉ Y := fun m h => hYn h m rfl
  -- the parity homomorphism of each inner side and puncture, with its value
  have hside : ∀ p : ℂ, p ∉ Y → ∀ v : A, ∀ χ : FundamentalGroup Y y₀ →* A,
      (∀ {b : ℝ × ℝ → ℂ} (hb : IsAnnularBand 𝓘(ℝ, ℂ) b) {s : Bool}
        (_ : ∀ q, b q = p → coreSide s * q.2 ≤ -1) {u : ℝ} (he : ∀ t, b (t, u) ∈ Y)
        (z : FundamentalGroup Y y₀), 0 < coreSide s * u → IsLoopClass z (cls (edgeLoop hb u he)) →
          (((p ∈ sideRegion b (!s)) ↔ ∃ R, ∀ w : ℂ, R < ‖w‖ → w ∈ sideRegion b (!s)) → χ z = 1) ∧
          (¬((p ∈ sideRegion b (!s)) ↔ ∃ R, ∀ w : ℂ, R < ‖w‖ → w ∈ sideRegion b (!s)) → χ z = v)) →
      ∀ k' ∈ S, (∀ q, B k'.1 q = p → coreSide k'.2 * q.2 ≤ -1) →
        χ (a k') = if (p ∈ sideRegion (B k'.1) (!k'.2) ↔ out k') then 1 else v := by
    intro p hp v χ hχ k' hk' hq
    obtain ⟨u, hu, hpos, hcl⟩ := ha k' hk'
    obtain ⟨h1, h2⟩ := hχ (hB k'.1) hq hu (a k') hpos hcl
    rw [hout]
    split_ifs with h
    exacts [h1 h, h2 h]
  have hinner : ∀ k ∈ S₀, ∃ χ : FundamentalGroup Y y₀ →* A,
      (∀ k' ∈ S, χ (a k') = if k' = k ∨ out k' then ψ (a k) else 1) ∧
      ∀ l ∈ L, χ (c l) = if l = none then ψ (a k) else 1 := by
    intro k hk₀
    obtain ⟨hk, hko⟩ := Finset.mem_filter.1 hk₀
    obtain ⟨χ, hχb, hχs, hχn⟩ := exists_parityHom y₀ (hptY k hk) hA (ψ (a k))
    refine ⟨χ, fun k' hk' => ?_, fun l hl => ?_⟩
    · rw [hside _ (hptY k hk) _ χ (fun hb _ h _ he z => hχb hb h he z) k' hk' fun q hq => ?_]
      · by_cases hkk : k' = k
        · subst hkk
          simp [hpt, hko]
        · have hnot : pt k ∉ sideRegion (B k'.1) (!k'.2) := fun h =>
            disjoint_left.1 (disjoint_sideRegion (hB k'.1) k'.2)
              (farSide_subset hB hd hn (Ne.symm hkk) (hkc k hk) (hkc k' hk') (Or.inl (hpt k))) h
          simp [hnot, hkk]
      · by_cases hkk : k'.1 = k.1
        · obtain rfl := eq_of_fst_eq hB (hkc k' hk') (hkc k hk) hkk
          rw [((hB k'.1).injective_mod _ _ hq).1]
          cases k'.2 <;> simp [coreSide]
        · exact (disjoint_left.1 (hd hkk) ⟨q, hq⟩ (mem_range_self _)).elim
    · obtain ⟨r, hr, hrY, hcl⟩ := hc l hl
      cases l with
      | none => simpa using hχn hr hrY _ hcl
      | some m =>
        simpa using (hχs m hr hrY _ hcl).2 fun h => hn k.1 (mem_range_self _) m h
  have hpunct : ∀ m ∈ L₀, ∃ χ : FundamentalGroup Y y₀ →* A,
      (∀ k' ∈ S, χ (a k') = if out k' then ψ (c (some m)) else 1) ∧
      ∀ l ∈ L, χ (c l) = if l = some m ∨ l = none then ψ (c (some m)) else 1 := by
    intro m hm
    have hmL : some m ∈ L := by simpa [L₀] using hm
    obtain ⟨χ, hχb, hχs, hχn⟩ := exists_parityHom y₀ (hmY m) hA (ψ (c (some m)))
    refine ⟨χ, fun k' hk' => ?_, fun l hl => ?_⟩
    · rw [hside _ (hmY m) _ χ (fun hb _ h _ he z => hχb hb h he z) k' hk'
        fun q hq => absurd hq (fun h => hn k'.1 (mem_range_self q) m h)]
      have hnot : ((m : ℕ) : ℂ) ∉ sideRegion (B k'.1) (!k'.2) := fun h =>
        notMem_farEnds_of_isEndIn hB hn (hkc k' hk') (hY ▸ (hL _).1 hmL)
          ((some_mem_farEnds (hB k'.1) (hn k'.1)).2 h)
      simp [hnot]
    · obtain ⟨r, hr, hrY, hcl⟩ := hc l hl
      cases l with
      | none => simpa using hχn hr hrY _ hcl
      | some m' =>
        obtain ⟨h1, h2⟩ := hχs m' hr hrY _ hcl
        by_cases hmm : m' = m
        · subst hmm; simpa using h1 rfl
        · simpa [hmm] using h2 fun h => hmm (Fin.ext (Nat.cast_injective (R := ℂ) h)).symm
  choose! χS hχSa hχSc using hinner
  choose! χL hχLa hχLc using hpunct
  let φ : FundamentalGroup Y y₀ →* A := (∏ k ∈ S₀, χS k) * ∏ m ∈ L₀, χL m
  set P := (∏ k ∈ S₀, ψ (a k)) * ∏ m ∈ L₀, ψ (c (some m))
  have hφ : ∀ z, φ z = (∏ k ∈ S₀, χS k z) * ∏ m ∈ L₀, χL m z := fun z => by
    simp [φ, MonoidHom.finsetProd_apply]
  have hφin : ∀ k ∈ S₀, φ (a k) = ψ (a k) := fun k hk => by
    obtain ⟨hkS, hko⟩ := Finset.mem_filter.1 hk
    rw [hφ, Finset.prod_congr rfl fun k' hk' => hχSa k' hk' k hkS,
      Finset.prod_congr rfl fun m hm => hχLa m hm k hkS]
    simp [hko, hk]
  have hφm : ∀ m ∈ L₀, φ (c (some m)) = ψ (c (some m)) := fun m hm => by
    have hmL : some m ∈ L := by simpa [L₀] using hm
    rw [hφ, Finset.prod_congr rfl fun k' hk' => hχSc k' hk' _ hmL,
      Finset.prod_congr rfl fun m' hm' => hχLc m' hm' _ hmL]
    simp [hm]
  have hφout : ∀ k ∈ S, out k → φ (a k) = P := fun k hk ho => by
    rw [hφ, Finset.prod_congr rfl fun k' hk' => hχSa k' hk' k hk,
      Finset.prod_congr rfl fun m hm => hχLa m hm k hk]
    simp [ho, P]
  have hφnone : none ∈ L → φ (c none) = P := fun h => by
    rw [hφ, Finset.prod_congr rfl fun k' hk' => hχSc k' hk' _ h,
      Finset.prod_congr rfl fun m hm => hχLc m hm _ h]
    simp [P]
  -- the difference kills all inner classes, so it is trivial
  have hψφ : ψ * φ = 1 := by
    refine eq_one_of_bounded_sides hB hd hn hY _ (fun k hk ho => ?_) fun m hm => ?_
    · obtain ⟨u, hu, hpos, hcl⟩ := ha k ((hS k).2 hk)
      refine ⟨u, hu, a k, hpos, hcl, ?_⟩
      rw [MonoidHom.mul_apply, hφin k (Finset.mem_filter.2 ⟨(hS k).2 hk, ho⟩), hA]
    · have hmL := (hL _).2 hm
      obtain ⟨r, hr, hrY, hcl⟩ := hc _ hmL
      refine ⟨r, hr, hrY, c (some m), hcl, ?_⟩
      rw [MonoidHom.mul_apply, hφm m (by simpa [L₀] using hmL), hA]
  have heq : ∀ z, ψ z = φ z := fun z => by
    have h := DFunLike.congr_fun hψφ z
    rw [MonoidHom.mul_apply, MonoidHom.one_apply] at h
    rw [eq_inv_of_mul_eq_one_left h, inv_eq_iff_mul_eq_one, hA]
  -- exactly one side or end reaches infinity
  have hlast : ((S.filter out).card : ℕ) + (if none ∈ L then 1 else 0) = 1 := by
    have huniq : ∀ k ∈ S, out k → ∀ k' ∈ S, out k' → k = k' := fun k hk ho k' hk' ho' => by
      by_contra hne
      exact disjoint_left.1 (disjoint_farEnds hB hd hn hne (hkc k hk) (hkc k' hk')) ho ho'
    by_cases hn0 : none ∈ L
    · rw [if_pos hn0, Finset.filter_false_of_mem fun k hk ho =>
        notMem_farEnds_of_isEndIn hB hn (hkc k hk) (hY ▸ (hL none).1 hn0) ho]
      rfl
    · rw [if_neg hn0, add_zero, Finset.card_eq_one]
      obtain ⟨k, hk, hko⟩ : ∃ k ∈ S, out k := by
        by_contra! hall
        refine hn0 ((hL none).2 ?_)
        have hR : ∀ k ∈ S, ∃ R, ∀ z : ℂ, R < ‖z‖ → z ∈ sideRegion (B k.1) k.2 := fun k hk => by
          obtain ⟨R, s, hR⟩ := exists_forall_lt_norm (hB k.1)
          rcases Bool.eq_or_eq_not s k.2 with rfl | rfl
          · exact ⟨R, hR⟩
          · exact absurd ((hout k).2 ⟨R, hR⟩) (hall k hk)
        choose! R hR using hR
        refine (isEndIn_none (W := {z | ∀ k ∈ S, z ∈ sideRegion (B k.1) k.2})
          (R := ∑ k ∈ S, |R k|) fun z hz k hk => hR k hk z (lt_of_le_of_lt ((le_abs_self _).trans
            (Finset.single_le_sum (fun k' _ => abs_nonneg (R k')) hk)) hz)).mono ?_
        rintro z ⟨hz, hzn⟩
        rw [hY, connectedComponentIn_eq_iInter hB hd hn hy]
        exact ⟨hzn, fun k hk => hz k ((hS k).2 (hY ▸ hk))⟩
      exact ⟨k, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨hk, hko⟩, fun k' hk' =>
        huniq k' (Finset.mem_filter.1 hk').1 (Finset.mem_filter.1 hk').2 k hk hko⟩⟩
  have hLprod : ∏ l ∈ L, ψ (c l) =
      (if none ∈ L then ψ (c none) else 1) * ∏ m ∈ L₀, ψ (c (some m)) := by
    conv_lhs => rw [show L = Finset.univ.filter (· ∈ L) by simp]
    rw [Finset.prod_filter, Fintype.prod_option, Finset.prod_filter]
  have hSprod : ∏ k ∈ S, ψ (a k) = P ^ (S.filter out).card * ∏ k ∈ S₀, ψ (a k) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S out,
      Finset.prod_eq_pow_card fun k hk => ?_]
    rw [heq, hφout k (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hk).2]
  rw [hSprod, hLprod, mul_mul_mul_comm]
  show (P ^ _ * _) * P = 1
  by_cases hn0 : none ∈ L
  · rw [if_pos hn0] at hlast ⊢
    rw [heq, hφnone hn0, show (S.filter out).card = 0 by omega, pow_zero, one_mul, hA]
  · rw [if_neg hn0] at hlast ⊢
    rw [show (S.filter out).card = 1 by omega, pow_one, mul_one, hA]

/-- In a group of exponent two a core is the product of the elements of the ends beyond it. -/
theorem map_eq_prod_farEnds {b : ℝ × ℝ → ℂ} (hb : IsAnnularBand 𝓘(ℝ, ℂ) b)
    (hn : range b ⊆ complement n) (s : Bool) {A : Type*} [CommGroup A] (hA : ∀ a : A, a * a = 1)
    (ψ : FundamentalGroup (complement n) (base n) →* A) {L : Finset (Option (Fin n))}
    (hL : ∀ l, l ∈ L ↔ l ∈ farEnds n b s) {u : ℝ} {z : FundamentalGroup (complement n) (base n)}
    (hz : IsLoopClass z (cls (edgeLoop hb u fun t => hn (mem_range_self (t, u))))) :
    ψ z = ∏ l ∈ L, ψ (endWord l) := by
  classical
  let B : PUnit.{1} → ℝ × ℝ → ℂ := fun _ => b
  have hB : ∀ j, IsAnnularBand 𝓘(ℝ, ℂ) (B j) := fun _ => hb
  have hd : Pairwise (Disjoint on fun j => range (B j)) :=
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have hcc : complement n ∩ coreCompl B = complement n \ range fun t => b (t, 0) := by
    ext w; simp [coreCompl, B]
  set y : ℂ := b (0, coreSide (!s))
  set Y := connectedComponentIn (complement n ∩ coreCompl B) y with hYd
  have hYeq : Y = sideRegion b (!s) ∩ complement n := by
    rw [hYd, hcc]; exact connectedComponentIn_side hb hn (!s)
  have hyY : y ∈ Y :=
    hYeq ▸ ⟨apply_mem_sideRegion hb 0 (by simp [coreSide_mul_self]), hn (mem_range_self _)⟩
  have hYn : Y ⊆ complement n := hYeq ▸ inter_subset_right
  have hYp : IsPathConnected Y :=
    ((hYd ▸ (isOpen_complement_inter_coreCompl hB).connectedComponentIn :
      IsOpen Y).isConnected_iff_isPathConnected).1 ⟨⟨y, hyY⟩, isPreconnected_connectedComponentIn⟩
  have hpc : PathConnectedSpace Y := isPathConnected_iff_pathConnectedSpace.1 hYp
  have hpc' : PathConnectedSpace (complement n) := isPathConnected_iff_pathConnectedSpace.1
    ((isOpen_complement.isConnected_iff_isPathConnected).1 ⟨⟨_, (base n).2⟩, by
      simpa using isPreconnected_inter_complement (n := n) isOpen_univ isPreconnected_univ⟩)
  let w : Path (setInclusion hYn ⟨y, hyY⟩) (base n) := PathConnectedSpace.somePath _ _
  let ψ' : FundamentalGroup Y ⟨y, hyY⟩ →* A :=
    ψ.comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath w).toMonoidHom.comp
      (FundamentalGroup.map (setInclusion hYn) ⟨y, hyY⟩))
  -- the classes in the far part
  have hu : ∀ t, b (t, coreSide (!s)) ∈ Y := fun t =>
    hYeq ▸ ⟨apply_mem_sideRegion hb t (by simp [coreSide_mul_self]), hn (mem_range_self _)⟩
  obtain ⟨a, ha⟩ := exists_isLoopClass (⟨y, hyY⟩ : Y) (cls (edgeLoop hb (coreSide (!s)) hu))
  have hmem : ∀ l, l ∈ L → IsEndIn Y l := fun l hl =>
    hYeq ▸ (mem_farEnds hb hn).1 ((hL l).1 hl)
  have hc : ∀ l, ∃ a : FundamentalGroup Y ⟨y, hyY⟩, l ∈ L →
      (∃ (r : ℝ) (hr : 0 < r) (h : ∀ r' ∈ Ioc 0 r, ∀ t, endPoint l r' t ∈ Y),
        IsLoopClass a (cls (endLoop l r (h r ⟨hr, le_rfl⟩)))) ∧ ψ' a = ψ (endWord l) := fun l => by
    by_cases hl : l ∈ L
    swap
    · exact ⟨1, fun h => absurd h hl⟩
    obtain ⟨r, hr, hrY⟩ := hmem l hl
    set r' := min r ((n : ℝ) + 4)⁻¹
    have hr' : 0 < r' := lt_min hr (by positivity)
    have hrY' : ∀ q ∈ Ioc 0 r', ∀ t, endPoint l q t ∈ Y := fun q hq =>
      hrY q ⟨hq.1, hq.2.trans (min_le_left _ _)⟩
    obtain ⟨c, hc⟩ := exists_isLoopClass (⟨y, hyY⟩ : Y)
      (cls (endLoop l r' (hrY' r' ⟨hr', le_rfl⟩)))
    refine ⟨c, fun _ => ⟨⟨r', hr', hrY', hc⟩, ?_⟩⟩
    have hc' : IsLoopClass (FundamentalGroup.fundamentalGroupMulEquivOfPath w
        (FundamentalGroup.map (setInclusion hYn) ⟨y, hyY⟩ c))
        (cls (endLoop l r' fun t => hYn (hrY' r' ⟨hr', le_rfl⟩ t))) :=
      ((hc.map (setInclusion hYn)).base w : _)
    obtain ⟨g, hg | hg⟩ := exists_eq_conj_endWord hr' (mul_le_one_of_le_inv (min_le_right _ _)) hc'
    · show ψ _ = _
      rw [show (FundamentalGroup.fundamentalGroupMulEquivOfPath w).toMonoidHom.comp
        (FundamentalGroup.map (setInclusion hYn) ⟨y, hyY⟩) c = g * endWord l * g⁻¹ from hg,
        map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    · show ψ _ = _
      rw [show (FundamentalGroup.fundamentalGroupMulEquivOfPath w).toMonoidHom.comp
        (FundamentalGroup.map (setInclusion hYn) ⟨y, hyY⟩) c = g * (endWord l)⁻¹ * g⁻¹ from hg,
        map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, inv_eq_iff_mul_eq_one, hA]
  choose c hc using hc
  have hmain := prod_sides_mul_prod_ends_eq_one (y₀ := ⟨y, hyY⟩) (n := n) hB hd (fun _ => hn)
    hYd hA ψ' (S := {(PUnit.unit, !s)})
    (fun k => by
      obtain ⟨⟨⟩, s'⟩ := k
      show (PUnit.unit, s') ∈ ({(PUnit.unit, !s)} : Finset _) ↔ b (0, coreSide s') ∈ Y
      rw [Finset.mem_singleton, Prod.mk.injEq, eq_self_iff_true, true_and]
      refine ⟨fun h => h ▸ hu 0, fun h => ?_⟩
      by_contra hne
      rw [hYeq] at h
      refine disjoint_left.1 (disjoint_sideRegion hb s) (apply_mem_sideRegion hb 0 ?_) h.1
      cases s <;> cases s' <;> simp_all [coreSide])
    (L := L) (fun l => ⟨hmem l, fun h => (hL l).2 ((mem_farEnds hb hn).2 (hYeq ▸ h))⟩)
    (a := fun _ => a) (c := c)
    (fun k hk => by
      obtain rfl := Finset.mem_singleton.1 hk
      exact ⟨coreSide (!s), hu, by simp [coreSide_mul_self], ha⟩)
    fun l hl => (hc l hl).1
  rw [Finset.prod_singleton, Finset.prod_congr rfl fun l hl => (hc l hl).2] at hmain
  have hz' : IsLoopClass (FundamentalGroup.fundamentalGroupMulEquivOfPath w
      (FundamentalGroup.map (setInclusion hYn) ⟨y, hyY⟩ a))
      (cls (edgeLoop hb u fun t => hn (mem_range_self (t, u)))) :=
    isLoopClass_edgeLoop_congr hb (u := coreSide (!s))
      (h := fun t => hn (mem_range_self (t, coreSide (!s))))
      (fun t v _ => hn (mem_range_self (t, v))) ((ha.map (setInclusion hYn)).base w)
  rw [hz.map_eq hz' hA ψ]
  refine (eq_inv_of_mul_eq_one_left (a := ψ' a) hmain).trans ?_
  rw [inv_eq_iff_mul_eq_one, hA]

end Canon.AxisPunctures

end
