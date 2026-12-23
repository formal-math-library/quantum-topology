import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Components
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Tree
import Canon.Other.Proofs.Lemmas.Topology.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Walls lifted to the universal cover

Collared walls with injecting fundamental groups in a space lift to collared walls in a simply
connected covering: the components over the collars are copies of universal covers of the walls
times the interval. So the universal cover is exhausted by 3-balls when those of the walls are
exhausted by discs and those of the pieces by 3-balls. This is the step of a hierarchy.

## Main results

* `Canon.CollaredWalls.exists_lift`: the walls upstairs.
* `Canon.CollaredWalls.homotopic_refl_of_piece`: the pieces have injecting fundamental groups.
* `Canon.CollaredWalls.isBallExhausted_universalCover`: the step of a hierarchy.
-/

noncomputable section

open Set Topology Function TopologicalSpace
open scoped unitInterval

namespace Canon

universe u v

/-- A universal cover times a convex set of heights. -/
theorem IsUniversalCover.prodMap_id_of_convex {V S : Type*} [TopologicalSpace V]
    [TopologicalSpace S] {q : V → S} (hq : IsUniversalCover q) {J : Set ℝ} (hJ : Convex ℝ J)
    (hne : J.Nonempty) : IsUniversalCover (Prod.map q (id : J → J)) := by
  refine ⟨?_, hq.surjective.prodMap surjective_id, ?_⟩
  · have := (isCoveringMap_iff_isCoveringMapOn_univ.1 hq.isCoveringMap).prodMap_id (Y := J)
    rwa [univ_prod_univ, ← isCoveringMap_iff_isCoveringMapOn_univ] at this
  · have := hJ.contractibleSpace hne
    have := hq.simplyConnectedSpace
    obtain ⟨e⟩ := ContractibleSpace.hequiv_unit J
    exact (((ContinuousMap.HomotopyEquiv.refl V).prodCongr e).trans
      (Homeomorph.prodUnique V Unit).toHomotopyEquiv).simplyConnectedSpace

namespace CollaredWalls

variable {ι : Type v} {X : Type u} [TopologicalSpace X] (𝒲 : CollaredWalls ι X)

/-- A collar read as a homeomorphism onto its range. -/
def collarHomeomorph (i : ι) : 𝒲.wall i × Icc (-2 : ℝ) 2 ≃ₜ range (𝒲.collar i) :=
  (𝒲.isClosedEmbedding i).isEmbedding.toHomeomorph

/-- If the loops of a wall that die in the space die in the wall, so do those of its collar. -/
theorem homotopic_refl_of_collar (i : ι)
    (hinj : ∀ (a : 𝒲.wall i) (γ : Path a a),
      (γ.map continuous_subtype_val).Homotopic (Path.refl (a : X)) → γ.Homotopic (Path.refl a))
    (b : range (𝒲.collar i)) (γ : Path b b)
    (hγ : (γ.map continuous_subtype_val).Homotopic (Path.refl (b : X))) :
    γ.Homotopic (Path.refl b) := by
  obtain ⟨⟨a, t⟩, rfl⟩ := (𝒲.collarHomeomorph i).surjective b
  let e := 𝒲.collarHomeomorph i
  let γ' : Path (a, t) (a, t) := (γ.map e.symm.continuous).cast
    (e.symm_apply_apply _).symm (e.symm_apply_apply _).symm
  let δ : Path a a := γ'.map continuous_fst
  let h : Path t t := γ'.map continuous_snd
  have hJ := (convex_Icc (-2 : ℝ) 2).contractibleSpace ⟨0, by norm_num⟩
  obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic h (Path.refl t)
  have h1 : γ'.Homotopic (δ.prod (Path.refl t)) := by
    have h2 : (δ.prod h).Homotopic (δ.prod (Path.refl t)) :=
      ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.refl δ) K⟩
    convert h2 using 1
    ext s <;> rfl
  have hγe : γ = γ'.map e.continuous := by
    ext s
    exact (congrArg Subtype.val (e.apply_symm_apply (γ s))).symm
  let f : C(𝒲.wall i, X) := ⟨fun x => 𝒲.collar i (x, ⟨0, by norm_num⟩),
    (𝒲.isClosedEmbedding i).continuous.comp (by fun_prop)⟩
  let g : C(𝒲.wall i, X) :=
    ⟨fun x => 𝒲.collar i (x, t), (𝒲.isClosedEmbedding i).continuous.comp (by fun_prop)⟩
  let F : f.Homotopy g :=
    { toFun := fun z => 𝒲.collar i (z.2, ⟨z.1 * t, by
        obtain ⟨h1, h2⟩ := t.2
        constructor <;> nlinarith [z.1.2.1, z.1.2.2]⟩)
      continuous_toFun := (𝒲.isClosedEmbedding i).continuous.comp (by fun_prop)
      map_zero_left := fun x => by simp [f]
      map_one_left := fun x => by simp [g] }
  have hg : (δ.map g.continuous).Homotopic (Path.refl (g a)) := by
    have h2 : (γ.map continuous_subtype_val).Homotopic
        ((δ.prod (Path.refl t)).map (𝒲.isClosedEmbedding i).continuous) := by
      have h3 := h1.map ⟨fun q => (e q : X), continuous_subtype_val.comp e.continuous⟩
      convert h3 using 1
      rw [hγe]
      rfl
    exact h2.symm.trans hγ
  have hf : (δ.map f.continuous).Homotopic (Path.refl (f a)) := by
    have h5 := Path.Homotopic.map_trans_evalAt F δ
    rw [← Path.Homotopic.Quotient.eq] at h5 hg ⊢
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl] at h5 hg ⊢
    rw [hg, Path.Homotopic.Quotient.trans_refl] at h5
    have h6 := congrArg (fun z => z.trans (Path.Homotopic.Quotient.mk (F.evalAt a)).symm) h5
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] using h6
  have hδ : δ.Homotopic (Path.refl a) := hinj a δ (by
    have h7 := hf.pathCast (𝒲.collar_zero i a).symm (𝒲.collar_zero i a).symm
    convert h7 using 1
    · ext s
      exact (𝒲.collar_zero i (δ s)).symm
    · ext s
      exact (𝒲.collar_zero i a).symm)
  obtain ⟨K'⟩ := hδ
  have h8 : γ'.Homotopic (Path.refl (a, t)) := h1.trans (by
    have h9 : (δ.prod (Path.refl t)).Homotopic ((Path.refl a).prod (Path.refl t)) :=
      ⟨Path.Homotopic.prodHomotopy K' (Path.Homotopy.refl _)⟩
    convert h9 using 1
    ext s <;> rfl)
  rw [hγe]
  exact h8.map ⟨e, e.continuous⟩

/-- Collared walls with injecting fundamental groups lift to collared walls of a simply
connected covering, exhausted by discs when the universal covers of the walls are. -/
theorem exists_lift {W : Type u} [TopologicalSpace W] [T2Space W] [LocallyPathConnectedSpace X]
    {p : W → X} (hp : IsUniversalCover p)
    (hwall : ∀ i, LocallyPathConnectedSpace (𝒲.wall i) ∧
      (∀ (a : 𝒲.wall i) (γ : Path a a),
        (γ.map continuous_subtype_val).Homotopic (Path.refl (a : X)) →
          γ.Homotopic (Path.refl a)) ∧
      ∃ (V : Type u) (_ : TopologicalSpace V) (q : V → 𝒲.wall i),
        IsUniversalCover q ∧ IsBallExhausted 2 (univ : Set V)) :
    ∃ (ι' : Type (max u v)) (𝒲' : CollaredWalls ι' W),
      (∀ k, IsBallExhausted 2 (𝒲'.wall k)) ∧ 𝒲'.core ∅ = p ⁻¹' 𝒲.core ∅ := by
  classical
  have := hp.simplyConnectedSpace
  have hpc := hp.isCoveringMap
  have : LocallyPathConnectedSpace W :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hpc.isLocalHomeomorph
  choose hlpc hinj V tV q hq hV using hwall
  have hQ : ∀ i, IsUniversalCover
      (𝒲.collarHomeomorph i ∘ Prod.map (q i) (id : Icc (-2 : ℝ) 2 → Icc (-2 : ℝ) 2)) := fun i => by
    obtain ⟨h1, h2, h3⟩ := (hq i).prodMap_id_of_convex (convex_Icc (-2 : ℝ) 2) ⟨0, by norm_num⟩
    exact ⟨h1.homeomorph_comp _, (𝒲.collarHomeomorph i).surjective.comp h2, h3⟩
  have hA : ∀ i, LocallyPathConnectedSpace (range (𝒲.collar i)) := fun i => by
    have := hlpc i
    have := (convex_Icc (-2 : ℝ) 2).locallyPathConnectedSpace
    exact locallyPathConnectedSpace_of_isLocalHomeomorph
      (𝒲.collarHomeomorph i).symm.isLocalHomeomorph
  -- the components over the collars
  let pre : ι → Set W := fun i => p ⁻¹' range (𝒲.collar i)
  have hpre : ∀ i, IsClosed (pre i) := fun i =>
    (𝒲.isClosedEmbedding i).isClosed_range.preimage hpc.continuous
  let ι' := Σ i, {K : Set W // ∃ x ∈ pre i, K = connectedComponentIn (pre i) x}
  have hF : ∀ k : ι', ∃ F : V k.1 × Icc (-2 : ℝ) 2 → W, IsEmbedding F ∧
      (∀ v, p (F v) = 𝒲.collar k.1 (q k.1 v.1, v.2)) ∧ range F = k.2.1 := by
    rintro ⟨i, _, x, hx, rfl⟩
    have := hA i
    obtain ⟨F, h1, h2, h3⟩ := (hQ i).exists_isEmbedding_component hpc
      (𝒲.homotopic_refl_of_collar i (hinj i)) hx
    exact ⟨F, h1, h2, h3⟩
  choose F hFe hFp hFr using hF
  have hclosed : ∀ k : ι', IsClosed (k.2.1) := fun ⟨i, _, x, hx, e⟩ => by
    subst e
    exact closure_subset_iff_isClosed.1
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset _ _) (hpre i)))
  have hcomp : ∀ (k : ι') {w : W}, w ∈ k.2.1 →
      w ∈ pre k.1 ∧ k.2.1 = connectedComponentIn (pre k.1) w := fun ⟨i, _, x, hx, e⟩ w hw => by
    subst e
    exact ⟨connectedComponentIn_subset _ _ hw, connectedComponentIn_eq hw⟩
  have heq : ∀ {k l : ι'} {w : W}, w ∈ k.2.1 → w ∈ l.2.1 → k.1 = l.1 → k = l := by
    rintro ⟨i, K⟩ ⟨j, L⟩ w hk hl (rfl : i = j)
    have : K = L := Subtype.ext ((hcomp ⟨i, K⟩ hk).2.trans (hcomp ⟨i, L⟩ hl).2.symm)
    rw [this]
  -- near a point of it a component is alone
  have hnear : ∀ i, ∀ w, ∃ O ∈ 𝓝 w, ∀ k : ι', k.1 = i → (k.2.1 ∩ O).Nonempty →
      w ∈ k.2.1 := fun i w => by
    by_cases hw : w ∈ pre i
    · have := hA i
      have hr := ((isCoveringMap_iff_isCoveringMapOn_univ.1 hpc).mono (subset_univ
        (range (𝒲.collar i)))).isCoveringMap_restrictPreimage.isLocalHomeomorph
      have : LocallyPathConnectedSpace (pre i) :=
        locallyPathConnectedSpace_of_isLocalHomeomorph hr
      obtain ⟨O, hO, hOK⟩ := isOpen_induced_iff.1
        (isOpen_connectedComponent (x := (⟨w, hw⟩ : pre i)))
      have hwO : (⟨w, hw⟩ : pre i) ∈ (Subtype.val : pre i → W) ⁻¹' O :=
        hOK.ge mem_connectedComponent
      refine ⟨O, hO.mem_nhds hwO, ?_⟩
      rintro k rfl ⟨y, hy, hyO⟩
      have hy' : y ∈ connectedComponentIn (pre k.1) w := by
        rw [connectedComponentIn_eq_image hw]
        exact ⟨⟨y, (hcomp k hy).1⟩, hOK.le hyO, rfl⟩
      rw [(hcomp k hy).2, ← connectedComponentIn_eq hy']
      exact mem_connectedComponentIn hw
    · refine ⟨(pre i)ᶜ, (hpre i).isOpen_compl.mem_nhds hw, ?_⟩
      rintro k rfl ⟨y, hy, hyO⟩
      exact absurd (hcomp k hy).1 hyO
  let middle : ∀ k : ι', V k.1 → W := fun k v => F k (v, ⟨0, by norm_num⟩)
  have hmid : ∀ k, IsEmbedding (middle k) := fun k =>
    (hFe k).comp (isEmbedding_prodMkLeft _)
  have hrange : ∀ k, range (F k ∘ Prod.map (hmid k).toHomeomorph.symm id) = k.2.1 := fun k => by
    rw [((hmid k).toHomeomorph.symm.surjective.prodMap surjective_id).range_comp, hFr]
  let 𝒲' : CollaredWalls ι' W :=
    { wall := fun k => range (middle k)
      collar := fun k => F k ∘ Prod.map (hmid k).toHomeomorph.symm id
      isConnected := fun k => by
        have := (hq k.1).simplyConnectedSpace
        exact isConnected_range (hmid k).continuous
      isClosedEmbedding := fun k => by
        refine ⟨(hFe k).comp ((hmid k).toHomeomorph.symm.isEmbedding.prodMap IsEmbedding.id), ?_⟩
        rw [hrange]
        exact hclosed k
      collar_zero := fun k x => congrArg Subtype.val ((hmid k).toHomeomorph.apply_symm_apply x)
      isOpen_inside := fun k => by
        have himg : (F k ∘ Prod.map (hmid k).toHomeomorph.symm id) '' {z | |(z.2 : ℝ)| < 2} =
            k.2.1 ∩ p ⁻¹' (𝒲.collar k.1 '' {z | |(z.2 : ℝ)| < 2}) := by
          ext w
          constructor
          · rintro ⟨z, hz, rfl⟩
            exact ⟨hFr k ▸ mem_range_self _, _, hz, (hFp k _).symm⟩
          · rintro ⟨hw, z, hz, hzw⟩
            obtain ⟨⟨v, t⟩, rfl⟩ := hFr k ▸ hw
            rw [hFp] at hzw
            have hzt := (𝒲.isClosedEmbedding k.1).injective hzw
            refine ⟨((hmid k).toHomeomorph v, t), ?_, by simp⟩
            rw [hzt] at hz
            exact hz
        rw [himg, isOpen_iff_mem_nhds]
        rintro w ⟨hw, hwp⟩
        have hw0 := (hcomp k hw).1
        obtain ⟨O, hO, hOk⟩ := hnear k.1 w
        filter_upwards [hO, ((𝒲.isOpen_inside k.1).preimage hpc.continuous).mem_nhds hwp]
          with y hyO hyp
        refine ⟨?_, hyp⟩
        have hy : y ∈ pre k.1 := image_subset_range _ _ hyp
        let l : ι' := ⟨k.1, _, y, hy, rfl⟩
        have hly : y ∈ l.2.1 := mem_connectedComponentIn hy
        exact heq (hOk l rfl ⟨y, hly, hyO⟩) hw rfl ▸ hly
      disjoint := fun k l hkl => by
        simp only [hrange]
        refine disjoint_left.2 fun w hk hl => hkl (heq hk hl ?_)
        by_contra hne
        exact disjoint_left.1 (𝒲.disjoint hne) (hcomp k hk).1 (hcomp l hl).1
      locallyFinite := fun w => by
        obtain ⟨U, hU, hfin⟩ := 𝒲.locallyFinite (p w)
        choose O hO hOk using fun i => hnear i w
        refine ⟨p ⁻¹' U ∩ ⋂ i ∈ hfin.toFinset, O i,
          Filter.inter_mem (hpc.continuous.continuousAt hU)
            ((Filter.biInter_finset_mem _).2 fun i _ => hO i), ?_⟩
        refine Finite.of_finite_image (f := Sigma.fst)
          (hfin.subset ?_) fun k hk l hl (hkl : k.1 = l.1) => ?_
        · rintro _ ⟨k, ⟨y, hy, hyU, -⟩, rfl⟩
          replace hy : y ∈ k.2.1 := hrange k ▸ hy
          exact ⟨p y, (hcomp k hy).1, hyU⟩
        · have hin : ∀ k : ι', k ∈ {k | (range (F k ∘ Prod.map (hmid k).toHomeomorph.symm id) ∩
              (p ⁻¹' U ∩ ⋂ i ∈ hfin.toFinset, O i)).Nonempty} → w ∈ k.2.1 := fun k hk => by
            obtain ⟨y, hy, hyU, hyO⟩ := hk
            replace hy : y ∈ k.2.1 := hrange k ▸ hy
            exact hOk k.1 k rfl ⟨y, hy, mem_iInter₂.1 hyO k.1
              (hfin.mem_toFinset.2 ⟨p y, (hcomp k hy).1, hyU⟩)⟩
          exact heq (hin k hk) (hin l hl) hkl }
  have hcore : 𝒲'.core ∅ = p ⁻¹' 𝒲.core ∅ := by
    ext w
    rw [mem_core, mem_preimage, mem_core]
    refine ⟨fun h i _ hi => ?_, fun h k _ hk => ?_⟩
    · obtain ⟨z, hz, hzw⟩ := hi
      have hw : w ∈ pre i := ⟨z, hzw⟩
      obtain ⟨⟨v, t⟩, hvt⟩ := (hFr ⟨i, _, w, hw, rfl⟩).ge (mem_connectedComponentIn hw)
      refine h ⟨i, _, w, hw, rfl⟩ (notMem_empty _) ⟨((hmid _).toHomeomorph v, t), ?_, ?_⟩
      · have hzt := (𝒲.isClosedEmbedding i).injective
          (hzw.trans ((congrArg p hvt).symm.trans (hFp _ (v, t))))
        rw [hzt] at hz
        exact hz
      · simp [𝒲', hvt]
    · obtain ⟨z, hz, rfl⟩ := hk
      exact h k.1 (notMem_empty _) ⟨_, hz, (hFp k _).symm⟩
  exact ⟨ι', 𝒲', fun k => (hV k.1).range_of_isEmbedding (hmid k), hcore⟩

/-- A loop of a piece that dies in the space dies in the piece. -/
theorem homotopic_refl_of_piece {W : Type u} [TopologicalSpace W] [T2Space W]
    [LocallyPathConnectedSpace X] {p : W → X} (hp : IsUniversalCover p)
    (hwall : ∀ i, LocallyPathConnectedSpace (𝒲.wall i) ∧
      (∀ (a : 𝒲.wall i) (γ : Path a a),
        (γ.map continuous_subtype_val).Homotopic (Path.refl (a : X)) →
          γ.Homotopic (Path.refl a)) ∧
      ∃ (V : Type u) (_ : TopologicalSpace V) (q : V → 𝒲.wall i),
        IsUniversalCover q ∧ IsBallExhausted 2 (univ : Set V))
    {z : X} (a : connectedComponentIn (𝒲.core ∅) z) (γ : Path a a)
    (hγ : (γ.map continuous_subtype_val).Homotopic (Path.refl (a : X))) :
    γ.Homotopic (Path.refl a) := by
  have := hp.simplyConnectedSpace
  have hpc := hp.isCoveringMap
  have : LocallyPathConnectedSpace W :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hpc.isLocalHomeomorph
  obtain ⟨ι', 𝒲', hex, hcore⟩ := 𝒲.exists_lift hp hwall
  -- loops of a piece that die below lift to loops of a simply connected piece above
  obtain ⟨y, hy⟩ := hp.surjective (a : X)
  have hy0 : (γ.map continuous_subtype_val).toContinuousMap 0 = p y := by simp [hy]
  set η := hpc.liftPath _ y hy0
  have hη1 : η 1 = y := by
    have h1 := hpc.liftPath_apply_one_eq_of_homotopicRel hγ y hy0 (by simp [hy])
    refine h1.trans ?_
    have h2 : hpc.liftPath (Path.refl (a : X)).toContinuousMap y (by simp [hy]) =
        ContinuousMap.const I y :=
      Eq.symm ((hpc.eq_liftPath_iff' (Γ := ContinuousMap.const I y) _).2
        ⟨funext fun _ => hy, rfl⟩)
    rw [h2]
    rfl
  have hyc : y ∈ 𝒲'.core ∅ := hcore.ge (show p y ∈ 𝒲.core ∅ from
    hy.symm ▸ connectedComponentIn_subset _ _ a.2)
  have := 𝒲'.simplyConnectedSpace_component hex hyc
  have hηN : ∀ s, p (η s) = (γ s : X) := fun s => congrFun (hpc.liftPath_lifts ..) s
  have hηK : ∀ s, η s ∈ connectedComponentIn (𝒲'.core ∅) y := fun s => by
    rw [← show η 0 = y from hpc.liftPath_zero ..]
    refine (isPreconnected_range η.continuous).subset_connectedComponentIn (mem_range_self 0) ?_
      (mem_range_self s)
    rintro _ ⟨s, rfl⟩
    rw [hcore, mem_preimage, hηN]
    exact connectedComponentIn_subset _ _ (γ s).2
  let η' : Path (⟨y, mem_connectedComponentIn hyc⟩ : connectedComponentIn (𝒲'.core ∅) y)
      ⟨y, mem_connectedComponentIn hyc⟩ :=
    { toFun := fun s => ⟨η s, hηK s⟩
      source' := Subtype.ext (hpc.liftPath_zero ..)
      target' := Subtype.ext hη1 }
  have hmaps : ∀ w ∈ connectedComponentIn (𝒲'.core ∅) y,
      p w ∈ connectedComponentIn (𝒲.core ∅) z := fun w hw => by
    rw [show connectedComponentIn (𝒲.core ∅) z = connectedComponentIn (𝒲.core ∅) (p y) from
      connectedComponentIn_eq (hy.symm ▸ a.2)]
    exact (isPreconnected_connectedComponentIn.image p hpc.continuous.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem p (mem_connectedComponentIn hyc))
      (image_subset_iff.2 ((connectedComponentIn_subset _ _).trans hcore.le))
      (mem_image_of_mem p hw)
  have hm := (SimplyConnectedSpace.paths_homotopic η' (Path.refl _)).map
    ⟨fun w => (⟨p w, hmaps w.1 w.2⟩ : connectedComponentIn (𝒲.core ∅) z),
      (hpc.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have ha : (⟨p y, hmaps y (mem_connectedComponentIn hyc)⟩ :
      connectedComponentIn (𝒲.core ∅) z) = a := Subtype.ext hy
  convert hm.pathCast ha.symm ha.symm using 1
  · ext s
    exact (hηN s).symm
  · ext s
    exact hy.symm

/-- The universal cover of a space cut by collared walls, with injecting fundamental groups, is
exhausted by 3-balls if the universal covers of the walls are exhausted by discs and those of the
pieces by 3-balls. -/
theorem isBallExhausted_universalCover {W : Type u} [TopologicalSpace W] [MetrizableSpace W]
    [LocallyCompactSpace W] [LocallyPathConnectedSpace X] {p : W → X} (hp : IsUniversalCover p)
    (hX : ∀ x : X, ∃ (O : Set X) (ψ : X → EuclideanSpace ℝ (Fin 3)),
      IsOpen O ∧ x ∈ O ∧ ContinuousOn ψ O ∧ InjOn ψ O)
    (hwall : ∀ i, LocallyPathConnectedSpace (𝒲.wall i) ∧
      (∀ (a : 𝒲.wall i) (γ : Path a a),
        (γ.map continuous_subtype_val).Homotopic (Path.refl (a : X)) →
          γ.Homotopic (Path.refl a)) ∧
      ∃ (V : Type u) (_ : TopologicalSpace V) (q : V → 𝒲.wall i),
        IsUniversalCover q ∧ IsBallExhausted 2 (univ : Set V))
    (hpiece : ∀ z ∈ 𝒲.core ∅, LocallyPathConnectedSpace (connectedComponentIn (𝒲.core ∅) z) ∧
      ∀ (V : Type u) [TopologicalSpace V] (q : V → connectedComponentIn (𝒲.core ∅) z),
        IsUniversalCover q → IsBallExhausted 3 (univ : Set V)) :
    IsBallExhausted 3 (univ : Set W) := by
  classical
  have := hp.simplyConnectedSpace
  have hpc := hp.isCoveringMap
  have : LocallyPathConnectedSpace W :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hpc.isLocalHomeomorph
  obtain ⟨ι', 𝒲', hex, hcore⟩ := 𝒲.exists_lift hp hwall
  have hW : ∀ w : W, ∃ (O : Set W) (ψ : W → EuclideanSpace ℝ (Fin 3)),
      IsOpen O ∧ w ∈ O ∧ ContinuousOn ψ O ∧ InjOn ψ O := fun w => by
    obtain ⟨O, ψ, hO, hwO, hψc, hψi⟩ := hX (p w)
    obtain ⟨e, hwe, he⟩ := hpc.isLocalHomeomorph w
    refine ⟨e.source ∩ p ⁻¹' O, ψ ∘ p, e.open_source.inter (hO.preimage hpc.continuous),
      ⟨hwe, hwO⟩, hψc.comp hpc.continuous.continuousOn inter_subset_right, fun a ha b hb h => ?_⟩
    exact e.injOn ha.1 hb.1 (by simpa [← he] using hψi ha.2 hb.2 h)
  refine 𝒲'.isBallExhausted_univ hW hex fun x hx => ?_
  -- a piece upstairs is the universal cover of the piece below it
  have hxp : p x ∈ 𝒲.core ∅ := hcore.le hx
  set N := connectedComponentIn (𝒲.core ∅) (p x)
  obtain ⟨hNl, hball⟩ := hpiece (p x) hxp
  have hKN : connectedComponentIn (𝒲'.core ∅) x = connectedComponentIn (p ⁻¹' N) x := by
    rw [hcore]
    refine subset_antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hxp) ?_)
      (connectedComponentIn_mono x (preimage_mono (connectedComponentIn_subset _ _)))
    rw [← image_subset_iff]
    exact (isPreconnected_connectedComponentIn.image p hpc.continuous.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem p (mem_connectedComponentIn hxp))
      (image_subset_iff.2 (connectedComponentIn_subset _ _))
  rw [hKN]
  have hinjN := 𝒲.homotopic_refl_of_piece hp hwall (z := p x)
  -- small loops die in the space below, so in the piece, which therefore has a universal cover
  have : ConnectedSpace N :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hxp)
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨V', _, q', hq', hqs', hV', -⟩ := exists_simplyConnected_covering fun a : N => by
    obtain ⟨y, hy⟩ := hp.surjective (a : X)
    obtain ⟨φ, hyφ, hφ⟩ := hpc.isLocalHomeomorph y
    refine ⟨Subtype.val ⁻¹' φ.target, (φ.open_target.preimage continuous_subtype_val).mem_nhds
      (show (a : X) ∈ φ.target by rw [← hy, hφ]; exact φ.map_source hyφ),
      fun b l hl => hinjN b l ?_⟩
    have hlt : ∀ s, (l s : X) ∈ φ.target := fun s => hl (mem_range_self s)
    let up : Path (φ.symm (b : X)) (φ.symm b) :=
      { toFun := fun s => φ.symm (l s)
        continuous_toFun := φ.continuousOn_symm.comp_continuous
          (continuous_subtype_val.comp l.continuous) hlt
        source' := by simp
        target' := by simp }
    have hb : p (φ.symm (b : X)) = b := by
      rw [hφ, φ.right_inv]
      simpa using hlt 0
    have h := (SimplyConnectedSpace.paths_homotopic up (Path.refl _)).map ⟨p, hpc.continuous⟩
    convert h.pathCast hb.symm hb.symm using 1
    · ext s
      show (l s : X) = p (φ.symm (l s))
      rw [hφ, φ.right_inv (hlt s)]
    · ext s
      exact hb.symm
  exact IsBallExhausted.component_preimage hpc hinjN ⟨hq', hqs', hV'⟩
    (hball V' q' ⟨hq', hqs', hV'⟩) (mem_connectedComponentIn hxp)

end CollaredWalls

end Canon
