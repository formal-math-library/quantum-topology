/-
Wajnryb's presentation in genus two.
-/
import Canon.Bridge.Proofs.DAHA.GenusTwo.HexagonIncidence
import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Bridge.Proofs.Skein.GenusTwo.CrossTransverse
import Canon.Bridge.Proofs.Surface.DehnLickorish.Generation
import Canon.Bridge.Proofs.Surface.GenusTwo.TwistRelations
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.DAHA.GenusTwo.Curves.Witnesses.Standard
import Canon.Lemmas.Surface.DualCurveComplement
import Canon.Surface.Wajnryb.Proofs.Algebra.GenusTwo
import Canon.Surface.Wajnryb.Proofs.ChainsRigidity
import Canon.Surface.Wajnryb.Proofs.Twists.Crossing
import Canon.Surface.Wajnryb.Proofs.Twists.Relators
import Canon.Surface.Wajnryb.Statements

/-!
# Wajnryb's presentation in genus two

Five left-handed twists about a chain `c 1, …, c 4, c 0` on a closed oriented surface of genus two
are the twists along five of six plumbed bands on a model surface: the standard hexagon of curves
is carried onto the chain up to isotopy.  Read in the orbifold group of the sphere with six cone
points they have the relations of genus two, their involution is not one, and they satisfy
nothing more.

## Main results

* `Surface.ClosedOriented.genusTwoRelations`: the relations hold.
* `Surface.ClosedOriented.isComplete_two`: the five twists are complete.
* `Surface.ClosedOriented.surjective_lift_two`: they generate.
* `Surface.ClosedOriented.isPresentation_genus_two`: the clause of Wajnryb's theorem.
-/

open Set Function
open FreeGroup (of)
open scoped Manifold ContDiff unitInterval commutatorElement

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- Homeomorphisms carry isotopic sets to isotopic sets. -/
private theorem isotopic_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (e : X ≃ₜ Y) {K K' : Set X} (h : IsotopicWithCompactSupport K K') :
    IsotopicWithCompactSupport (e '' K) (e '' K') := by
  obtain ⟨F, hF, hF0, -, rfl⟩ := h
  convert IsotopicWithCompactSupport.of_family (fun t => (e.symm.trans (F t)).trans e)
    (e.continuous.comp (hF.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))))
    (Homeomorph.ext fun y => by simp [hF0]) isCompact_univ (fun _ y hy => absurd trivial hy)
    (e '' K) using 1
  simp only [image_image]
  exact image_congr fun x _ => by simp

/-- Isotopic homeomorphisms carry a set to isotopic sets. -/
private theorem isotopic_of_areIsotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {h f : X ≃ₜ Y} (hf : Canon.AreIsotopic h f) (K : Set X) :
    IsotopicWithCompactSupport (h '' K) (f '' K) := by
  obtain ⟨G, hG, hG0, hG1⟩ := Canon.exists_family_of_isotopicB hf.isotopicB
  convert IsotopicWithCompactSupport.of_family (fun t => h.symm.trans (G t))
    (hG.comp (continuous_fst.prodMk (h.symm.continuous.comp continuous_snd)))
    (Homeomorph.ext fun y => by simp [hG0]) isCompact_univ (fun _ y hy => absurd trivial hy)
    (h '' K) using 1
  simp only [image_image]
  exact image_congr fun x _ => by simp [hG1]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- Five curves form a chain of four and one that crosses the last only. -/
private theorem chain_four {c : ℕ → Set S} (hc : IsCurveChain ![c 1, c 2, c 3, c 4, c 0]) :
    IsCurveChain (fun i : Fin (2 * 2) => c (i + 1)) ∧ CrossOnce (c 0) (c 4) ∧
      ∀ i, 1 ≤ i → i ≤ 2 * 2 → i ≠ 4 → Disjoint (c 0) (c i) := by
  refine ⟨⟨fun i => ?_, fun i j h => ?_, fun i j h => ?_⟩, (hc.crossOnce 3 4 rfl).symm,
    fun i h1 h2 h4 => ?_⟩
  · fin_cases i
    exacts [hc.isSimpleClosedCurve 0, hc.isSimpleClosedCurve 1, hc.isSimpleClosedCurve 2,
      hc.isSimpleClosedCurve 3]
  · fin_cases i <;> fin_cases j <;> simp at h <;>
      first | exact hc.crossOnce 0 1 rfl | exact hc.crossOnce 1 2 rfl | exact hc.crossOnce 2 3 rfl
  · fin_cases i <;> fin_cases j <;> simp at h <;>
      first
      | exact hc.disjoint 0 2 le_rfl
      | exact hc.disjoint 0 3 (by decide)
      | exact hc.disjoint 1 3 le_rfl
  · interval_cases i
    exacts [(hc.disjoint 0 4 (by decide)).symm, (hc.disjoint 1 4 (by decide)).symm,
      (hc.disjoint 2 4 le_rfl).symm, absurd rfl h4]

/-- In genus two the curves crossing only the last of a chain of four, once, are isotopic. -/
private theorem isotopic_of_crossOnce_four (Sg : ClosedOriented S 2) {c : ℕ → Set S}
    (hc : IsCurveChain fun i : Fin (2 * 2) => c (i + 1)) {C C' : Set S}
    (hC : IsSimpleClosedCurve C) (hC' : IsSimpleClosedCurve C')
    (hCd : ∀ i, 1 ≤ i → i ≤ 2 * 2 → i ≠ 4 → Disjoint C (c i))
    (hC'd : ∀ i, 1 ≤ i → i ≤ 2 * 2 → i ≠ 4 → Disjoint C' (c i))
    (h4 : CrossOnce C (c 4)) (h4' : CrossOnce C' (c 4)) : IsotopicWithCompactSupport C C' := by
  have := Sg.isOfType.compactSpace
  obtain ⟨P⟩ := hc.exists_chainPlumbing Sg.orientation (by norm_num)
  have key : ∀ D : Set S, Disjoint D (c 3) → CrossOnce D (c 4) →
      ∃ x ∈ Ioo (0 : ℝ) 1, P.strip 4 (x : ℂ) ∈ D := by
    rintro D hD ⟨φ, -, hφ, -⟩
    obtain ⟨hp, hp4⟩ := hφ.symm.subset (mem_singleton (φ (0, 0)))
    rw [← P.range_core 4 (by norm_num) le_rfl] at hp4
    obtain ⟨s, hs⟩ := hp4
    have hper : P.strip 4 (Int.fract s : ℝ) = P.strip 4 (s : ℂ) := by
      rw [← P.periodic 4 ((Int.fract s : ℝ) : ℂ) ⌊s⌋]
      congr 1
      rw [Int.fract]
      push_cast
      ring
    rw [← hs] at hp
    refine ⟨Int.fract s, ⟨(Int.fract_nonneg s).lt_of_ne fun e => disjoint_left.1 hD hp ?_,
      Int.fract_lt_one s⟩, hper.symm ▸ hp⟩
    show P.strip 4 (s : ℂ) ∈ c 3
    rw [← hper, ← e]
    exact (P.strip_four_mem_three le_rfl (by simpa using P.width_pos)
      (by simpa using P.width_pos)).2 (by simp)
  obtain ⟨x, hx, hxC⟩ := key C (hCd 3 (by norm_num) (by norm_num) (by norm_num)) h4
  obtain ⟨x', hx', hxC'⟩ := key C' (hC'd 3 (by norm_num) (by norm_num) (by norm_num)) h4'
  refine P.isotopicWithCompactSupport_of_gap Sg le_rfl hc (lo := 0) (hi := 1) (fun t ht k => ?_)
    hC hC' hCd hC'd h4 h4' hx hx' hxC hxC'
  refine ⟨fun e => ?_, fun h5 => absurd h5 (by norm_num)⟩
  have h1 : (0 : ℝ) < k := by linarith [ht.1]
  have h2 : (k : ℝ) < 1 := by linarith [ht.2]
  norm_cast at h1 h2
  omega

/-- The labels of the bands of the five twists. -/
private def bandLabel : Fin 5 → Fin 6 := ![5, 1, 2, 3, 4]

/-- The five twists of a chain on a model: six plumbed bands, five of which are the twists. -/
private theorem exists_plumbed_model (Sg : ClosedOriented S 2) {c : ℕ → Set S}
    {T : ℕ → HomeoMod Sg.orientation (∅ : Set S)}
    (hc : IsCurveChain ![c 1, c 2, c 3, c 4, c 0])
    (hT : ∀ i ≤ 4, IsLeftDehnTwist Sg.orientation (c i) (T i)) :
    ∃ (M : Canon.ClosedOrientedManifold 2)
      (e : HomeoMod Sg.orientation (∅ : Set S) ≃* Canon.MappingClassGroup M.orientation ∅)
      (b : ℕ → ℝ × ℝ → M.carrier) (u : ℕ → ℝ) (ε : ℝ)
      (γ : ℕ → Canon.SimpleClosedCurve (𝓡 2) M.carrier) (H : GenusTwo.IsPlumbed b u ε 5),
      IsOfType M.carrier 2 0 0 ∧ Canon.IsTransverseChain γ 4 ∧
      (∀ i ≤ 5, range (fun x => b i (x, 0)) = (γ i).range) ∧
      (∀ i : Fin 5, e (T i) = (Canon.MappingClassGroup.mk M.orientation ∅
        (H.twistWord (of (bandLabel i))))⁻¹) ∧
      Subgroup.closure (range fun i : Fin 5 => T i) = ⊤ := by
  have := Sg.isOfType.compactSpace
  obtain ⟨hc4, h04, h0d⟩ := chain_four hc
  -- the hexagon of the standard surface
  let Sg₀ : ClosedOriented (standard 2) 2 :=
    ⟨standardOrientation 2, isOfType_of_homeomorph_standard (Homeomorph.refl _)⟩
  have hC := GenusTwoDAHA.StandardSurface.isStandardLoopSystem_standardLoops Sg₀
  let A : ZMod 6 → Set (standard 2) := fun i =>
    GenusTwoDAHA.StandardSurface.standardLoops (GenusTwoDAHA.hexLoop i)
  have hcross : ∀ i j : ZMod 6, GenusTwoDAHA.HexAdjacent i j → CrossOnce (A i) (A j) :=
    fun i j => (hC.hexagon_incidence i j).1
  have hdisj : ∀ i j : ZMod 6, i ≠ j → ¬ GenusTwoDAHA.HexAdjacent i j → Disjoint (A i) (A j) :=
    fun i j => (hC.hexagon_incidence i j).2
  have := Sg₀.isOfType.compactSpace
  have hA : ∀ i, IsSimpleClosedCurve (A i) := fun i => (hC.isSmoothLoop _).isSimpleClosedCurve
  obtain ⟨h, -, him⟩ := Sg₀.exists_homeomorph_chain Sg one_le_two
    (c := fun n => A (n : ZMod 6)) (c' := c)
    ⟨fun i => hA _, fun i j hij => hcross _ _ (by fin_cases i <;> fin_cases j <;> simp at hij <;>
        decide),
      fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp at hij <;>
          exact hdisj _ _ (by decide) (by decide)⟩ hc4
  have h5 : IsotopicWithCompactSupport (c 0) (h '' A 5) := by
    refine isotopic_of_crossOnce_four Sg hc4 (hc.isSimpleClosedCurve 4) ((hA 5).image h.isEmbedding)
      h0d (fun i h1 h2 h4 => ?_) h04 ?_
    · rw [← him i h1 h2]
      refine disjoint_image_of_injective h.injective ?_
      interval_cases i
      exacts [hdisj _ _ (by decide) (by decide), hdisj _ _ (by decide) (by decide),
        hdisj _ _ (by decide) (by decide), absurd rfl h4]
    · rw [← him 4 (by norm_num) le_rfl]
      exact (hcross 5 4 (by decide)).image h.isOpenEmbedding
  obtain ⟨f, hf⟩ := Canon.exists_diffeomorph_areIsotopic h
  have hiso : ∀ i : Fin 5, IsotopicWithCompactSupport (c i) (f '' A (bandLabel i).val) := by
    intro i
    have key : IsotopicWithCompactSupport (c i) (h '' A (bandLabel i).val) := by
      fin_cases i <;> first
        | exact h5
        | exact (him 1 le_rfl (by norm_num)).symm ▸ .refl _
        | exact (him 2 (by norm_num) (by norm_num)).symm ▸ .refl _
        | exact (him 3 (by norm_num) (by norm_num)).symm ▸ .refl _
        | exact (him 4 (by norm_num) le_rfl).symm ▸ .refl _
    exact key.trans (isotopic_of_areIsotopic hf _)
  -- plumbed bands on a model
  obtain ⟨M, Φ, hΦ, -⟩ := Sg.exists_model_other
  have hM : IsOfType M.carrier 2 0 0 := Sg.isOfType.of_homeomorph Φ.toHomeomorph
  choose γ hγ using fun i : ZMod 6 =>
    (((hC.isSmoothLoop (GenusTwoDAHA.hexLoop i)).image_diffeomorph f).image_diffeomorph
      Φ).exists_simpleClosedCurve
  obtain ⟨γ', hγiso, hmeet, hdis⟩ := Transversality.exists_isTransverse_system M.orientation
    (Finset.univ : Finset (ZMod 6)) (R := GenusTwoDAHA.HexAdjacent) (by decide) (by decide)
    (by decide) γ
    (fun i _ j _ hij => by
      rw [hγ, hγ]
      exact ((hcross i j hij).image f.toHomeomorph.isOpenEmbedding).image
        Φ.toHomeomorph.isOpenEmbedding)
    (fun i _ j _ hne hij => by
      rw [hγ, hγ]
      exact disjoint_image_of_injective Φ.injective
        (disjoint_image_of_injective f.injective (hdisj i j hne hij)))
  have hnext : ∀ i : ℕ, (γ' (i : ZMod 6)).IsTransverse (γ' ((i + 1 : ℕ) : ZMod 6)) ∧
      ((γ' (i : ZMod 6)).range ∩ (γ' ((i + 1 : ℕ) : ZMod 6)).range).ncard = 1 := fun i => by
    obtain ⟨h₁, h₂⟩ := hmeet (i : ZMod 6) (Finset.mem_univ _) ((i + 1 : ℕ) : ZMod 6)
      (Finset.mem_univ _) (Or.inl (Nat.cast_succ i))
    exact ⟨h₁, by rw [ncard_def, h₂.encard_inter]; rfl⟩
  have hfar : ∀ i j : ℕ, i + 1 < j → j ≤ 5 → (i, j) ≠ (0, 5) →
      Disjoint (γ' (i : ZMod 6)).range (γ' (j : ZMod 6)).range := by
    intro i j hij hj hne
    obtain ⟨h₁, h₂⟩ := (by decide : ∀ i j : Fin 6, i.val + 1 < j.val → (i.val, j.val) ≠ (0, 5) →
      (i.val : ZMod 6) ≠ (j.val : ZMod 6) ∧
        ¬ GenusTwoDAHA.HexAdjacent (i.val : ZMod 6) (j.val : ZMod 6))
        ⟨i, by omega⟩ ⟨j, by omega⟩ hij hne
    exact hdis _ (Finset.mem_univ _) _ (Finset.mem_univ _) h₁ h₂
  obtain ⟨b, u, ε, hε, -, hband, hturn, hmeets, hdisjb⟩ := Canon.exists_chainPlumbing
    M.orientation (n := 5) (by norm_num) (fun i => γ' (i : ZMod 6))
    (fun i _ => (hnext i).1) (fun i _ => (hnext i).2) hfar
  have H : GenusTwo.IsPlumbed b u ε 5 :=
    ⟨fun i hi => (hband i hi).1, fun i hi => ⟨(hturn i hi).1, (hturn i hi).2.1⟩,
      fun i hi => (hturn i hi).2.2, hmeets,
      fun i _ j hj hij h₀ => hdisjb i j hij hj fun e => h₀ (Prod.ext_iff.1 e)⟩
  -- the twists along the bands, back on the surface
  let D : Fin 5 → Set S := fun i => Φ.symm '' (γ' (bandLabel i).val).range
  have hback : ∀ i : Fin 5, ∃ φ : Mod Sg.orientation (∅ : Set S),
      IsDehnTwist Sg.orientation ∅ (D i) φ ∧
      modEquivOtherOfDiffeomorph Φ hΦ φ =
        Canon.Band.twistClass M.orientation (H.isAnnularBand (bandLabel i).is_le) 1 := by
    intro i
    have hp : Canon.IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation
        M.orientation (H.squeezed (bandLabel i).val) :=
      GenusTwoDAHA.isOrientationPreserving_squeeze M.orientation (hband _ (bandLabel i).is_le).1
        (by linarith) (by linarith) (hband _ (bandLabel i).is_le).2.1
    have hcore : (range fun x : ℝ => H.squeezed (bandLabel i).val (x, 0)) =
        (γ' (bandLabel i).val).range := by
      rw [← (hband _ (bandLabel i).is_le).2.2]
      exact congrArg range (funext fun x => by
        simp [GenusTwo.IsPlumbed.squeezed, Canon.squeezeLine_zero])
    obtain ⟨φ, hφ⟩ := exists_isDehnTwist_of_twistClass Φ hΦ (H.isAnnularBand (bandLabel i).is_le) hp
    rw [hcore] at hφ
    have hD : Φ ⁻¹' (γ' (bandLabel i).val).range = D i :=
      (congrFun Φ.toHomeomorph.image_symm _).symm
    rw [hD] at hφ
    obtain ⟨β, hβ, hβp, hβc, hβe⟩ := exists_twistClass_of_isDehnTwist Φ hΦ hφ
    refine ⟨φ, hφ, hβe.trans (DehnLickorish.twistClass_eq_of_range_core hβ _ hβp hp ?_ 1)⟩
    rw [hβc, hcore, ← hD]
    exact image_preimage_eq _ Φ.surjective
  choose φ hφ hφe using hback
  have heq : ∀ i : Fin 5, toHomeoMod Sg.orientation (φ i)⁻¹ = T i := by
    intro i
    obtain ⟨f₀, hf₀⟩ := QuotientGroup.mk_surjective (φ i)⁻¹
    have hpos : IsPositiveDehnTwist Sg.orientation ∅ (D i) (QuotientGroup.mk f₀) := by
      rw [IsPositiveDehnTwist, hf₀, inv_inv]; exact hφ i
    refine IsLeftDehnTwist.eq_of_isotopic ?_ (hT i i.is_le)
      (?_ : IsotopicWithCompactSupport (D i) _)
    · refine ⟨1, ⟨f₀, diffeoGroup_le_homeoGroup ∅ f₀.2⟩, f₀, D i, rfl, hpos, image_id _, ?_⟩
      rw [← hf₀, toHomeoMod_mk]
      simp
    · obtain ⟨k, hk, hkr⟩ := hγiso (bandLabel i).val
      have := isotopic_image Φ.symm.toHomeomorph
        (isotopicWithCompactSupport_image_of_isIsotopicToIdIn hk (γ (bandLabel i).val).range)
      rw [← hkr, hγ] at this
      have e1 : Φ.symm.toHomeomorph '' (Φ '' (f '' A (bandLabel i).val)) =
          f '' A (bandLabel i).val := by
        rw [← image_comp]
        exact (image_congr fun x _ => Φ.symm_apply_apply x).trans (image_id _)
      exact ((hiso i).trans (e1 ▸ this)).symm
  let e := (MulEquiv.ofBijective _ (Sg.bijective_toHomeoMod one_le_two)).symm.trans
    (modEquivOtherOfDiffeomorph Φ hΦ)
  refine ⟨M, e, b, u, ε, fun i => γ' (i : ZMod 6), H, hM,
    ⟨fun i _ _ => (hnext i).1, fun i _ _ => (hnext i).2,
      fun i j hi hij hj => hfar i j hij (by omega) (by simp; omega)⟩,
    fun i hi => (hband i hi).2.2, fun i => ?_, ?_⟩
  · rw [H.mk_twistWord_of, ← hφe, ← map_inv, ← heq]
    exact congrArg (modEquivOtherOfDiffeomorph Φ hΦ)
      ((MulEquiv.ofBijective _ (Sg.bijective_toHomeoMod one_le_two)).symm_apply_apply _)
  · let τ : ℕ → Mod Sg.orientation (∅ : Set S) := fun n => φ (Fin.ofNat 5 n)
    have hidx : humphriesIndices 2 = {0, 1, 2, 3, 4} := by decide
    have hDc : ∀ i, IsSimpleClosedCurve (D i) := fun i =>
      ((γ' _).isSimpleClosedCurve_range).image Φ.symm.toHomeomorph.isEmbedding
    have hDx : ∀ i j : Fin 5, humphriesMeets i j → CrossOnce (D i) (D j) := fun i j hij =>
      ((hmeet _ (Finset.mem_univ _) _ (Finset.mem_univ _) (by
        revert hij; revert i j; unfold humphriesMeets; decide)).2.image
          Φ.symm.toHomeomorph.isOpenEmbedding)
    have hHum : IsHumphriesSystem 2 fun n => D (Fin.ofNat 5 n) := by
      refine ⟨fun n hn => ?_, fun n hn m hm hnm => hDx _ _ ?_, fun n hn m hm hne hnm => ?_⟩
      · obtain ⟨j, hj⟩ := (by unfold humphriesMeets; decide : ∀ i : Fin 5, ∃ j : Fin 5,
          humphriesMeets (i : ℕ) (j : ℕ)) (Fin.ofNat 5 n)
        have := Sg.isOfType.connectedSpace
        refine ⟨hDc _, nonempty_compl.2 ?_, isPreconnected_compl_of_crossOnce
          hasPlaneCharts_surface (hDc _) (hDc j) (hDx _ _ hj)⟩
        intro huniv
        obtain ⟨ψ, -, hψ, -⟩ := hDx _ _ hj
        obtain ⟨k, hk, hkr⟩ := hDc j
        obtain ⟨z, hz⟩ : ∃ z : Circle, z ≠ 1 :=
          ⟨Circle.exp Real.pi, fun e => by
            have := congrArg (fun z : Circle => (z : ℂ).re) e
            simp at this
            norm_num at this⟩
        rw [huniv, univ_inter, ← hkr] at hψ
        exact hz (hk.injective ((mem_singleton_iff.1 (hψ.subset (mem_range_self z))).trans
          (mem_singleton_iff.1 (hψ.subset (mem_range_self 1))).symm))
      · rw [hidx] at hn hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn hm
        rcases hn with rfl | rfl | rfl | rfl | rfl <;>
          rcases hm with rfl | rfl | rfl | rfl | rfl <;>
          simp [humphriesMeets] at hnm ⊢
      · rw [hidx] at hn hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn hm
        refine disjoint_image_of_injective Φ.symm.injective
          (hdis _ (Finset.mem_univ _) _ (Finset.mem_univ _) ?_ ?_) <;>
          rcases hn with rfl | rfl | rfl | rfl | rfl <;>
          rcases hm with rfl | rfl | rfl | rfl | rfl <;>
          simp [humphriesMeets] at hne hnm <;> decide
    have htop := DehnLickorish.closure_twists_eq_top Sg one_le_two hHum
      (τ := τ) fun n _ => hφ _
    have hmap := congrArg (Subgroup.map (toHomeoMod Sg.orientation)) htop
    rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective _
      (Sg.bijective_toHomeoMod one_le_two).2] at hmap
    refine eq_top_iff.2 (hmap ▸ (Subgroup.closure_le _).2 ?_)
    rintro _ ⟨_, ⟨n, -, rfl⟩, rfl⟩
    refine inv_mem_iff.1 ?_
    rw [← map_inv, heq]
    exact Subgroup.subset_closure ⟨_, rfl⟩

namespace ClosedOriented

variable {c : ℕ → Set S}

/-- The half twists of the letters of the five twists. -/
private theorem halfTwistWord_letter (i : Fin 5) :
    GenusTwo.IsPlumbed.halfTwistWord (of (bandLabel i))⁻¹ =
      (SphereOrbifold.halfTwist (bandLabel i).val)⁻¹ := by
  simp [GenusTwo.IsPlumbed.halfTwistWord]

variable (Sg : ClosedOriented S 2) {T : ℕ → HomeoMod Sg.orientation (∅ : Set S)}

/-- The relations and the involution of the five twists of a chain. -/
private theorem relations_and_ne_one (hc : IsCurveChain ![c 1, c 2, c 3, c 4, c 0])
    (hT : ∀ i ≤ 4, IsLeftDehnTwist Sg.orientation (c i) (T i)) :
    Wajnryb.GenusTwoRelations T ∧ Wajnryb.involutionWord T ≠ 1 := by
  obtain ⟨M, e, b, u, ε, γ, H, hM, hγ, hb, he, -⟩ := exists_plumbed_model Sg hc hT
  have hS := hM.isSurfaceOfType_other
  let Ψ := (Canon.MappingClassGroup.mk M.orientation ∅).comp H.twistWord
  let X : ℕ → FreeGroup (Fin 6) := fun i => (of (bandLabel (Fin.ofNat 5 i)))⁻¹
  have hX : ∀ i : ℕ, i ≤ 4 → e (T i) = Ψ (X i) := fun i hi => by
    have := he (Fin.ofNat 5 i)
    rw [show ((Fin.ofNat 5 i : Fin 5) : ℕ) = i by simp; omega] at this
    rw [this, map_inv]
    rfl
  have heq : ∀ v w, GenusTwo.IsPlumbed.halfTwistWord v = GenusTwo.IsPlumbed.halfTwistWord w →
      Ψ v = Ψ w := fun v w hvw => H.mk_twistWord_eq hγ hb hS hvw
  have hlet : ∀ i : Fin 5, GenusTwo.IsPlumbed.halfTwistWord (![X 1, X 2, X 3, X 4, X 0] i) =
      (SphereOrbifold.halfTwist (i.val + 1))⁻¹ := fun i => by
    fin_cases i <;> exact halfTwistWord_letter _
  have l₁ : GenusTwo.IsPlumbed.halfTwistWord (X 1) = (SphereOrbifold.halfTwist 1)⁻¹ := hlet 0
  have l₂ : GenusTwo.IsPlumbed.halfTwistWord (X 2) = (SphereOrbifold.halfTwist 2)⁻¹ := hlet 1
  have l₃ : GenusTwo.IsPlumbed.halfTwistWord (X 3) = (SphereOrbifold.halfTwist 3)⁻¹ := hlet 2
  have l₄ : GenusTwo.IsPlumbed.halfTwistWord (X 4) = (SphereOrbifold.halfTwist 4)⁻¹ := hlet 3
  have l₀ : GenusTwo.IsPlumbed.halfTwistWord (X 0) = (SphereOrbifold.halfTwist 5)⁻¹ := hlet 4
  have hchain : GenusTwo.IsPlumbed.halfTwistWord (X 1 * X 2 * X 3 * X 4 * X 0) =
      SphereOrbifold.rot := by
    rw [← inv_inv SphereOrbifold.rot, ← SphereOrbifold.descending_eq, map_mul, map_mul, map_mul,
      map_mul, l₁, l₂, l₃, l₄, l₀]
    group
  have hrev : GenusTwo.IsPlumbed.halfTwistWord (X 0 * X 4 * X 3 * X 2 * X 1) =
      SphereOrbifold.rot⁻¹ * MulAut.conj (SphereOrbifold.point 0) := by
    rw [← SphereOrbifold.point_inv, map_inv,
      ← mul_inv_rev (MulAut.conj (SphereOrbifold.point 0)) SphereOrbifold.rot,
      ← SphereOrbifold.ascending_eq,
      map_mul, map_mul, map_mul, map_mul, l₁, l₂, l₃, l₄, l₀]
    group
  have hhyp : GenusTwo.IsPlumbed.halfTwistWord (Wajnryb.involutionWord X) =
      MulAut.conj (SphereOrbifold.point 0) := by
    rw [show Wajnryb.involutionWord X = X 1 * X 2 * X 3 * X 4 * X 0 *
      (X 0 * X 4 * X 3 * X 2 * X 1) by simp only [Wajnryb.involutionWord, mul_assoc],
      map_mul, hchain, hrev, mul_inv_cancel_left]
  have Ry : Wajnryb.GenusTwoRelations fun i => Ψ (X i) := by
    have hvec : ∀ i : Fin 5, ![Ψ (X 1), Ψ (X 2), Ψ (X 3), Ψ (X 4), Ψ (X 0)] i =
        Ψ (![X 1, X 2, X 3, X 4, X 0] i) := fun i => by fin_cases i <;> rfl
    refine ⟨⟨fun i j hij => ?_, fun i j hij => ?_⟩, ?_, ?_, ?_⟩
    · rw [hvec, hvec, ← map_mul, ← map_mul]
      refine heq _ _ ?_
      rw [map_mul, map_mul, hlet, hlet]
      have hk := SphereOrbifold.commute_halfTwist (i.val + 1) (j.val - i.val) (by omega) (by omega)
      rw [show i.val + 1 + (j.val - i.val) = j.val + 1 by omega] at hk
      exact hk.inv_inv.eq
    · rw [hvec, hvec, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
      refine heq _ _ ?_
      simp only [map_mul, hlet, ← hij]
      simpa only [mul_inv_rev, mul_assoc] using
        congrArg (·⁻¹) (SphereOrbifold.halfTwist_braid (i.val + 1))
    · rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_pow, ← map_one Ψ]
      exact heq _ _ (by rw [map_pow, hchain, SphereOrbifold.rot_pow_six, map_one])
    · simp only [← map_mul, ← map_pow]
      refine H.mk_twistWord_eq_one hγ hb hS (u := 1) (map_one _) ?_
      show GenusTwo.IsPlumbed.halfTwistWord (Wajnryb.involutionWord X ^ 2) = _
      rw [map_pow, hhyp, pow_two, ← map_mul, SphereOrbifold.point_mul_self]
    · show _ * _ = _ * _
      simp only [← map_mul]
      refine eq_of_mul_inv_eq_one ?_
      rw [← map_inv, ← map_mul]
      refine H.mk_twistWord_eq_one hγ hb hS
        (u := SphereOrbifold.point 0 * SphereOrbifold.point 1) (by simp [CharTwo.add_self_eq_zero,
          ← ofAdd_add]) ?_
      show GenusTwo.IsPlumbed.halfTwistWord (Wajnryb.involutionWord X * X 1 *
        (X 1 * Wajnryb.involutionWord X)⁻¹) = _
      rw [map_mul, map_inv, map_mul, map_mul, hhyp, l₁, map_mul]
      have h10 : (SphereOrbifold.halfTwist 1).symm (SphereOrbifold.point 0) =
          SphereOrbifold.point 1 := by
        rw [MulEquiv.symm_apply_eq, SphereOrbifold.halfTwist_point]
        simp
      refine MulEquiv.ext fun y => ?_
      simp [h10, mul_assoc]
  have hsymm : ∀ i : ℕ, i ≤ 4 → T i = e.symm (Ψ (X i)) := fun i hi => by
    rw [← hX i hi, MulEquiv.symm_apply_apply]
  have R' := Ry.map e.symm.toMonoidHom
  have hvecT : ![T 1, T 2, T 3, T 4, T 0] = ![e.symm (Ψ (X 1)), e.symm (Ψ (X 2)),
      e.symm (Ψ (X 3)), e.symm (Ψ (X 4)), e.symm (Ψ (X 0))] := by
    simp [hsymm]
  constructor
  · refine ⟨hvecT ▸ R'.braidFive, ?_, ?_, ?_⟩ <;>
      simp only [hsymm 0 (by norm_num), hsymm 1 (by norm_num), hsymm 2 (by norm_num),
        hsymm 3 (by norm_num), hsymm 4 le_rfl]
    exacts [R'.chain, R'.hyper_sq, R'.commute_hyper]
  · intro h1
    refine H.mk_twistWord_ne_one hγ hb hS (u := SphereOrbifold.point 0) (by simp) hhyp ?_
    show Ψ (Wajnryb.involutionWord X) = 1
    rw [Wajnryb.map_involutionWord, ← map_one e, ← h1]
    show _ = e.toMonoidHom _
    rw [Wajnryb.map_involutionWord]
    simp only [Wajnryb.involutionWord, MulEquiv.coe_toMonoidHom, hX 0 (by norm_num),
      hX 1 (by norm_num), hX 2 (by norm_num),
      hX 3 (by norm_num), hX 4 le_rfl]

/-- The left-handed twists of a chain of five have the relations of genus two. -/
theorem genusTwoRelations (hc : IsCurveChain ![c 1, c 2, c 3, c 4, c 0])
    (hT : ∀ i ≤ 4, IsLeftDehnTwist Sg.orientation (c i) (T i)) : Wajnryb.GenusTwoRelations T :=
  (Sg.relations_and_ne_one hc hT).1

/-- The left-handed twists of a chain of five generate. -/
theorem surjective_lift_two (hc : IsCurveChain ![c 1, c 2, c 3, c 4, c 0])
    (hT : ∀ i ≤ 4, IsLeftDehnTwist Sg.orientation (c i) (T i)) :
    Surjective (FreeGroup.lift fun i : Fin 5 => T i) := by
  obtain ⟨M, e, b, u, ε, γ, H, hM, hγ, hb, he, htop⟩ := exists_plumbed_model Sg hc hT
  rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, htop]

/-- **The base of the induction.**  The left-handed twists of a chain of five on a surface of
genus two satisfy only the relations of genus two. -/
theorem isComplete_two (hc : IsCurveChain ![c 1, c 2, c 3, c 4, c 0])
    (hT : ∀ i ≤ 4, IsLeftDehnTwist Sg.orientation (c i) (T i)) : Wajnryb.IsComplete 2 T := by
  obtain ⟨R, hne⟩ := Sg.relations_and_ne_one hc hT
  obtain ⟨M, e, b, u, ε, γ, H, hM, hγ, hb, he, -⟩ := exists_plumbed_model Sg hc hT
  refine Wajnryb.isComplete_two_of_sixPoint R hne fun G _ s hs w hw =>
    H.lift_eq_one hγ hb hM hs ?_
  rw [← map_one e, ← hw]
  refine DFunLike.congr_fun (FreeGroup.ext_hom
    (((Canon.MappingClassGroup.mk M.orientation ∅).comp H.twistWord).comp
      (FreeGroup.map Fin.succ))
    (e.toMonoidHom.comp (FreeGroup.lift fun k : Fin 5 => (T ((k.val + 1) % 5))⁻¹)) fun k => ?_) w
  have := he ⟨(k.val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩
  simp only [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of,
    MulEquiv.coe_toMonoidHom, map_inv, this, inv_inv]
  fin_cases k <;> rfl

omit T in
/-- **Wajnryb's presentation in genus two.** -/
theorem isPresentation_genus_two {d N : Set S}
    {T : Fin (2 * 2 + 1) → HomeoMod Sg.orientation (∅ : Set S)}
    (hchain : IsCurveChain fun i : Fin (2 * 2) => c (i + 1))
    (hN : IsWajnrybNeighbourhood 2 c d N)
    (hT : ∀ i : Fin (2 * 2 + 1), IsLeftDehnTwist Sg.orientation (c i) (T i)) :
    let x : ℕ → FreeGroup (Fin (2 * 2 + 1)) := fun i => of (Fin.ofNat _ i)
    IsCurveChain ![c 1, c 2, c 3, c 4, c 0] ∧
      let h := x 1 * x 2 * x 3 * x 4 * x 0 * x 0 * x 4 * x 3 * x 2 * x 1
      (FreeGroup.lift T).IsPresentation (braidRelators (fun i : Fin (2 * 2 + 1) => c i) ∪
        {(x 1 * x 2 * x 3 * x 4 * x 0) ^ 6, h ^ 2, ⁅h, x 1⁆}) := by
  intro x
  have := Sg.isOfType.compactSpace
  have hc := hN.isCurveChain_two hchain
  refine ⟨hc, ?_⟩
  intro h
  set a : ℕ → HomeoMod Sg.orientation (∅ : Set S) := fun i => T (Fin.ofNat _ i) with ha
  have hx : ∀ i : Fin 5, x i = of i := fun i => by
    show of (Fin.ofNat 5 i.val) = of i
    rw [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  have hTa : ∀ i : Fin 5, a i = T i := fun i => by
    show T (Fin.ofNat 5 i.val) = T i
    rw [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  have ha' : ∀ i ≤ 4, IsLeftDehnTwist Sg.orientation (c i) (a i) := fun i hi => by
    have := hT (Fin.ofNat 5 i)
    rwa [show ((Fin.ofNat 5 i : Fin 5) : ℕ) = i by simp; omega] at this
  have hφ : ∀ i, FreeGroup.lift T (x i) = a i := fun i => FreeGroup.lift_apply_of
  have hsimple : ∀ i : Fin 5, IsSimpleClosedCurve (c i) := by
    intro i
    fin_cases i
    exacts [hN.isSimpleClosedCurve_fst, hchain.isSimpleClosedCurve 0,
      hchain.isSimpleClosedCurve 1, hchain.isSimpleClosedCurve 2, hchain.isSimpleClosedCurve 3]
  have R := Sg.genusTwoRelations hc ha'
  refine ⟨?_, le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)⟩
  · have := Sg.surjective_lift_two hc ha'
    simpa only [hTa] using this
  · intro v hv
    set N₀ := Subgroup.normalClosure (braidRelators (fun i : Fin 5 => c i) ∪
      {(x 1 * x 2 * x 3 * x 4 * x 0) ^ 6, h ^ 2, ⁅h, x 1⁆})
    let π := QuotientGroup.mk' N₀
    have hπ : ∀ r ∈ braidRelators (fun i : Fin 5 => c i) ∪
        {(x 1 * x 2 * x 3 * x 4 * x 0) ^ 6, h ^ 2, ⁅h, x 1⁆}, π r = 1 := fun r hr =>
      (QuotientGroup.eq_one_iff r).2 (Subgroup.subset_normalClosure hr)
    have hvec : ∀ i : Fin 5, ![π (x 1), π (x 2), π (x 3), π (x 4), π (x 0)] i = π (of (i + 1)) :=
      fun i => by fin_cases i <;> rfl
    have hcur : ∀ i : Fin 5, ![c 1, c 2, c 3, c 4, c 0] i = c (i + 1 : Fin 5) :=
      fun i => by fin_cases i <;> rfl
    have hy : Wajnryb.GenusTwoRelations fun i => π (x i) := by
      refine ⟨⟨fun i j hij => ?_, fun i j hij => ?_⟩, ?_, ?_, ?_⟩
      · have hr := hπ _ (Or.inl ⟨i + 1, j + 1, by simp; omega,
          Or.inl ⟨by have hd := hc.disjoint i j hij; rw [hcur, hcur] at hd; exact hd, rfl⟩⟩)
        rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at hr
        rw [hvec, hvec]
        exact hr.eq
      · have hr := hπ _ (Or.inl ⟨i + 1, j + 1, by simp; omega,
          Or.inr ⟨by have hd := hc.crossOnce i j hij.symm; rw [hcur, hcur] at hd; exact hd, rfl⟩⟩)
        rw [map_mul, map_inv, map_mul, map_mul, map_mul, map_mul, mul_inv_eq_one] at hr
        rw [hvec, hvec]
        exact hr
      · simpa only [map_mul, map_pow] using hπ _ (Or.inr (Or.inl rfl))
      · simpa only [map_mul, map_pow, h] using hπ _ (Or.inr (Or.inr (Or.inl rfl)))
      · have hr := hπ _ (Or.inr (Or.inr (Or.inr rfl)))
        rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at hr
        simpa only [map_mul, h] using hr
    have := Sg.isComplete_two hc ha' (fun i => π (x i))
      (by simpa [Wajnryb.HasRelations] using hy) v (by
        simp only [hTa]
        exact hv)
    have hlift : FreeGroup.lift (fun i : Fin 5 => π (x i)) v = π v :=
      DFunLike.congr_fun (FreeGroup.ext_hom _ π fun i => by
        simp only [FreeGroup.lift_apply_of, hx]) v
    exact (QuotientGroup.eq_one_iff v).1 (hlift.symm.trans this)
  · rintro r (hr | rfl | rfl | rfl)
    · exact braidRelators_subset_ker hsimple (fun i => by
        rw [FreeGroup.lift_apply_of]; exact hT i) hr
    · show FreeGroup.lift T _ = 1
      simpa only [map_mul, map_pow, hφ] using R.chain
    · show FreeGroup.lift T _ = 1
      simpa only [map_mul, map_pow, hφ, h] using R.hyper_sq
    · show FreeGroup.lift T _ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      simpa only [map_mul, hφ, h] using R.commute_hyper

end ClosedOriented

end Surface

end
