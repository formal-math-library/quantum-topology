import Canon.Other.Proofs.Lemmas.Manifold.Chart.Degree
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FundamentalChain
import Canon.Other.Proofs.Manifold.TopologicalOrientation

/-!
# Fundamental chains of oriented manifolds with boundary

An oriented atlas of the interior fixes the sign of a local generator at the interior points near
every point, as the interior part of a small connected open set is connected. As the interior is
dense the signed generators agree at every point, and they glue to one chain.

## Main results

* `Canon.IsOrientableManifold.exists_fundamentalChain`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {m : ℕ}

private lemma awayChains_eq_within {R : Type} [CommRing R] {B K : Set X} {k : ℕ}
    (h : K ⊆ Bᶜ) : awayChains R B K k = twistedWithin R Kᶜ k := by
  rw [awayChains, sup_eq_left.2 (twistedWithin_mono (subset_compl_comm.1 h))]

private lemma isCycleAway_ofTwistedInt {B K : Set X} (h : K ⊆ Bᶜ)
    {g : TwistedChains X ℤ (m + 1)} (hg : IsRelCycle B K g) :
    IsCycleAway K (ofTwistedInt (m + 1) g) := by
  rw [← isRelCycle_scalarChain, scalarChain_ofTwistedInt, IsRelCycle, awayChains_empty_left]
  rwa [IsRelCycle, awayChains_eq_within h] at hg

private lemma isNullAway_ofTwistedInt {B K : Set X} (h : K ⊆ Bᶜ)
    {g : TwistedChains X ℤ (m + 1)} :
    IsRelNull B K g ↔ IsNullAway K (ofTwistedInt (m + 1) g) := by
  rw [← isRelNull_scalarChain, scalarChain_ofTwistedInt, IsRelNull, IsRelNull,
    awayChains_empty_left, awayChains_eq_within h]

/-- Near every point of an oriented manifold one chain is a local generator at every point and has
degree one at the interior points. -/
private theorem exists_nhds_signed (hX : IsTopologicalManifoldWithBoundary (m + 2) X)
    {A : Set (OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (m + 1 + 1))))}
    (hA : ∀ x ∈ manifoldInterior (m + 2) X, ∃ e ∈ A, x ∈ e.source)
    (hAA : ChangesPreserveOrientation A) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ g : TwistedChains X ℤ (m + 2),
      IsRelCycle (manifoldBoundary (m + 2) X) V g ∧
      (∀ y ∈ V, IsLocalGenerator (manifoldBoundary (m + 2) X) y g) ∧
      ∀ y ∈ V ∩ manifoldInterior (m + 2) X, atlasDegree A y (ofTwistedInt (m + 2) g) = 1 := by
  have := hX.t2Space
  set B := manifoldBoundary (m + 2) X
  have hint : ∀ {K : Set X}, K ⊆ manifoldInterior (m + 2) X → K ⊆ Bᶜ := fun hK y hy hyB ↦
    hyB (hK hy)
  obtain ⟨N, hN, g, hg, hgen⟩ := hX.exists_nhds_isLocalGenerator x
  obtain ⟨V, hVN, hV, hxV, hconv⟩ := hX.hasConvexNhds x N hN
  have := hconv.contractibleSpace ⟨x, hxV⟩
  set D := V ∩ manifoldInterior (m + 2) X
  let deg : X → ℤ := fun y ↦ atlasDegree A y (ofTwistedInt (m + 2) g)
  have hD : IsPreconnected D := by
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    have he := hV.isOpenEmbedding_subtypeVal
    have hVint : manifoldInterior (m + 2) V = Subtype.val ⁻¹' manifoldInterior (m + 2) X :=
      Set.ext fun y ↦
        OpenPartialHomeomorph.mem_manifoldInterior_iff (he.toOpenPartialHomeomorph _) (by simp)
    have := (hX.of_isOpenEmbedding he).isPreconnected_manifoldInterior.image _
      continuous_subtype_val.continuousOn
    rwa [hVint, Subtype.image_preimage_coe] at this
  have hconst : ∀ y ∈ D, ∀ᶠ z in 𝓝[D] y, deg z = deg y := by
    intro y hy
    obtain ⟨e, he, hye⟩ := hA y hy.2
    obtain ⟨K, -, hK, -, hKD, -, hdeg⟩ := exists_nhds_atlasDegree_eq hAA he hye
      ((hV.inter isOpen_manifoldInterior).mem_nhds hy)
    have hcyc := isCycleAway_ofTwistedInt (hint (fun z hz ↦ (hKD hz).2))
      (hg.mono fun z hz ↦ hVN (hKD hz).1)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hK] with z hz
    exact hdeg _ hcyc z hz y (mem_of_mem_nhds hK)
  have hone : ∀ y ∈ D, deg y * deg y = 1 := by
    intro y hy
    obtain ⟨e, he, hye⟩ := hA y hy.2
    have hyB : {y} ⊆ Bᶜ := hint (singleton_subset_iff.2 hy.2)
    have hgy := hgen y (hVN hy.1)
    refine Int.isUnit_mul_self (Int.isUnit_iff_natAbs_eq.2
      (natAbs_atlasDegree_eq_one hAA he hye (isCycleAway_ofTwistedInt hyB hgy.isRelCycle)
        fun z hz ↦ ?_))
    have hz' : IsRelCycle B {y} (scalarChain ℤ (m + 2) z) := by
      rw [IsRelCycle, awayChains_eq_within hyB, ← awayChains_empty_left]
      exact isRelCycle_scalarChain.2 hz
    obtain ⟨k, hk⟩ := hgy.exists_smul _ hz'
    refine ⟨k, ?_⟩
    rwa [isNullAway_ofTwistedInt hyB, map_sub, ofTwistedInt_scalarChain,
      map_zsmul (ofTwistedInt (m + 2))] at hk
  obtain ⟨y₀, hy₀V, hy₀⟩ := hX.dense_manifoldInterior.inter_open_nonempty V hV ⟨x, hxV⟩
  have heq : ∀ y ∈ D, deg y = deg y₀ := fun y hy ↦
    hD.constant (f := deg) (fun z hz ↦ continuousWithinAt_const.congr_of_eventuallyEq
      (hconst z hz) rfl) hy ⟨hy₀V, hy₀⟩
  refine ⟨V, hV, hxV, deg y₀ • g, ?_, fun y hy ↦ (hgen y (hVN hy)).smul_sign (hone _ ⟨hy₀V, hy₀⟩),
    fun y hy ↦ ?_⟩
  · rw [IsRelCycle, map_smul]
    exact Submodule.smul_mem _ _ (hg.mono hVN)
  · obtain ⟨e, he, hye⟩ := hA y hy.2
    rw [map_zsmul (ofTwistedInt (m + 2)), atlasDegree_zsmul hAA he hye
      (isCycleAway_ofTwistedInt (hint (singleton_subset_iff.2 hy.2))
        (hgen y (hVN hy.1)).isRelCycle), show atlasDegree A y _ = deg y₀ from heq y hy]
    exact hone _ ⟨hy₀V, hy₀⟩

/-- A compact oriented manifold with boundary has a chain, with any coefficients and with boundary
in its boundary, that is a local generator at every point. -/
theorem IsOrientableManifold.exists_fundamentalChain [CompactSpace X]
    (h : IsOrientableManifold (m + 2) X) (R : Type) [CommRing R] :
    ∃ μ : TwistedChains X R (m + 2),
      chainBoundary X R (m + 1) μ ∈ twistedWithin R (manifoldBoundary (m + 2) X) (m + 1) ∧
      ∀ x, IsLocalGenerator (manifoldBoundary (m + 2) X) x μ := by
  obtain ⟨hX, A, hA, hAA⟩ := h
  have := hX.t2Space
  set B := manifoldBoundary (m + 2) X
  choose V hV hxV g hg hgen hdeg using fun x ↦ exists_nhds_signed hX hA hAA x
  have hlocal : ∀ x ∈ (univ : Set X), ∃ N ∈ 𝓝 x, ∃ c, IsRelCycle B N c ∧
      ∀ y ∈ N, y ∈ (univ : Set X) → IsRelNull B {y} (c - g y) := by
    refine fun x _ ↦ ⟨V x, (hV x).mem_nhds (hxV x), g x, hg x, fun y hy _ ↦ ?_⟩
    obtain ⟨a, -, ha⟩ := (hgen x y hy).exists_sign (hgen y y (hxV y))
    obtain ⟨U, hU, hyU, hgU⟩ := ha.exists_isOpen
    obtain ⟨z, ⟨⟨hzU, hzx⟩, hzy⟩, hz⟩ := hX.dense_manifoldInterior.inter_open_nonempty
      (U ∩ V x ∩ V y) ((hU.inter (hV x)).inter (hV y))
      ⟨y, ⟨singleton_subset_iff.1 hyU, hy⟩, hxV y⟩
    obtain ⟨e, he, hze⟩ := hA z hz
    have hzB : {z} ⊆ Bᶜ := singleton_subset_iff.2 fun hzB ↦ hzB hz
    have hnull := hgU.mono (singleton_subset_iff.2 hzU)
    rw [isNullAway_ofTwistedInt hzB, map_sub, map_zsmul (ofTwistedInt (m + 2))] at hnull
    have h0 := atlasDegree_eq_zero_of_isNullAway hAA he hze hnull
    have hcx := isCycleAway_ofTwistedInt hzB (hgen x z hzx).isRelCycle
    have hcy := isCycleAway_ofTwistedInt hzB (hgen y z hzy).isRelCycle
    rw [sub_eq_add_neg, ← neg_zsmul, atlasDegree_add hAA he hze hcx (hcy.zsmul _),
      atlasDegree_zsmul hAA he hze hcy, hdeg x z ⟨hzx, hz⟩, hdeg y z ⟨hzy, hz⟩, mul_one] at h0
    rwa [show a = 1 by linarith, one_smul] at ha
  obtain ⟨μ, hμ, hμs⟩ := exists_isRelCycle_of_local isCompact_univ g hlocal
    fun L hL _ ↦ hX.isRelAcyclicAbove_compact hL le_rfl
  refine ⟨mapCoeffs (Int.castRingHom R) (m + 2) μ, ?_, fun x ↦ hX.mapCoeffs_isLocalGenerator
    ((hgen x x (hxV x)).of_isRelNull_sub (by simpa using (hμs x trivial).smul (-1)))⟩
  rw [← mapCoeffs_chainBoundary]
  exact mapCoeffs_mem_within _ (isRelCycle_univ_iff.1 hμ)

end Canon
