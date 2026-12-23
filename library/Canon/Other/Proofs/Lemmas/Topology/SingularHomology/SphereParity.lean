import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.WallClasses
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Parity across a null-homotopic sphere

A map of the ball into a 3-manifold with boundary which embeds the rim gives, as
its local class modulo two, a set of points off the image of the rim which is locally constant
there, lies in a compact set and off the boundary, and changes across every flat point of the
rim.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.exists_parity_set_of_boundary`
* `Canon.exists_parity_set`
-/

noncomputable section

open Finsupp Set Metric Filter Topology

namespace Canon

section Transfer

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {k : ℕ}

/-- Reading integral chains in another ring commutes with induced maps. -/
lemma mapCoeffs_pushTwisted (f : C(X, Y)) (c : TwistedChains X ℤ k) :
    mapCoeffs (Int.castRingHom R) k (pushTwisted ℤ f k c) =
      pushTwisted R f k (mapCoeffs (Int.castRingHom R) k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a => simp [mapCoeffs_single, pushTwisted_single]

/-- An integral null chain is null with any coefficients. -/
lemma IsRelNull.mapCoeffs {B K : Set X} {c : TwistedChains X ℤ k} (hc : IsRelNull B K c) :
    IsRelNull B K (mapCoeffs (Int.castRingHom R) k c) := by
  obtain ⟨w, hw⟩ := hc
  exact ⟨Canon.mapCoeffs (Int.castRingHom R) (k + 1) w, by
    rw [← mapCoeffs_chainBoundary, ← map_sub]; exact mapCoeffs_mem_awayChains hw⟩

/-- A cycle modulo the chains missing a set is one modulo more chains. -/
lemma IsRelCycle.of_empty {B K : Set X} {c : TwistedChains X R (k + 1)}
    (hc : IsRelCycle ∅ K c) : IsRelCycle B K c := by
  rw [IsRelCycle, awayChains_empty_left] at hc
  exact Submodule.mem_sup_left hc

/-- A chain null modulo the chains missing a set is null modulo more chains. -/
lemma IsRelNull.of_empty {B K : Set X} {c : TwistedChains X R k} (hc : IsRelNull ∅ K c) :
    IsRelNull B K c := by
  obtain ⟨w, hw⟩ := hc
  rw [awayChains_empty_left] at hw
  exact ⟨w, Submodule.mem_sup_left hw⟩

/-- Near a point at which a chain is a cycle it is one. -/
lemma eventually_isRelCycle [T2Space X] {B : Set X} {x : X} {c : TwistedChains X R (k + 1)}
    (hc : IsRelCycle B {x} c) : ∀ᶠ y in 𝓝 x, IsRelCycle B {y} c := by
  obtain ⟨U, hU, hxU, h⟩ := hc.exists_isOpen
  filter_upwards [hU.mem_nhds (singleton_subset_iff.1 hxU)] with y hy
  exact h.mono (singleton_subset_iff.2 hy)

end Transfer

variable {Y : Type} [TopologicalSpace Y] {e : TwistedChains Y (ZMod 2) 3}

/-- Modulo two, two cycles of the dimension that are not null at a point differ by a null one. -/
lemma IsTopologicalManifoldWithBoundary.isRelNull_add_of_not
    (hY : IsTopologicalManifoldWithBoundary 3 Y) {y : Y} {c d : TwistedChains Y (ZMod 2) 3}
    (hc : IsRelCycle (manifoldBoundary 3 Y) {y} c) (hd : IsRelCycle (manifoldBoundary 3 Y) {y} d)
    (hc0 : ¬ IsRelNull (manifoldBoundary 3 Y) {y} c)
    (hd0 : ¬ IsRelNull (manifoldBoundary 3 Y) {y} d) :
    IsRelNull (manifoldBoundary 3 Y) {y} (c + d) := by
  obtain ⟨N, hN, g, -, hg⟩ := hY.exists_nhds_isLocalGenerator (m := 1) y
  have hgR := hY.mapCoeffs_isLocalGenerator (R := ZMod 2) (hg y (mem_of_mem_nhds hN))
  obtain ⟨a, ha⟩ := hgR.exists_smul c hc
  obtain ⟨b, hb⟩ := hgR.exists_smul d hd
  have key : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases key a with rfl | rfl
  · exact absurd (by simpa using ha) hc0
  rcases key b with rfl | rfl
  · exact absurd (by simpa using hb) hd0
  have := ha.add hb
  rwa [sub_add_sub_comm, ← add_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul, sub_zero]
    at this

/-- At a boundary point of a manifold every cycle of the dimension modulo the chains missing the
point is null. -/
theorem IsTopologicalManifoldWithBoundary.isRelAcyclic_boundary
    (hY : IsTopologicalManifoldWithBoundary 3 Y) {y : Y} (hy : y ∈ manifoldBoundary 3 Y) :
    IsRelAcyclicAbove (ZMod 2) ∅ {y} 2 := by
  have := hY.t2Space
  obtain ⟨χ, hχ⟩ := hY.exists_chart y
  let f : C(χ.source, EuclideanHalfSpace 3) :=
    ⟨χ.source.domRestrict χ, χ.continuousOn.domRestrict⟩
  refine IsRelAcyclicAbove.of_isOpenEmbedding (subtypeInclusion χ.source)
    χ.open_source.isOpenEmbedding_subtypeVal f (B' := ∅)
    (χ.open_target.isOpenEmbedding_subtypeVal.comp χ.toHomeomorphSourceTarget.isOpenEmbedding)
    (by simp) (p := ⟨y, hχ⟩) fun c hc ↦ ?_
  have h0 : (χ y).1 0 = 0 := mem_manifoldBoundary_halfSpace_iff.1
    ((OpenPartialHomeomorph.mem_manifoldBoundary_iff χ hχ).1 hy)
  rw [IsRelCycle, awayChains_empty_left] at hc
  obtain ⟨w, -, hw⟩ := (isRelAcyclic_compl_of_eq_zero (m := 1) h0).succ 2 c
    (by rw [twistedWithin_univ]; trivial) hc
  exact ⟨w, by rwa [awayChains_empty_left]⟩

/-- The chart of a ball keeps the sign of the first coordinate when its centre has none. -/
lemma univBall_apply_zero {z : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r) (hz : z 0 = 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ a : ℝ, 0 < a ∧ (OpenPartialHomeomorph.univBall z r v) 0 = a * v 0 := by
  refine ⟨r * (√(1 + ‖v‖ ^ 2))⁻¹, by positivity, ?_⟩
  simp [OpenPartialHomeomorph.univBall, hr, OpenPartialHomeomorph.unitBallBall,
    OpenPartialHomeomorph.univUnitBall, hz, mul_assoc]

/-- Across a point of a closed set in which the boundary of a chain lies, and near which the set is
a plane, the class of the chain changes as soon as that of its boundary is not null. -/
theorem IsTopologicalManifoldWithBoundary.exists_parity_flip
    (hY : IsTopologicalManifoldWithBoundary 3 Y) {S : Set Y} {c : TwistedChains S (ZMod 2) 2}
    (he : chainBoundary Y (ZMod 2) 2 e = pushTwisted (ZMod 2) (subtypeInclusion S) 2 c)
    (ψ : C(EuclideanSpace ℝ (Fin 3), Y)) (hψ : IsOpenEmbedding ψ)
    (hψS : ∀ v, ψ v ∈ S ↔ v 0 = 0)
    (hc : ∀ hs : ψ 0 ∈ S, ¬ IsRelNull ∅ {(⟨ψ 0, hs⟩ : S)} c) :
    ∃ U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ∀ v ∈ U, ∀ w ∈ U, 0 < v 0 → w 0 < 0 →
      (IsRelNull (manifoldBoundary 3 Y) {ψ v} e ↔
        ¬ IsRelNull (manifoldBoundary 3 Y) {ψ w} e) := by
  have := hY.t2Space
  set B := manifoldBoundary 3 Y
  -- the half-space as a piece of space
  let i : C(EuclideanHalfSpace 3, EuclideanSpace ℝ (Fin 3)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let x : EuclideanHalfSpace 3 := ⟨0, le_rfl⟩
  have hx : x.1 0 = 0 := rfl
  let ι : C(EuclideanSpace ℝ (Fin 2), S) :=
    ⟨fun w ↦ ⟨ψ (i (wallIncl 1 w)), (hψS _).2 rfl⟩, by fun_prop⟩
  have hplane : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 →
      ∃ w, i (wallIncl 1 w) = v := fun v hv ↦
    ⟨wallProj 1 (⟨v, hv.ge⟩ : EuclideanHalfSpace 3),
      congrArg Subtype.val (wallIncl_wallProj (z := (⟨v, hv.ge⟩ : EuclideanHalfSpace 3)) hv)⟩
  have hι : IsOpenEmbedding ι := by
    refine ⟨IsEmbedding.of_comp ι.continuous continuous_subtype_val ?_, ?_⟩
    · refine hψ.isEmbedding.comp (IsEmbedding.of_leftInverse (f := fun v ↦ WithLp.toLp 2
        fun k : Fin 2 ↦ v k.succ) (fun w ↦ PiLp.ext fun k ↦ ?_) (by fun_prop) (by fun_prop))
      simp [i, wallIncl]
    · rw [show range ι = Subtype.val ⁻¹' range ψ from Set.ext fun p ↦
        ⟨fun ⟨w, hw⟩ ↦ hw ▸ ⟨_, rfl⟩, fun ⟨v, hv⟩ ↦ by
          obtain ⟨w, hw⟩ := hplane v ((hψS v).1 (hv ▸ p.2))
          exact ⟨w, Subtype.ext (by show ψ (i (wallIncl 1 w)) = _; rw [hw, hv])⟩⟩]
      exact hψ.isOpen_range.preimage continuous_subtype_val
  let o : EuclideanSpace ℝ (Fin 2) := wallProj 1 x
  have ho : i (wallIncl 1 o) = 0 := congrArg Subtype.val (wallIncl_wallProj hx)
  have hιo : (ι o : Y) = ψ 0 := congrArg ψ ho
  have hcyc : IsRelCycle ∅ {ι o} c := by
    rw [IsRelCycle, awayChains_empty_left]
    have h0 : chainBoundary S (ZMod 2) 1 c = 0 := by
      refine pushTwisted_subtype_injective S ?_
      rw [map_zero, chainBoundary_pushTwisted, ← he, EdgeTwist.boundary_boundary]
    rw [h0]
    exact zero_mem _
  rw [← image_singleton] at hcyc
  obtain ⟨z, hz, hcz⟩ := exists_pushTwisted_isRelNull_sub ι hι
    (by rw [image_singleton]; exact isClosed_singleton) hcyc
  rw [preimage_empty] at hz
  rw [image_singleton] at hcz
  have hz0 : ¬ IsRelNull ∅ {wallProj 1 x} z := fun h ↦ hc (hιo ▸ (ι o).2) <| by
    have := hcz.add (h.pushTwisted ι (B' := ∅) (L := {ι o}) (mapsTo_empty _ _)
      fun w hw e ↦ hw (hι.injective e))
    rw [sub_add_cancel] at this
    rwa [show (⟨ψ 0, hιo ▸ (ι o).2⟩ : S) = ι o from Subtype.ext hιo.symm]
  obtain ⟨G, hG, hGnull⟩ := exists_wallLift hx hz hz0
  obtain ⟨u, hu⟩ := hcz
  rw [awayChains_empty_left] at hu
  set σ := subtypeInclusion S
  let k : C(EuclideanHalfSpace 3, Y) := ψ.comp i
  have hk : Function.Injective k := hψ.injective.comp Subtype.val_injective
  have hkx : k x = ψ 0 := rfl
  set e₁ := e - pushTwisted (ZMod 2) σ 3 u - pushTwisted (ZMod 2) k 3 G with he₁
  have he₁c : IsRelCycle B {ψ 0} e₁ := by
    refine IsRelCycle.of_empty ?_
    rw [IsRelCycle, awayChains_empty_left, he₁, map_sub, map_sub, he, ← chainBoundary_pushTwisted,
      ← chainBoundary_pushTwisted]
    have h1 := pushTwisted_mem_within σ (B := {ψ 0}ᶜ)
      (fun p (hp : p ≠ ι o) (h : (p : Y) = ψ 0) ↦ hp (Subtype.ext (h.trans hιo.symm))) hu
    have h2 :=
      pushTwisted_mem_within k (B := {ψ 0}ᶜ) (fun p (hp : p ≠ x) (h : k p = ψ 0) ↦ hp
      (hk (h.trans hkx.symm))) hG
    rw [map_sub, map_sub, pushTwisted_pushTwisted] at h1
    rw [map_sub, pushTwisted_pushTwisted] at h2
    have hσι : σ.comp ι = k.comp (wallIncl 1) := rfl
    rw [hσι] at h1
    convert add_mem h1 h2 using 1
    abel
  obtain ⟨U₀, hU₀o, hGU₀, hGcyc⟩ := (show IsRelCycle (manifoldBoundary 3
      (EuclideanHalfSpace 3)) {x} G by
    rw [IsRelCycle, awayChains, sup_comm]
    simpa using Submodule.add_mem_sup (pushTwisted_mem_within (wallIncl 1) (A := univ)
      (fun w _ ↦ wallIncl_mem_boundary w) (c := z) (by rw [twistedWithin_univ]; trivial))
      (neg_mem hG)).exists_isOpen
  let clamp : C(EuclideanSpace ℝ (Fin 3), EuclideanHalfSpace 3) :=
    ⟨fun v ↦ ⟨v + (max (v 0) 0 - v 0) • EuclideanSpace.single 0 (1 : ℝ), by simp⟩,
      Continuous.subtype_mk (by fun_prop) fun v ↦ by simp⟩
  have hclamp : ∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ v 0 → (clamp v).1 = v :=
    fun v hv ↦ by simp [clamp, hv]
  have hc0 : clamp 0 = x := Subtype.ext (hclamp 0 le_rfl)
  have hkG : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), 0 < v 0 →
      IsRelCycle B {ψ v} (pushTwisted (ZMod 2) k 3 G) ∧
        ¬ IsRelNull B {ψ v} (pushTwisted (ZMod 2) k 3 G) := by
    have h1 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), clamp v ∈ U₀ :=
      clamp.continuous.continuousAt.eventually_mem
        (hU₀o.mem_nhds (by rw [hc0]; exact singleton_subset_iff.1 hGU₀))
    have h2 := (hc0 ▸ hGnull : ∀ᶠ y in 𝓝 (clamp 0),
      ¬ IsRelNull (manifoldBoundary 3 (EuclideanHalfSpace 3)) {y} G)
    filter_upwards [h1, clamp.continuous.continuousAt.eventually h2] with v hv hvn hv0
    have hi : MapsTo i ({clamp v}ᶜ : Set _) {v}ᶜ := fun p hp h ↦ hp (by
      rw [mem_singleton_iff] at h ⊢
      exact Subtype.ext (h.trans (hclamp v hv0.le).symm))
    have hiG : IsRelCycle ∅ {v} (pushTwisted (ZMod 2) i 3 G) := by
      have := (hGcyc.mono (singleton_subset_iff.2 hv)).pushTwisted i (B' := {p | p 0 = 0})
        (L := {v}) (fun p hp ↦ mem_manifoldBoundary_halfSpace_iff.1 hp) hi
      rw [IsRelCycle, awayChains_of_subset_compl] at this
      · exact this
      · exact fun p (hp : p 0 = 0) (h : p = v) ↦ hv0.ne' (h ▸ hp)
    refine ⟨?_, fun hn ↦ hvn ?_⟩
    · rw [show k = ψ.comp i from rfl, ← pushTwisted_pushTwisted, ← image_singleton (f := ψ)]
      exact (hiG.pushTwisted ψ (B' := ∅) (L := ψ '' {v}) (mapsTo_empty _ _)
        fun p hp ⟨q, hq, h⟩ ↦ hp (hψ.injective h ▸ hq)).of_empty
    · have hB : ψ ⁻¹' B = ∅ := eq_empty_of_forall_notMem fun p hp ↦ hp
        (show ψ p ∈ manifoldInterior 3 Y from ⟨(hψ.toOpenPartialHomeomorph ψ).symm, by simp⟩)
      rw [show k = ψ.comp i from rfl, ← pushTwisted_pushTwisted, ← image_singleton (f := ψ)] at hn
      have := isRelNull_of_pushTwisted ψ hψ (by rw [image_singleton]; exact isClosed_singleton)
        (by rwa [hB]) hn
      rw [hB] at this
      have hpush :=
        this.pushTwisted clamp (B' := ∅) (L := {clamp v}) (mapsTo_empty _ _) fun p hp h ↦ by
        rw [mem_singleton_iff] at h
        have h0 := congrArg Subtype.val h
        simp only [hclamp v hv0.le] at h0
        rcases le_or_gt 0 (p 0) with hp0 | hp0
        · exact hp (by rw [hclamp p hp0] at h0; exact h0)
        · have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) h0
          simp [clamp, max_eq_right hp0.le] at this
          exact hv0.ne this
      rw [pushTwisted_pushTwisted, show clamp.comp i = ContinuousMap.id _ from
        ContinuousMap.ext fun p ↦ Subtype.ext (hclamp p.1 p.2)] at hpush
      refine IsRelNull.of_empty ?_
      convert hpush using 1
      exact (Finsupp.mapDomain_id (v := G)).symm
  obtain ⟨U, hU, hUmem⟩ := eventually_iff_exists_mem.1 (hkG.and
    ((ψ.continuous.continuousAt.eventually (hY.eventually_isRelNull_iff (m := 1) he₁c)).and
      (ψ.continuous.continuousAt.eventually
        (eventually_isRelCycle he₁c))))
  refine ⟨U, hU, fun v hv w hw hv0 hw0 ↦ ?_⟩
  obtain ⟨hGv, hv1, hv1c⟩ := hUmem v hv
  obtain ⟨-, hw1, -⟩ := hUmem w hw
  obtain ⟨hGvc, hGvn⟩ := hGv hv0
  have havoid : ∀ p, p 0 ≠ 0 → IsRelNull B {ψ p} (pushTwisted (ZMod 2) σ 3 u) := fun p hp ↦
    isRelNull_of_mem (Submodule.mem_sup_left (pushTwisted_mem_within σ (A := univ)
      (B := {ψ p}ᶜ) (fun q _ (h : (q : Y) = ψ p) ↦ hp ((hψS p).1 (h ▸ q.2)))
      (by rw [twistedWithin_univ]; trivial)))
  have hwG : IsRelNull B {ψ w} (pushTwisted (ZMod 2) k 3 G) :=
    isRelNull_of_mem (Submodule.mem_sup_left (pushTwisted_mem_within k (A := univ)
      (B := {ψ w}ᶜ) (fun q _ (h : k q = ψ w) ↦ by
        have : q.1 = w := hψ.injective h
        exact hw0.not_ge (this ▸ q.2)) (by rw [twistedWithin_univ]; trivial)))
  have hew : IsRelNull B {ψ w} e ↔ IsRelNull B {ψ w} e₁ := by
    refine ⟨fun h ↦ (h.sub (havoid w hw0.ne)).sub hwG, fun h ↦ ?_⟩
    simpa [he₁] using (h.add hwG).add (havoid w hw0.ne)
  have hev : IsRelNull B {ψ v} e ↔ IsRelNull B {ψ v} (e₁ + pushTwisted (ZMod 2) k 3 G) := by
    rw [he₁, sub_add_cancel]
    refine ⟨fun h ↦ h.sub (havoid v hv0.ne'), fun h ↦ ?_⟩
    simpa using h.add (havoid v hv0.ne')
  rw [hev, hew, hw1]
  refine ⟨fun h hq ↦ hGvn ?_, fun hq ↦ hY.isRelNull_add_of_not hv1c hGvc
    (fun h ↦ hq (hv1.1 h)) hGvn⟩
  simpa using h.sub (hv1.2 hq)

/-- The ball carries a chain whose boundary lies in the sphere and is null at none of its points.
-/
theorem exists_ball_chain : ∃ μ ∈ twistedWithin (ZMod 2)
      (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) 3,
    ∃ c : TwistedChains (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ZMod 2) 2,
      chainBoundary _ (ZMod 2) 2 μ = pushTwisted (ZMod 2) (subtypeInclusion _) 2 c ∧
        ∀ t, ¬ IsRelNull ∅ {t} c := by
  let E := EuclideanSpace ℝ (Fin 3)
  obtain ⟨g, hg, hgen⟩ := exists_forall_isLocalGenerator_closedBall (m := 2) (0 : E) zero_le_two
  set gR := mapCoeffs (Int.castRingHom (ZMod 2)) 3 g
  have hgR : IsRelCycle ∅ (closedBall (0 : E) 2) gR := by
    rw [IsRelCycle, ← mapCoeffs_chainBoundary]
    exact mapCoeffs_mem_awayChains hg
  let r : C(E, E) := ⟨fun v ↦ (max 1 ‖v‖)⁻¹ • v,
    ((continuous_const.max continuous_norm).inv₀ fun v ↦
      (zero_lt_one.trans_le (le_max_left 1 ‖v‖)).ne').smul continuous_id⟩
  have hr : ∀ v : E, ‖r v‖ = (max 1 ‖v‖)⁻¹ * ‖v‖ := fun v ↦ by
    show ‖(max 1 ‖v‖)⁻¹ • v‖ = _
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
  set μ := pushTwisted (ZMod 2) r 3 gR with hμdef
  have hμ : μ ∈ twistedWithin (ZMod 2) (closedBall (0 : E) 1) 3 :=
    pushTwisted_mem_within r (A := univ) (fun v _ ↦ by
      rw [mem_closedBall_zero_iff, hr, inv_mul_le_one₀ (zero_lt_one.trans_le (le_max_left _ _))]
      exact le_max_right _ _) (by rw [twistedWithin_univ]; trivial)
  obtain ⟨c, hc⟩ := exists_pushTwisted_eq (A := sphere (0 : E) 1) (c := chainBoundary E _ 2 μ) <| by
    rw [hμdef, ← chainBoundary_pushTwisted]
    refine pushTwisted_mem_within r (fun v hv ↦ ?_)
      (by rwa [IsRelCycle, awayChains_empty_left] at hgR)
    have : 2 < ‖v‖ := by simpa using hv
    rw [mem_sphere_zero_iff_norm, hr, max_eq_right (by linarith), inv_mul_cancel₀ (by linarith)]
  refine ⟨μ, hμ, c, hc.symm, fun t hnull ↦ ?_⟩
  obtain ⟨v, hv⟩ := hnull
  rw [awayChains_empty_left] at hv
  set σ := subtypeInclusion (sphere (0 : E) 1)
  have hE : IsTopologicalManifoldWithBoundary 3 E :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace
  have hB : manifoldBoundary (1 + 2) E = ∅ := manifoldBoundary_euclideanSpace
  set μ' := μ - pushTwisted (ZMod 2) σ 3 v
  have hcyc : IsRelCycle ∅ {(t : E)} μ' := by
    rw [IsRelCycle, awayChains_empty_left, map_sub, ← hc, ← chainBoundary_pushTwisted, ← map_sub]
    exact pushTwisted_mem_within σ (A := ({t}ᶜ : Set _)) (B := {(t : E)}ᶜ)
      (fun p hp (h : σ p = t) ↦ hp (Subtype.ext h)) hv
  have hloc := hE.eventually_isRelNull_iff (m := 1) (hB.symm ▸ hcyc)
  rw [hB] at hloc
  have hoff : ∀ y : E, ‖y‖ ≠ 1 → IsRelNull ∅ {y} (pushTwisted (ZMod 2) σ 3 v) := fun y hy ↦
    isRelNull_of_mem (Submodule.mem_sup_left (pushTwisted_mem_within σ (A := univ) (B := {y}ᶜ)
      (fun p _ (h : (p : E) = y) ↦ hy (h ▸ mem_sphere_zero_iff_norm.1 p.2))
      (by rw [twistedWithin_univ]; trivial)))
  have hout : ∀ y : E, 1 < ‖y‖ → IsRelNull ∅ {y} μ' := fun y hy ↦
    (isRelNull_of_mem (Submodule.mem_sup_left (twistedWithin_mono (fun p hp (h : p = y) ↦
      hy.not_ge (h ▸ mem_closedBall_zero_iff.1 hp)) hμ))).sub (hoff y hy.ne')
  have ht : ‖(t : E)‖ = 1 := mem_sphere_zero_iff_norm.1 t.2
  have hlim : Tendsto (fun s : ℝ ↦ s • (t : E)) (𝓝 1) (𝓝 (t : E)) :=
    (continuous_id.smul (continuous_const (y := (t : E)))).tendsto' 1 _ (one_smul ℝ _)
  obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually hloc)
  set s := min δ 1 / 2 with hs
  have hs0 : 0 < s := by positivity
  have hsδ : s < δ := by linarith [min_le_left δ 1]
  have hs1 : s ≤ 1 / 2 := by linarith [min_le_right δ 1]
  have hnorm : ∀ a : ℝ, 0 ≤ a → ‖a • (t : E)‖ = a := fun a ha ↦ by
    rw [norm_smul, ht, mul_one, Real.norm_of_nonneg ha]
  have hin : IsRelNull ∅ {(1 - s) • (t : E)} μ' := by
    refine (hδt (y := 1 - s) (by simp [abs_of_pos hs0, hsδ])).2 <|
      (hδt (y := 1 + s) (by simp [abs_of_pos hs0, hsδ])).1 (hout _ ?_)
    rw [hnorm _ (by linarith)]
    linarith
  set y := (1 - s) • (t : E)
  have hy : ‖y‖ < 1 := by rw [hnorm _ (by linarith)]; linarith
  have hμy : IsRelNull ∅ {y} μ := by simpa [μ'] using hin.add (hoff y hy.ne)
  have hyK : y ∈ closedBall (0 : E) 2 := mem_closedBall_zero_iff.2 (by linarith)
  have hry : MapsTo r ({y}ᶜ : Set E) {y}ᶜ := fun v (hv : v ≠ y) (h : r v = y) ↦ by
    rcases le_total ‖v‖ 1 with h1 | h1
    · exact hv (by simpa [r, max_eq_left h1] using h)
    · rw [← h, hr, max_eq_right h1, inv_mul_cancel₀ (by linarith)] at hy
      exact lt_irrefl _ hy
  have hid : MapsTo (ContinuousMap.id E) ({y}ᶜ : Set E) {y}ᶜ := fun _ h ↦ h
  have hhom := (isRelNull_pushTwisted_sub_of_homotopic (m := 1) hry hid ?_
    (hg.mono (singleton_subset_iff.2 hyK))).mapCoeffs (R := ZMod 2)
  · rw [map_sub, mapCoeffs_pushTwisted, mapCoeffs_pushTwisted] at hhom
    have hgy : IsRelNull ∅ {y} gR := by
      have := hμy.sub hhom
      rw [sub_sub_cancel] at this
      convert this using 1
      exact (Finsupp.mapDomain_id (v := gR)).symm
    exact one_ne_zero (((hgen y hyK).mapCoeffs_int (m := 2)
      (fun c ↦ by
        obtain ⟨q, hq⟩ := exists_ne y
        exact isRelNull_zero_of_contractible hq c)
      fun k hk ↦ isRelAcyclicAbove_euclidean y hk).eq_zero (1 : ZMod 2) (by rwa [one_smul]))
  refine ⟨{
    toFun := fun q ↦ ⟨((1 - (q.1 : ℝ)) * (max 1 ‖(q.2 : E)‖)⁻¹ + q.1) • (q.2 : E), fun h ↦ ?_⟩
    continuous_toFun := Continuous.subtype_mk ?_ _
    map_zero_left := fun v ↦ Subtype.ext ?_
    map_one_left := fun v ↦ Subtype.ext ?_ }⟩
  · obtain ⟨⟨a, ha0, ha1⟩, ⟨v, hv⟩⟩ := q
    rcases le_total ‖v‖ 1 with h1 | h1
    · exact hv (by simpa [max_eq_left h1] using h)
    · rw [← show _ = y from h, max_eq_right h1, norm_smul, Real.norm_of_nonneg
        (add_nonneg (mul_nonneg (by linarith) (by positivity)) ha0), add_mul, mul_assoc,
        inv_mul_cancel₀ (by linarith)] at hy
      nlinarith [mul_le_mul_of_nonneg_left h1 ha0]
  · exact ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_const.max (continuous_subtype_val.comp continuous_snd).norm).inv₀ fun q ↦
        (zero_lt_one.trans_le (le_max_left 1 _)).ne')).add
      (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd))
  · simp [r]
  · simp only [Icc.coe_one, sub_self, zero_mul, zero_add, one_smul]
    rfl

/-- A chain of dimension three with boundary in a closed set gives, as its local class, a set of
points off the closed set which is locally constant there, lies in a compact set and off the
boundary, and changes from one side to the other at each flat point of the closed set at which
the boundary is not null. -/
theorem IsTopologicalManifoldWithBoundary.exists_parity_set_of_boundary {Y : Type}
    [TopologicalSpace Y] (hY : IsTopologicalManifoldWithBoundary 3 Y) {S : Set Y} (hS : IsClosed S)
    {c : TwistedChains S (ZMod 2) 2} {e : TwistedChains Y (ZMod 2) 3}
    (he : chainBoundary Y (ZMod 2) 2 e = pushTwisted (ZMod 2) (subtypeInclusion S) 2 c) :
    ∃ D C : Set Y, IsCompact C ∧ D ⊆ C \ manifoldBoundary 3 Y ∧ Disjoint D S ∧
      (∀ y ∉ S, ∀ᶠ w in 𝓝 y, w ∈ D ↔ y ∈ D) ∧
      ∀ φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)),
        (∀ z ∈ φ.source, z ∈ S ↔ φ z 0 = 0) → ∀ z ∈ φ.source, ∀ hz : z ∈ S,
          ¬ IsRelNull ∅ {(⟨z, hz⟩ : S)} c →
            ∃ U ∈ 𝓝 z, ∀ v ∈ U, ∀ w ∈ U, 0 < φ v 0 → φ w 0 < 0 → (v ∈ D ↔ w ∉ D) := by
  have := hY.t2Space
  set B := manifoldBoundary 3 Y
  have hcyc : ∀ y ∉ S, IsRelCycle ∅ {y} e := fun y hy ↦ by
    rw [IsRelCycle, awayChains_empty_left, he]
    exact pushTwisted_mem_within (subtypeInclusion S) (A := univ) (B := {y}ᶜ)
      (fun q _ (h : (q : Y) = y) ↦ hy (h ▸ q.2)) (by rw [twistedWithin_univ]; trivial)
  refine ⟨{y | y ∉ S ∧ ¬ IsRelNull B {y} e}, ⋃ σ ∈ e.support, range σ,
    e.support.isCompact_biUnion fun σ _ ↦ isCompact_range σ.continuous,
    fun y hy ↦ ⟨?_, fun hyB ↦ hy.2 ?_⟩, disjoint_left.2 fun y hy ↦ hy.1, fun y hy ↦ ?_,
    fun φ hφ z hzs hzS hnon ↦ ?_⟩
  · by_contra h
    refine hy.2 (isRelNull_of_mem (Submodule.mem_sup_left fun σ hσ p hp (he : p = y) ↦ h ?_))
    exact mem_iUnion₂.2 ⟨σ, hσ, he ▸ hp⟩
  · exact (hY.isRelAcyclic_boundary hyB _ (hcyc y hy.1)).of_empty
  · filter_upwards [hS.isOpen_compl.mem_nhds hy,
      hY.eventually_isRelNull_iff (m := 1) (hcyc y hy).of_empty] with w hw h
    exact ⟨fun hwD ↦ ⟨hy, fun hn ↦ hwD.2 (h.2 hn)⟩, fun hyD ↦ ⟨hw, fun hn ↦ hyD.2 (h.1 hn)⟩⟩
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 φ.open_target (φ z) (φ.map_source hzs)
  let u := OpenPartialHomeomorph.univBall (φ z) r
  have hut : u.target = ball (φ z) r := OpenPartialHomeomorph.univBall_target _ hr
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hu0 : ∀ v, (0 < (u v) 0 ↔ 0 < v 0) ∧ ((u v) 0 < 0 ↔ v 0 < 0) ∧ ((u v) 0 = 0 ↔ v 0 = 0) :=
    fun v ↦ by
    have h := univBall_apply_zero hr ((hφ z hzs).1 hzS) v
    obtain ⟨a, ha, h⟩ := h
    rw [h]
    exact ⟨mul_pos_iff_of_pos_left ha, ⟨fun h ↦ by nlinarith, mul_neg_of_pos_of_neg ha⟩,
      by simp [ha.ne']⟩
  set W := u.trans φ.symm
  have hWs : W.source = univ := by
    refine eq_univ_of_forall fun v ↦ ?_
    rw [OpenPartialHomeomorph.trans_source, hus]
    exact ⟨trivial, hrt (hut ▸ u.map_source (hus ▸ mem_univ v))⟩
  let ψ : C(EuclideanSpace ℝ (Fin 3), Y) :=
    ⟨W, continuousOn_univ.1 (hWs ▸ W.continuousOn)⟩
  have hψe : IsOpenEmbedding ψ := W.isOpenEmbedding hWs
  have hmem : ∀ v, u v ∈ φ.target := fun v ↦ hrt (hut ▸ u.map_source (hus ▸ mem_univ v))
  have hψφ : ∀ v, φ (ψ v) = u v := fun v ↦ φ.right_inv (hmem v)
  have hψ0 : ψ 0 = z := by
    show φ.symm (u 0) = z
    rw [OpenPartialHomeomorph.univBall_apply_zero, φ.left_inv hzs]
  have hψS : ∀ v, ψ v ∈ S ↔ v 0 = 0 := fun v ↦ by
    rw [show ψ v = φ.symm (u v) from rfl, hφ _ (φ.map_target (hmem v)), φ.right_inv (hmem v),
      (hu0 v).2.2]
  obtain ⟨U, hU, hflip⟩ := hY.exists_parity_flip he ψ hψe hψS fun hs ↦ by
    rwa [show (⟨ψ 0, hs⟩ : S) = ⟨z, hzS⟩ from Subtype.ext hψ0]
  refine ⟨ψ '' U, hψ0 ▸ hψe.image_mem_nhds.2 hU, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hv0 hw0
  rw [hψφ, (hu0 v).1] at hv0
  rw [hψφ, (hu0 w).2.1] at hw0
  simp only [mem_ofPred_eq, hψS, hv0.ne', hw0.ne, not_false_eq_true, true_and, not_not]
  rw [hflip v hv w hw hv0 hw0, not_not]


/-- A map of the ball into a manifold with boundary which embeds the sphere gives a
set of points off the image of the sphere which is locally constant there, lies in a compact set
and off the boundary, and changes from one side to the other at each flat point of the image. -/
theorem exists_parity_set {Y : Type} [TopologicalSpace Y]
    (hY : IsTopologicalManifoldWithBoundary 3 Y)
    (F : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, Y)) {S : Set Y}
    (hFS : F '' (Subtype.val ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = S)
    (hF : InjOn F (Subtype.val ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ D C : Set Y, IsCompact C ∧ D ⊆ C \ manifoldBoundary 3 Y ∧
      (∀ y ∉ S, ∀ᶠ w in 𝓝 y, w ∈ D ↔ y ∈ D) ∧
      ∀ φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)),
        (∀ z ∈ φ.source, z ∈ S ↔ φ z 0 = 0) → ∀ z ∈ φ.source ∩ S,
          ∃ U ∈ 𝓝 z, ∀ v ∈ U, ∀ w ∈ U, 0 < φ v 0 → φ w 0 < 0 → (v ∈ D ↔ w ∉ D) := by
  have := hY.t2Space
  obtain ⟨μ, hμ, c₀, hc₀, hc₀0⟩ := exists_ball_chain
  obtain ⟨μ₀, rfl⟩ := exists_pushTwisted_eq hμ
  let j : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨Set.inclusion sphere_subset_closedBall, continuous_inclusion _⟩
  have hb : chainBoundary _ (ZMod 2) 2 μ₀ = pushTwisted (ZMod 2) j 2 c₀ :=
    pushTwisted_subtype_injective _ (by
      rw [chainBoundary_pushTwisted, hc₀, pushTwisted_pushTwisted]
      rfl)
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, S) :=
    ⟨fun t ↦ ⟨F (j t), hFS ▸ mem_image_of_mem F
      (show j t ∈ Subtype.val ⁻¹' _ from t.2)⟩, by fun_prop⟩
  have hg : Function.Bijective g := by
    refine ⟨fun a b h ↦ ?_, fun y ↦ ?_⟩
    · have := hF (show j a ∈ Subtype.val ⁻¹' _ from a.2) (show j b ∈ Subtype.val ⁻¹' _ from b.2)
        (congrArg Subtype.val h)
      exact Subtype.ext (congrArg Subtype.val this :)
    · obtain ⟨p, hp, hpy⟩ := (Set.ext_iff.1 hFS y).2 y.2
      exact ⟨⟨p.1, hp⟩, Subtype.ext hpy⟩
  let γ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg) g.continuous
  set e := pushTwisted (ZMod 2) F 3 μ₀
  set c := pushTwisted (ZMod 2) g 2 c₀
  set σ := subtypeInclusion S
  have he : chainBoundary Y (ZMod 2) 2 e = pushTwisted (ZMod 2) σ 2 c := by
    rw [← chainBoundary_pushTwisted, hb, pushTwisted_pushTwisted, pushTwisted_pushTwisted]
    rfl
  have hnon : ∀ s : S, ¬ IsRelNull ∅ {s} c := fun s hs ↦ hc₀0 (γ.symm s) <| by
    have h := hs.pushTwisted (γ.symm : C(S, _)) (B' := ∅) (L := {γ.symm s}) (mapsTo_empty _ _)
      fun p hp h ↦ hp (γ.symm.injective h)
    rw [pushTwisted_pushTwisted, show (γ.symm : C(S, _)).comp g = ContinuousMap.id _ from
      ContinuousMap.ext fun t ↦ γ.symm_apply_apply t] at h
    convert h using 1
    exact (Finsupp.mapDomain_id (v := c₀)).symm
  have hcl : IsClosed S :=
    hFS ▸ (((isCompact_sphere _ _).isClosed.preimage continuous_subtype_val).isCompact.image
      F.continuous).isClosed
  obtain ⟨D, C, hC, hD, -, hloc, hflip⟩ := hY.exists_parity_set_of_boundary hcl he
  exact ⟨D, C, hC, hD, hloc, fun φ hφ z hz ↦ hflip φ hφ z hz.1 hz.2 (hnon _)⟩

end Canon
