import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.PairClasses
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Transfer of classes of a pair along open embeddings

Classes at a point, or on a compact set, inside an open subset of a space are those of the open
subset, by excision; so they are carried between two spaces that share a chart. A local generator
at a point is a cycle of which every cycle is, uniquely, a multiple up to null cycles.

## Main results

* `Canon.exists_pushTwisted_isRelNull_sub`
* `Canon.isRelNull_of_pushTwisted`
* `Canon.isLocalGenerator_pushTwisted_iff`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R]
  {B K : Set X} {n k : ℕ}

/-- A cycle at a point of which every cycle there is a unique multiple up to null cycles. -/
structure IsLocalGenerator (B : Set X) (x : X) (g : TwistedChains X R (n + 1)) : Prop where
  isRelCycle : IsRelCycle B {x} g
  exists_smul : ∀ z, IsRelCycle B {x} z → ∃ a : R, IsRelNull B {x} (z - a • g)
  eq_zero : ∀ a : R, IsRelNull B {x} (a • g) → a = 0

/-- A chain away from a set is null there. -/
lemma isRelNull_of_mem {c : TwistedChains X R n} (hc : c ∈ awayChains R B K n) :
    IsRelNull B K c :=
  ⟨0, by simpa using hc⟩

/-- A chain differing from a cycle by a null chain is a cycle. -/
lemma IsRelCycle.of_isRelNull_sub {c d : TwistedChains X R (n + 1)} (hc : IsRelCycle B K c)
    (h : IsRelNull B K (c - d)) : IsRelCycle B K d := by
  obtain ⟨w, hw⟩ := h
  have := chainBoundary_mem_awayChains hw
  rw [map_sub, map_sub, EdgeTwist.boundary_boundary, sub_zero] at this
  simpa [IsRelCycle] using sub_mem hc this

/-- Cycles differing from a local generator by null chains are local generators. -/
lemma IsLocalGenerator.of_isRelNull_sub {x : X} {g g' : TwistedChains X R (n + 1)}
    (hg : IsLocalGenerator B x g) (h : IsRelNull B {x} (g - g')) : IsLocalGenerator B x g' where
  isRelCycle := hg.isRelCycle.of_isRelNull_sub h
  exists_smul z hz := (hg.exists_smul z hz).imp fun a ha ↦ by
    simpa [smul_sub] using ha.add (h.smul a)
  eq_zero a ha := hg.eq_zero a (by simpa [smul_sub] using (h.smul a).add ha)

/-- A chain map sends chains away from a set to chains away from one. -/
lemma pushTwisted_mem_awayChains (f : C(X, Y)) {B' L : Set Y} (hB : MapsTo f B B')
    (hK : MapsTo f Kᶜ Lᶜ) {c : TwistedChains X R k} (hc : c ∈ awayChains R B K k) :
    pushTwisted R f k c ∈ awayChains R B' L k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add]
  exact Submodule.add_mem_sup (pushTwisted_mem_within f hK ha) (pushTwisted_mem_within f hB hb)

/-- Induced maps commute with the untwisted boundary. -/
lemma chainBoundary_pushTwisted (f : C(X, Y)) (c : TwistedChains X R (n + 1)) :
    pushTwisted R f n (chainBoundary X R n c) =
      chainBoundary Y R n (pushTwisted R f (n + 1) c) :=
  (EdgeTwist.trivial Y R).boundary_pushTwisted f c

lemma IsRelCycle.pushTwisted (f : C(X, Y)) {B' L : Set Y} (hB : MapsTo f B B')
    (hK : MapsTo f Kᶜ Lᶜ) {c : TwistedChains X R (n + 1)} (hc : IsRelCycle B K c) :
    IsRelCycle B' L (pushTwisted R f (n + 1) c) := by
  rw [IsRelCycle, ← chainBoundary_pushTwisted]
  exact pushTwisted_mem_awayChains f hB hK hc

lemma IsRelNull.pushTwisted (f : C(X, Y)) {B' L : Set Y} (hB : MapsTo f B B')
    (hK : MapsTo f Kᶜ Lᶜ) {c : TwistedChains X R n} (hc : IsRelNull B K c) :
    IsRelNull B' L (pushTwisted R f n c) := by
  obtain ⟨w, hw⟩ := hc
  refine ⟨Canon.pushTwisted R f (n + 1) w, ?_⟩
  rw [← chainBoundary_pushTwisted, ← map_sub]
  exact pushTwisted_mem_awayChains f hB hK hw

/-- The chains away from a set are the small chains of a family of two sets. -/
lemma awayChains_eq_small :
    awayChains R B K k = twistedSmall R (fun b : Bool ↦ cond b Kᶜ B) k := by
  simp only [awayChains, twistedWithin, twistedSmall, ← supported_union]
  congr 1
  ext σ
  simp [or_comm]

/-- Subdivision keeps chains away from a set. -/
lemma subdivide_mem_awayChains (r : ℕ) {c : TwistedChains X R k}
    (hc : c ∈ awayChains R B K k) :
    ((EdgeTwist.trivial X R).subdivide k ^ r) c ∈ awayChains R B K k := by
  induction r with
  | zero => simpa using hc
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, awayChains_eq_small] at *
    exact (EdgeTwist.trivial X R).subdivide_mem_small ih

/-- The subdivision homotopy keeps chains away from a set. -/
lemma iterateHomotopy_mem_awayChains (r : ℕ) {c : TwistedChains X R k}
    (hc : c ∈ awayChains R B K k) :
    (EdgeTwist.trivial X R).iterateHomotopy k r c ∈ awayChains R B K (k + 1) := by
  rw [awayChains_eq_small] at hc ⊢
  exact (EdgeTwist.trivial X R).iterateHomotopy_mem_small r hc

/-- Subdivision and its homotopy keep chains within a set. -/
lemma subdivide_mem_within {A : Set X} (r : ℕ) {c : TwistedChains X R k}
    (hc : c ∈ twistedWithin R A k) :
    ((EdgeTwist.trivial X R).subdivide k ^ r) c ∈ twistedWithin R A k ∧
      (EdgeTwist.trivial X R).iterateHomotopy k r c ∈ twistedWithin R A (k + 1) := by
  have h : ∀ m, twistedWithin R A m = twistedSmall R (fun _ : Unit ↦ A) m := fun m ↦ by
    simp [twistedWithin, twistedSmall]
  rw [h] at hc
  rw [h, h]
  refine ⟨?_, (EdgeTwist.trivial X R).iterateHomotopy_mem_small r hc⟩
  induction r with
  | zero => simpa using hc
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (EdgeTwist.trivial X R).subdivide_mem_small ih

section Embedding

variable (j : C(Y, X)) (hj : IsOpenEmbedding j)
include hj

/-- A chain that lands away from the image of a set comes from one away from it. -/
lemma mem_awayChains_of_pushTwisted {K : Set Y} {c₀ : TwistedChains Y R k}
    (h : pushTwisted R j k c₀ ∈ awayChains R B (j '' K) k) :
    c₀ ∈ awayChains R (j ⁻¹' B) K k := by
  classical
  have hinj : Function.Injective fun σ : SingularSimplex Y k ↦ j.comp σ := fun σ τ h ↦
    ContinuousMap.ext fun t ↦ hj.injective (DFunLike.congr_fun h t)
  simp only [awayChains_eq_small, twistedSmall, mem_supported, pushTwisted, lmapDomain_apply,
    mapDomain_support_of_injective hinj, Finset.coe_image, image_subset_iff] at h ⊢
  intro σ hσ
  obtain ⟨(_ | _), hb⟩ := h hσ
  · exact ⟨false, fun y ⟨t, ht⟩ ↦ ht ▸ hb ⟨t, rfl⟩⟩
  · exact ⟨true, fun y ⟨t, ht⟩ hy ↦ hb ⟨t, rfl⟩ ⟨y, hy, ht ▸ rfl⟩⟩

/-- Excision: a cycle on a closed set inside an open embedded piece comes from the piece, up to a
null cycle. -/
theorem exists_pushTwisted_isRelNull_sub {K : Set Y} (hK : IsClosed (j '' K))
    {c : TwistedChains X R (n + 1)} (hc : IsRelCycle B (j '' K) c) :
    ∃ c₀, IsRelCycle (j ⁻¹' B) K c₀ ∧ IsRelNull B (j '' K) (c - pushTwisted R j (n + 1) c₀) := by
  obtain ⟨r, hr⟩ := ((EdgeTwist.trivial X R).eventually_iterate_subdivide_mem
    (U := fun b : Bool ↦ cond b (range j) (j '' K)ᶜ)
    (fun b ↦ by cases b <;> simp [hj.isOpen_range, hK.isOpen_compl])
    (fun x ↦ by
      by_cases hx : x ∈ j '' K
      · exact ⟨true, image_subset_range j K hx⟩
      · exact ⟨false, hx⟩) c).exists
  have hr' : ((EdgeTwist.trivial X R).subdivide (n + 1) ^ r) c ∈
      twistedWithin R (range j) (n + 1) ⊔ twistedWithin R (j '' K)ᶜ (n + 1) := by
    simp only [twistedWithin, ← supported_union]
    refine supported_mono ?_ hr
    rintro σ ⟨(_ | _), hb⟩
    · exact Or.inr hb
    · exact Or.inl hb
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hr'
  obtain ⟨c₀, rfl⟩ := exists_pushTwisted_eq_of_range hj.isEmbedding ha
  have hnull : IsRelNull B (j '' K) (c - pushTwisted R j (n + 1) c₀) := by
    refine ⟨(EdgeTwist.trivial X R).iterateHomotopy (n + 1) r c, ?_⟩
    have h := (EdgeTwist.trivial X R).boundary_iterateHomotopy r c
    rw [← eq_sub_iff_add_eq] at h
    rw [show chainBoundary X R (n + 1) _ = _ from h, ← hab]
    have := add_mem (Submodule.mem_sup_left (T := twistedWithin R B (n + 1)) hb)
      (iterateHomotopy_mem_awayChains r hc)
    simp only [chainBoundary] at this ⊢
    convert this using 1 <;> first | rfl | abel
  refine ⟨c₀, ?_, hnull⟩
  refine mem_awayChains_of_pushTwisted j hj ?_
  rw [chainBoundary_pushTwisted]
  exact hc.of_isRelNull_sub hnull

/-- Excision: a cycle of an open embedded piece that is null in the space is null in the piece. -/
theorem isRelNull_of_pushTwisted {K : Set Y} (hK : IsClosed (j '' K))
    {c₀ : TwistedChains Y R (n + 1)} (hc₀ : IsRelCycle (j ⁻¹' B) K c₀)
    (h : IsRelNull B (j '' K) (pushTwisted R j (n + 1) c₀)) : IsRelNull (j ⁻¹' B) K c₀ := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨r, hr⟩ := ((EdgeTwist.trivial X R).eventually_iterate_subdivide_mem
    (U := fun b : Bool ↦ cond b (range j) (j '' K)ᶜ)
    (fun b ↦ by cases b <;> simp [hj.isOpen_range, hK.isOpen_compl])
    (fun x ↦ by
      by_cases hx : x ∈ j '' K
      · exact ⟨true, image_subset_range j K hx⟩
      · exact ⟨false, hx⟩) w).exists
  have hr' : ((EdgeTwist.trivial X R).subdivide (n + 2) ^ r) w ∈
      twistedWithin R (range j) (n + 2) ⊔ twistedWithin R (j '' K)ᶜ (n + 2) := by
    simp only [twistedWithin, ← supported_union]
    refine supported_mono ?_ hr
    rintro σ ⟨(_ | _), hb⟩
    · exact Or.inr hb
    · exact Or.inl hb
  obtain ⟨w₁, hw₁, w₂, hw₂, hw₁₂⟩ := Submodule.mem_sup.1 hr'
  set c := pushTwisted R j (n + 1) c₀ with hc
  have hcj : c ∈ twistedWithin R (range j) (n + 1) := pushTwisted_mem_within j (A := univ)
    (fun y _ ↦ mem_range_self y) (by rw [twistedWithin_univ]; trivial)
  have hBK : MapsTo j (j ⁻¹' B) B ∧ MapsTo j Kᶜ (j '' K)ᶜ :=
    ⟨fun _ h ↦ h, fun y hy ⟨z, hz, hzy⟩ ↦ hy (hj.injective hzy ▸ hz)⟩
  have hcyc : IsRelCycle B (j '' K) c := hc₀.pushTwisted j hBK.1 hBK.2
  obtain ⟨v, hv⟩ := exists_pushTwisted_eq_of_range hj.isEmbedding
    (add_mem (subdivide_mem_within r hcj).2 hw₁)
  refine ⟨v, mem_awayChains_of_pushTwisted j hj ?_⟩
  rw [map_sub, chainBoundary_pushTwisted, hv, ← hc, map_add]
  have h := (EdgeTwist.trivial X R).boundary_iterateHomotopy r c
  rw [← eq_sub_iff_add_eq] at h
  rw [show chainBoundary X R (n + 1) ((EdgeTwist.trivial X R).iterateHomotopy (n + 1) r c) = _
    from h]
  have hsd : ((EdgeTwist.trivial X R).subdivide (n + 1) ^ r) (c - chainBoundary X R (n + 1) w) =
      ((EdgeTwist.trivial X R).subdivide (n + 1) ^ r) c - chainBoundary X R (n + 1) w₁ -
        chainBoundary X R (n + 1) w₂ := by
    rw [map_sub,
      show ((EdgeTwist.trivial X R).subdivide (n + 1) ^ r) (chainBoundary X R (n + 1) w) =
      chainBoundary X R (n + 1) (((EdgeTwist.trivial X R).subdivide (n + 2) ^ r) w) from
        ((EdgeTwist.trivial X R).boundary_iterate_subdivide r w).symm, ← hw₁₂, map_add, sub_sub]
  have := add_mem (add_mem (iterateHomotopy_mem_awayChains r hcyc)
    (subdivide_mem_awayChains r hw))
    (chainBoundary_mem_awayChains (Submodule.mem_sup_left (T := twistedWithin R B (n + 2)) hw₂))
  rw [hsd] at this
  simp only [chainBoundary] at this ⊢
  convert this using 1; first | rfl | abel

/-- Local generators at the points of an embedded open piece are those of the piece. -/
theorem isLocalGenerator_pushTwisted_iff [T1Space X] {y : Y} {g : TwistedChains Y R (n + 1)}
    (hg : IsRelCycle (j ⁻¹' B) {y} g) :
    IsLocalGenerator B (j y) (pushTwisted R j (n + 1) g) ↔ IsLocalGenerator (j ⁻¹' B) y g := by
  have hcl : IsClosed (j '' {y}) := by rw [image_singleton]; exact isClosed_singleton
  have hmap : MapsTo j ({y}ᶜ : Set Y) (j '' {y})ᶜ :=
    fun z hz ⟨z', hz', h⟩ ↦ hz (hj.injective h ▸ hz')
  have hfwd : ∀ {z}, IsRelNull (j ⁻¹' B) {y} z →
      IsRelNull B {j y} (pushTwisted R j (n + 1) z) := fun hz ↦ by
    rw [← image_singleton]; exact hz.pushTwisted j (fun _ h ↦ h) hmap
  constructor
  · intro h
    refine ⟨hg, fun z hz ↦ ?_, fun a ha ↦ h.eq_zero a (by simpa using hfwd ha)⟩
    have hz' : IsRelCycle B (j '' {y}) (pushTwisted R j (n + 1) z) :=
      hz.pushTwisted j (fun _ h ↦ h) hmap
    obtain ⟨a, ha⟩ := h.exists_smul _ (by rwa [← image_singleton])
    refine ⟨a, isRelNull_of_pushTwisted j hj hcl ?_ ?_⟩
    · rw [IsRelCycle, map_sub, map_smul]
      exact sub_mem hz (Submodule.smul_mem _ _ hg)
    · rwa [image_singleton, map_sub, map_smul]
  · intro h
    refine ⟨?_, fun z hz ↦ ?_, fun a ha ↦ h.eq_zero a (isRelNull_of_pushTwisted j hj hcl ?_ ?_)⟩
    · rw [← image_singleton]; exact hg.pushTwisted j (fun _ h ↦ h) hmap
    · obtain ⟨z₀, hz₀, hzz⟩ := exists_pushTwisted_isRelNull_sub j hj hcl
        (by rwa [image_singleton] : IsRelCycle B (j '' {y}) z)
      rw [image_singleton] at hzz
      obtain ⟨a, ha⟩ := h.exists_smul z₀ hz₀
      refine ⟨a, ?_⟩
      have := hzz.add (hfwd ha)
      rwa [map_sub, map_smul, sub_add_sub_cancel] at this
    · rw [IsRelCycle, map_smul]
      exact Submodule.smul_mem _ _ hg
    · rwa [image_singleton, map_smul]

end Embedding

end Canon
