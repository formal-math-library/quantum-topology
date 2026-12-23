import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityIso
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.HalfSpaceLocal
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Convex

/-!
# Twisted classes at a point inside a piece with a potential

A potential on a piece turns its twisted chains into untwisted ones, and by excision the twisted
classes at a point of the piece are those of the piece. So where the untwisted classes of the
ambient space vanish outside one degree and have a generator in it, so do the twisted ones, with
the weighted generator.

## Main results

* `Canon.EdgeTwist.exists_sub_boundary_mem_awayChains`
* `Canon.EdgeTwist.exists_sub_smul_sub_boundary_mem_awayChains`
* `Canon.EdgeTwist.eq_zero_of_smul_sub_boundary_mem_awayChains`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {B K : Set X} {n k : ℕ}

/-- Each simplex times the weight at its first vertex. -/
def weightChains (w : X → Rˣ) (k : ℕ) : TwistedChains X R k →ₗ[R] TwistedChains X R k :=
  linearCombination R fun σ ↦ (w (σ (simplexVertex 0)) : R) • single σ 1

lemma weightChains_single (w : X → Rˣ) (σ : SingularSimplex X k) (a : R) :
    weightChains w k (single σ a) = single σ (a * w (σ (simplexVertex 0))) := by
  simp [weightChains]

lemma weightChains_weightChains (w w' : X → Rˣ) (c : TwistedChains X R k) :
    weightChains w k (weightChains w' k c) = weightChains (w * w') k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a => simp [weightChains_single, mul_comm, mul_left_comm]

lemma weightChains_one (c : TwistedChains X R k) : weightChains (1 : X → Rˣ) k c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a => simp [weightChains_single]

lemma weightChains_inv (w : X → Rˣ) (c : TwistedChains X R k) :
    weightChains w⁻¹ k (weightChains w k c) = c := by
  rw [weightChains_weightChains, inv_mul_cancel, weightChains_one]

lemma weightChains_inv' (w : X → Rˣ) (c : TwistedChains X R k) :
    weightChains w k (weightChains w⁻¹ k c) = c := by
  rw [weightChains_weightChains, mul_inv_cancel, weightChains_one]

lemma weightChains_mem_awayChains (w : X → Rˣ) {c : TwistedChains X R k}
    (hc : c ∈ awayChains R B K k) : weightChains w k c ∈ awayChains R B K k := by
  rw [← sum_single c, Finsupp.sum, map_sum]
  refine sum_mem fun σ hσ ↦ ?_
  rw [weightChains_single]
  rw [awayChains_eq_small] at hc ⊢
  exact single_mem_supported R _ (hc hσ)

/-- A potential untwists the boundary. -/
lemma EdgeTwist.IsPotential.chainBoundary_weightChains {θ : EdgeTwist X R} {w : X → Rˣ}
    (hw : θ.IsPotential univ w) (c : TwistedChains X R (k + 1)) :
    chainBoundary X R k (weightChains w (k + 1) c) = weightChains w k (θ.boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, weightChains_single, one_mul]
    congr 1
    rw [← smul_single_one σ (w (σ (simplexVertex 0)) : R), map_smul]
    simp only [EdgeTwist.boundary, linearCombination_single, one_smul, map_sum, map_smul,
      weightChains_single, Finset.smul_sum, one_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_single_one (σ.face i) (w ((σ.face i) (simplexVertex 0)) : R), smul_smul, smul_smul,
      show (σ.face i) (simplexVertex 0) = σ (simplexVertex (i.succAbove 0)) from
        congrArg σ (stdSimplex.map_vertex _ _),
      hw.height_eq (subset_univ _), trivial_height, Units.val_one, mul_one,
      mul_assoc ((-1 : R) ^ (i : ℕ)), ← Units.val_mul, div_mul_cancel, mul_comm]

namespace EdgeTwist

variable (θ : EdgeTwist X R)

/-- The twisted boundary keeps chains away from a set. -/
lemma boundary_mem_awayChains {c : TwistedChains X R (k + 1)}
    (hc : c ∈ awayChains R B K (k + 1)) : θ.boundary k c ∈ awayChains R B K k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add]
  exact Submodule.add_mem_sup (θ.boundary_mem_within ha) (θ.boundary_mem_within hb)

/-- Twisted subdivision keeps chains away from a set. -/
lemma subdivide_pow_mem_awayChains (r : ℕ) {c : TwistedChains X R k}
    (hc : c ∈ awayChains R B K k) : (θ.subdivide k ^ r) c ∈ awayChains R B K k := by
  induction r with
  | zero => simpa using hc
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, awayChains_eq_small] at *
    exact θ.subdivide_mem_small ih

end EdgeTwist

/-- A chain inside a piece, or away from a set, is a chain of the piece up to chains away from
the set. -/
lemma exists_pushTwisted_sub_mem_awayChains {V : Set X} {c : TwistedChains X R k}
    (hc : c ∈ twistedWithin R V k ⊔ twistedWithin R Kᶜ k) :
    ∃ d, c - pushTwisted R (subtypeInclusion V) k d ∈ awayChains R B K k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
  obtain ⟨d, rfl⟩ := exists_pushTwisted_eq ha
  exact ⟨d, by rw [add_sub_cancel_left]; exact Submodule.mem_sup_left hb⟩

namespace EdgeTwist

variable {θ : EdgeTwist X R} {V : Set X} {x : X} {w : V → Rˣ}
  (hw : (θ.comap (subtypeInclusion V)).IsPotential univ w) (hV : IsOpen V) (hxV : x ∈ V)
include hV hxV

/-- A late subdivision of a chain lies in the piece up to simplices missing the point. -/
lemma eventually_subdivide_mem_piece [T1Space X] (c : TwistedChains X R k) :
    ∀ᶠ r in atTop,
      (θ.subdivide k ^ r) c ∈ twistedWithin R V k ⊔ twistedWithin R {x}ᶜ k := by
  filter_upwards [θ.eventually_iterate_subdivide_mem (U := fun b : Bool ↦ cond b V {x}ᶜ)
    (fun b ↦ by cases b <;> simp [hV]) (fun y ↦ by
      by_cases hy : y = x
      · exact ⟨true, hy ▸ hxV⟩
      · exact ⟨false, hy⟩) c] with r hr
  simp only [twistedWithin, ← supported_union]
  refine supported_mono ?_ hr
  rintro σ ⟨(_ | _), hb⟩
  exacts [Or.inr hb, Or.inl hb]

omit hV in
include hw in
/-- A weighted null chain of the piece is null for the twist in the space. -/
lemma exists_of_isRelNull_weightChains {d : TwistedChains V R k}
    (h : IsRelNull (Subtype.val ⁻¹' B) {⟨x, hxV⟩} (weightChains w k d)) :
    ∃ y, pushTwisted R (subtypeInclusion V) k d - θ.boundary k y ∈ awayChains R B {x} k := by
  obtain ⟨Y, hY⟩ := h
  refine ⟨pushTwisted R (subtypeInclusion V) (k + 1) (weightChains w⁻¹ (k + 1) Y), ?_⟩
  have hb : chainBoundary V R k Y =
      weightChains w k ((θ.comap (subtypeInclusion V)).boundary k
        (weightChains w⁻¹ (k + 1) Y)) := by
    rw [← hw.chainBoundary_weightChains, weightChains_inv']
  have h' := weightChains_mem_awayChains w⁻¹ hY
  rw [hb, map_sub, weightChains_inv, weightChains_inv] at h'
  rw [← boundary_pushTwisted, ← map_sub]
  exact pushTwisted_mem_awayChains _ (fun _ hz ↦ hz)
    (fun z hz e ↦ hz (Subtype.ext (mem_singleton_iff.1 e))) h'

include hw in
/-- A twisted cycle at the point is that of a cycle of the piece, up to null ones. -/
lemma exists_cycle_piece [T1Space X] (c : TwistedChains X R (k + 1))
    (hc : θ.boundary k c ∈ awayChains R B {x} k) :
    ∃ d y, IsRelCycle (Subtype.val ⁻¹' B) {⟨x, hxV⟩} (weightChains w (k + 1) d) ∧
      c - pushTwisted R (subtypeInclusion V) (k + 1) d - θ.boundary (k + 1) y ∈
        awayChains R B {x} (k + 1) := by
  obtain ⟨r, hr⟩ := (eventually_subdivide_mem_piece (θ := θ) hV hxV c).exists
  obtain ⟨d, hd⟩ := exists_pushTwisted_sub_mem_awayChains (B := B) hr
  refine ⟨d, θ.iterateHomotopy (k + 1) r c, ?_, ?_⟩
  · rw [IsRelCycle, hw.chainBoundary_weightChains]
    refine weightChains_mem_awayChains w (mem_awayChains_of_pushTwisted (subtypeInclusion V)
      hV.isOpenEmbedding_subtypeVal ?_)
    rw [image_singleton, show subtypeInclusion V ⟨x, hxV⟩ = x from rfl, boundary_pushTwisted]
    have h := θ.boundary_mem_awayChains hd
    rw [map_sub, θ.boundary_iterate_subdivide] at h
    simpa using sub_mem (θ.subdivide_pow_mem_awayChains r hc) h
  · have hT : θ.iterateHomotopy k r (θ.boundary k c) ∈ awayChains R B {x} (k + 1) := by
      rw [awayChains_eq_small] at hc ⊢
      exact θ.iterateHomotopy_mem_small r hc
    have h := θ.boundary_iterateHomotopy r c
    rw [← eq_sub_iff_add_eq] at h
    rw [h]
    convert add_mem hd hT using 1
    abel

include hw in
/-- Outside the dimension twisted classes at the point vanish. -/
theorem exists_sub_boundary_mem_awayChains [T1Space X]
    (hne : IsRelAcyclicAbove R (Subtype.val ⁻¹' B) {(⟨x, hxV⟩ : V)} k)
    {c : TwistedChains X R (k + 1)} (hc : θ.boundary k c ∈ awayChains R B {x} k) :
    ∃ y, c - θ.boundary (k + 1) y ∈ awayChains R B {x} (k + 1) := by
  obtain ⟨d, y, hd, hy⟩ := exists_cycle_piece hw hV hxV c hc
  obtain ⟨y', hy'⟩ := exists_of_isRelNull_weightChains hw hxV (hne _ hd)
  refine ⟨y + y', ?_⟩
  convert add_mem hy hy' using 1
  rw [map_add]
  abel

omit hV in
include hw in
/-- In degree zero every twisted chain is null at the point. -/
theorem exists_sub_boundary_mem_awayChains_zero [T1Space X]
    (hzero : ∀ d : TwistedChains V R 0, IsRelNull (Subtype.val ⁻¹' B) {⟨x, hxV⟩} d)
    (c : TwistedChains X R 0) : ∃ y, c - θ.boundary 0 y ∈ awayChains R B {x} 0 := by
  classical
  rw [← sum_single c]
  refine Finset.sum_induction _ (fun c ↦ ∃ y, c - θ.boundary 0 y ∈ awayChains R B {x} 0)
    (fun a b ⟨y, hy⟩ ⟨y', hy'⟩ ↦ ⟨y + y', by
      convert add_mem hy hy' using 1
      rw [map_add]
      abel⟩) ⟨0, by simp⟩ fun σ _ ↦ ?_
  by_cases hσ : range σ ⊆ V
  · obtain ⟨d, hd⟩ := exists_pushTwisted_eq (A := V)
      (single_mem_supported R (c σ) hσ : single σ (c σ) ∈ twistedWithin R V 0)
    rw [← hd]
    exact exists_of_isRelNull_weightChains hw hxV (hzero _)
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    refine Submodule.mem_sup_left (single_mem_supported R _ ?_)
    rintro _ ⟨t, rfl⟩ h
    exact hσ (by
      rintro _ ⟨t', rfl⟩
      rw [Subsingleton.elim t' t, mem_singleton_iff.1 h]
      exact hxV)

include hw in
/-- In the dimension twisted classes at the point are the multiples of the weighted generator. -/
theorem exists_sub_smul_sub_boundary_mem_awayChains [T1Space X]
    {g : TwistedChains V R (n + 1)}
    (hg : IsLocalGenerator (Subtype.val ⁻¹' B) (⟨x, hxV⟩ : V) g)
    {p : TwistedChains X R (n + 1)}
    (hp : p - pushTwisted R (subtypeInclusion V) (n + 1) (weightChains w⁻¹ (n + 1) g) ∈
      awayChains R B {x} (n + 1))
    {c : TwistedChains X R (n + 1)} (hc : θ.boundary n c ∈ awayChains R B {x} n) :
    ∃ (b : R) (y : _), c - b • p - θ.boundary (n + 1) y ∈ awayChains R B {x} (n + 1) := by
  obtain ⟨d, y, hd, hy⟩ := exists_cycle_piece hw hV hxV c hc
  obtain ⟨b, hb⟩ := hg.exists_smul _ hd
  rw [← weightChains_inv' w g, ← map_smul, ← map_sub] at hb
  obtain ⟨y', hy'⟩ := exists_of_isRelNull_weightChains hw hxV hb
  refine ⟨b, y + y', ?_⟩
  convert sub_mem (add_mem hy hy') (Submodule.smul_mem _ b hp) using 1
  rw [map_add, map_sub, map_smul, smul_sub]
  abel

include hw in
/-- The multiples of the weighted generator that are null at the point vanish. -/
theorem eq_zero_of_smul_sub_boundary_mem_awayChains [T1Space X]
    {g : TwistedChains V R (n + 1)}
    (hg : IsLocalGenerator (Subtype.val ⁻¹' B) (⟨x, hxV⟩ : V) g)
    {p : TwistedChains X R (n + 1)}
    (hp : p - pushTwisted R (subtypeInclusion V) (n + 1) (weightChains w⁻¹ (n + 1) g) ∈
      awayChains R B {x} (n + 1))
    {a : R} {y : TwistedChains X R (n + 2)}
    (h : a • p - θ.boundary (n + 1) y ∈ awayChains R B {x} (n + 1)) : a = 0 := by
  set p₀ := pushTwisted R (subtypeInclusion V) (n + 1) (weightChains w⁻¹ (n + 1) g) with hp₀
  have hy : a • p₀ - θ.boundary (n + 1) y ∈ awayChains R B {x} (n + 1) := by
    convert sub_mem h (Submodule.smul_mem _ a hp) using 1
    rw [smul_sub]
    abel
  have hdp₀ : θ.boundary n p₀ ∈ awayChains R B {x} n := by
    rw [hp₀, ← boundary_pushTwisted]
    refine pushTwisted_mem_awayChains (K := {(⟨x, hxV⟩ : V)}) _ (fun _ hz ↦ hz)
      (fun z hz e ↦ hz (mem_singleton_iff.2 (Subtype.ext (mem_singleton_iff.1 e)))) ?_
    have hcy := weightChains_mem_awayChains w⁻¹
      (show chainBoundary V R n g ∈ awayChains R (Subtype.val ⁻¹' B) {(⟨x, hxV⟩ : V)} n from
        hg.isRelCycle)
    rwa [← weightChains_inv' w g, hw.chainBoundary_weightChains, weightChains_inv] at hcy
  obtain ⟨r, hr₀⟩ := (eventually_subdivide_mem_piece (θ := θ) hV hxV y).exists
  obtain ⟨s, hs⟩ : ∃ s, (θ.subdivide (n + 2) ^ r) y +
      a • θ.iterateHomotopy (n + 1) r p₀ - pushTwisted R (subtypeInclusion V) (n + 2) s ∈
        awayChains R B {x} (n + 2) := by
    refine exists_pushTwisted_sub_mem_awayChains (add_mem hr₀ (Submodule.smul_mem _ _ ?_))
    refine Submodule.mem_sup_left ?_
    have hV' : ∀ l, twistedSmall R (fun _ : Unit ↦ V) l = twistedWithin R V l := fun l ↦
      twistedSmall_const l
    rw [← hV']
    refine θ.iterateHomotopy_mem_small r ?_
    rw [hV']
    exact pushTwisted_mem_within _ (A := univ) (fun z _ ↦ z.2) (by rw [twistedWithin_univ]; trivial)
  refine hg.eq_zero a ⟨weightChains w (n + 2) s, ?_⟩
  rw [hw.chainBoundary_weightChains, ← weightChains_inv' w g, ← map_smul, ← map_sub]
  refine weightChains_mem_awayChains w (mem_awayChains_of_pushTwisted (subtypeInclusion V)
    hV.isOpenEmbedding_subtypeVal ?_)
  rw [image_singleton, show subtypeInclusion V ⟨x, hxV⟩ = x from rfl, map_sub, map_smul,
    ← hp₀, boundary_pushTwisted]
  have h1 := θ.boundary_mem_awayChains hs
  have h2 := θ.subdivide_pow_mem_awayChains r hy
  have hT : θ.iterateHomotopy n r (θ.boundary n p₀) ∈ awayChains R B {x} (n + 1) := by
    rw [awayChains_eq_small] at hdp₀ ⊢
    exact θ.iterateHomotopy_mem_small r hdp₀
  have h3 := θ.boundary_iterateHomotopy r p₀
  rw [← eq_sub_iff_add_eq] at h3
  rw [map_sub, map_add, map_smul, h3, θ.boundary_iterate_subdivide] at h1
  rw [map_sub, map_smul] at h2
  convert add_mem (add_mem h1 h2) (Submodule.smul_mem _ a hT) using 1
  simp only [smul_sub]
  abel

end EdgeTwist

end Canon
