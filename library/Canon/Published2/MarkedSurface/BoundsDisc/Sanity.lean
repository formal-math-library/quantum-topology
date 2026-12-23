import Canon.Published2.MarkedSurface.BoundsDisc
import Canon.Skein.SimpleMulticurveClass
import Canon.Skein.HomotopicMulticurves.Sanity
import Canon.Surface.PeripheralAround.Sanity

/-!
# Tests for `Published2.MarkedSurface.BoundsDisc`

* `boundsDisc_sphere_iff`: in the plane a round circle bounds a disc with `k` marked points exactly
  when `k` marked points are at distance less than the radius from the centre.
* `boundsDisc_empty_iff`, `boundsDisc_zero_iff`, `boundsDisc_one_iff`: comparison with the curves
  which bound a disc and with the peripheral loops.
* `isUnknot_iff`, `isContractibleArc_iff`: the contractible curves of a multicurve.
* On the sphere a curve can bound discs with different numbers of marked points; a meridian of the
  torus bounds no disc.
* `isTrivialOrPunctureLoop_sphere_iff`: the trivial loops and the puncture loops among the round
  circles of the plane.
-/

namespace Published2.MarkedSurface.BoundsDiscSanity

open Metric Set Topology
open Surface (BoundsDisk IsPeripheralLoopAround isPeripheralLoopAround_iff)
open Surface.PeripheralAroundSanity (isPeripheralLoopAround_of_subset
  isPeripheralLoopAround_twice_punctured_sphere)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {M C : Set X} {k : ℕ}

/-! ### Comparison with the discs and the peripheral loops of a punctured surface -/

omit [TopologicalSpace X] in
/-- The closed disc is its interior and its boundary circle. -/
theorem range_eq_union (f : closedBall (0 : ℂ) 1 → X) :
    range f = f '' {z | ‖(z : ℂ)‖ < 1} ∪ f '' {z | ‖(z : ℂ)‖ = 1} := by
  rw [← image_union, ← image_univ]
  congr 1
  ext z
  simpa [le_iff_lt_or_eq] using mem_closedBall_zero_iff.1 z.2

omit [TopologicalSpace X] in
/-- If `C` contains no marked point, the marked points of a disc with boundary `C` are those in its
interior. -/
theorem inter_image_eq (h : Disjoint C M) {f : closedBall (0 : ℂ) 1 → X}
    (hC : f '' {z | ‖(z : ℂ)‖ = 1} = C) : M ∩ f '' {z | ‖(z : ℂ)‖ < 1} = range f ∩ M := by
  rw [range_eq_union, hC, union_inter_distrib_right, h.inter_eq, union_empty, inter_comm]

/-- **No marked points.** Without marked points the curves which bound a disc with `0` marked points
are the curves which bound a disc. -/
theorem boundsDisc_empty_iff : BoundsDisc ∅ 0 C ↔ BoundsDisk C := by
  simp [BoundsDisc, BoundsDisk]

/-- **Trivial loops.** A curve without marked points bounds a disc with `0` marked points exactly
when it bounds a disc in the punctured surface, the complement of the marked points. -/
theorem boundsDisc_zero_iff (h : Disjoint C M) :
    BoundsDisc M 0 C ↔ BoundsDisk ((↑) ⁻¹' C : Set ↥Mᶜ) := by
  constructor
  · rintro ⟨f, hf, hC, hM⟩
    rw [inter_image_eq h hC, Nat.cast_zero, encard_eq_zero] at hM
    refine ⟨fun z => ⟨f z, fun hz => (hM.subset ⟨mem_range_self z, hz⟩).elim⟩,
      hf.codRestrict Mᶜ _, ?_⟩
    ext ⟨x, hx⟩
    simp [← hC]
  · rintro ⟨f, hf, hC⟩
    have hC' : (fun z => (f z : X)) '' {z | ‖(z : ℂ)‖ = 1} = C := by
      rw [← image_image (fun x : ↥Mᶜ => (x : X)), hC, Subtype.image_preimage_coe,
        inter_eq_right.2 h.subset_compl_right]
    refine ⟨fun z => (f z : X), IsEmbedding.subtypeVal.comp hf, hC', ?_⟩
    rw [inter_image_eq h hC', Nat.cast_zero, encard_eq_zero, eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    exact (f z).2 hz

/-- **Puncture loops.** A curve without marked points bounds a disc with one marked point exactly
when it is a loop around some marked point. -/
theorem boundsDisc_one_iff (h : Disjoint C M) :
    BoundsDisc M 1 C ↔ ∃ v, IsPeripheralLoopAround M v C := by
  simp only [isPeripheralLoopAround_iff]
  constructor
  · rintro ⟨f, hf, hC, hM⟩
    rw [inter_image_eq h hC, Nat.cast_one, encard_eq_one] at hM
    obtain ⟨v, hv⟩ := hM
    exact ⟨v, fun hvC => h.le_bot ⟨hvC, (hv.superset rfl).2⟩, f, hf, hC, hv⟩
  · rintro ⟨v, -, f, hf, hC, hv⟩
    exact ⟨f, hf, hC, by rw [inter_image_eq h hC, hv, encard_singleton, Nat.cast_one]⟩

/-- A curve which bounds a disc with some number of marked points bounds a disc. -/
theorem boundsDisk_of_boundsDisc (h : BoundsDisc M k C) : BoundsDisk C := by
  obtain ⟨f, hf, hC, -⟩ := h
  exact ⟨f, hf, hC⟩

/-- **Naturality.** A homeomorphism carries a curve which bounds a disc with `k` marked points to
such a curve, when the marked points are carried along. -/
theorem boundsDisc_image (e : X ≃ₜ Y) (h : BoundsDisc M k C) : BoundsDisc (e '' M) k (e '' C) := by
  obtain ⟨f, hf, rfl, hM⟩ := h
  refine ⟨e ∘ f, e.isEmbedding.comp hf, image_comp e f _, ?_⟩
  rw [image_comp, ← image_inter e.injective, e.injective.encard_image, hM]

/-! ### The contractible curves of a multicurve -/

section Multicurve

open Skein.HomotopicMulticurves Skein.HomotopicMulticurvesSanity
open scoped Manifold ContDiff

variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {M : Set S}

/-- **Unknots.** A loop of a multicurve is an unknot exactly when it does not cross itself and
bounds a disc with `0` marked points. -/
theorem isUnknot_iff (c : MarkedCurve I S M) : c.IsUnknot ↔
    c.loop = true ∧ InjOn c.toFun (Ico 0 1) ∧ BoundsDisc M 0 (range c.toFun) := by
  refine and_congr_right fun hl => and_congr_right fun _ => exists_congr fun f =>
    and_congr_right fun _ => and_congr_right fun hC => ?_
  have hd : Disjoint (range c.toFun) M := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩
    exact curve_notMem_marked c t (Or.inl hl)
  rw [inter_image_eq hd hC, Nat.cast_zero, encard_eq_zero, ← disjoint_iff_inter_eq_empty,
    Set.disjoint_left, forall_mem_range]

/-- **Contractible arcs.** An arc of a multicurve is contractible exactly when it does not cross
itself, has both ends at one marked point and bounds a disc with `0` marked points. -/
theorem isContractibleArc_iff (c : MarkedCurve I S M) : c.IsContractibleArc ↔
    c.loop = false ∧ InjOn c.toFun (Ioo 0 1) ∧ c.toFun 0 = c.toFun 1 ∧
      BoundsDisc M 0 (range c.toFun) := by
  refine and_congr_right fun hl => and_congr_right fun _ => and_congr_right fun h01 =>
    exists_congr fun f => and_congr_right fun hf => and_congr_right fun hC => ?_
  rw [Nat.cast_zero, encard_eq_zero, eq_empty_iff_forall_notMem]
  constructor
  · rintro h _ ⟨hx, z, hz, rfl⟩
    obtain ⟨w, hw, hw0⟩ := hC.superset (mem_range_self 0)
    rw [← hf.injective (hw0.trans (h z hx).symm)] at hz
    exact (ne_of_lt hz) hw
  · intro h z hz
    have hz1 : ‖(z : ℂ)‖ = 1 := (mem_closedBall_zero_iff.1 z.2).eq_of_not_lt fun hz' =>
      h _ ⟨hz, z, hz', rfl⟩
    obtain ⟨t, ht⟩ := hC.subset (mem_image_of_mem f hz1)
    rw [← ht] at hz ⊢
    rw [curve_eq_projIcc c hl] at hz ⊢
    set u := projIcc (0 : ℝ) 1 zero_le_one t
    rcases u.2.1.eq_or_lt with h0 | h0
    · rw [← h0]
    · rcases u.2.2.eq_or_lt with h1 | h1
      · rw [h1, h01]
      · exact absurd hz (curve_notMem_marked c _ (Or.inr ⟨h0, h1⟩))

end Multicurve

/-! ### Examples -/

/-- **Round circles in the plane.** The circle of radius `r` about `c` bounds a disc with `k` marked
points exactly when `k` marked points are in the open disc of radius `r` about `c`. -/
theorem boundsDisc_sphere_iff {M : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) :
    BoundsDisc M k (sphere c r) ↔ (M ∩ ball c r).encard = k := by
  have key : ∀ f : closedBall (0 : ℂ) 1 → ℂ, IsEmbedding f →
      f '' {z | ‖(z : ℂ)‖ = 1} = sphere c r → f '' {z | ‖(z : ℂ)‖ < 1} = ball c r := by
    intro f hf hC
    have h := Surface.Disc.range_eq_closedBall hf.continuous hf.injective hr hC
    have hd : Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) (sphere c r) := by
      rw [← hC, disjoint_image_iff hf.injective, Set.disjoint_left]
      exact fun z hz hz' => (ne_of_lt hz) hz'
    rw [range_eq_union, hC, ← ball_union_sphere (x := c)] at h
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · exact (h.subset (Or.inl hx)).resolve_right fun hx' => hd.le_bot ⟨hx, hx'⟩
    · exact (h.superset (Or.inl hx)).resolve_right fun hx' => sphere_disjoint_ball.le_bot ⟨hx', hx⟩
  constructor
  · rintro ⟨f, hf, hC, hM⟩
    rwa [key f hf hC] at hM
  · intro h
    obtain ⟨f, hf, hC⟩ := Surface.CurveSanity.boundsDisk_sphere c hr
    exact ⟨f, hf, hC, by rwa [key f hf hC]⟩

/-- **Two marked points inside, one outside.** In the plane with the marked points `0`, `2` and `5`
the circle of radius `3` about `0` bounds a disc with `2` marked points, and with no other
number. -/
theorem boundsDisc_two_iff : BoundsDisc ({0, 2, 5} : Set ℂ) k (sphere 0 3) ↔ k = 2 := by
  have h : ({0, 2, 5} : Set ℂ) ∩ ball 0 3 = {0, 2} := by
    ext z
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ball_zero_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hz⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · norm_num at hz
    · rintro (rfl | rfl) <;> norm_num
  rw [boundsDisc_sphere_iff (by norm_num), h, encard_pair (by norm_num)]
  norm_cast
  exact eq_comm

/-- **A marked point on the curve is not counted.** The unit circle through the marked point `1`
bounds a disc with `0` marked points, like an arc from this point to itself. -/
theorem boundsDisc_through_marked_point : BoundsDisc ({1} : Set ℂ) 0 (sphere 0 1) := by
  rw [boundsDisc_sphere_iff one_pos, Nat.cast_zero, encard_eq_zero]
  ext z
  simp only [mem_inter_iff, mem_singleton_iff, mem_ball_zero_iff, mem_empty_iff_false, iff_false]
  rintro ⟨rfl, hz⟩
  norm_num at hz

/-- **The sphere.** On the Riemann sphere with the one marked point `0` the unit circle bounds a
disc with one marked point, and it bounds a disc with none. -/
theorem boundsDisc_riemannSphere :
    BoundsDisc ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ)) 1 ((↑) '' sphere (0 : ℂ) 1) ∧
      BoundsDisc ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ)) 0 ((↑) '' sphere (0 : ℂ) 1) := by
  have hd : Disjoint ((↑) '' sphere (0 : ℂ) 1) ({((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ)) := by
    rw [disjoint_singleton_right]
    rintro ⟨z, hz, h⟩
    rw [OnePoint.coe_eq_coe] at h
    simp [h] at hz
  obtain ⟨h0, h1⟩ := isPeripheralLoopAround_twice_punctured_sphere
  refine ⟨(boundsDisc_one_iff hd).2 ⟨_, isPeripheralLoopAround_of_subset (by simp) rfl h0⟩, ?_⟩
  obtain ⟨-, f, hf, hC, hM⟩ := isPeripheralLoopAround_iff.1 h1
  refine ⟨f, hf, hC, ?_⟩
  rw [inter_image_eq hd hC, Nat.cast_zero, encard_eq_zero, eq_empty_iff_forall_notMem]
  rintro x ⟨hx, rfl⟩
  exact OnePoint.coe_ne_infty (0 : ℂ) (hM.subset ⟨hx, Or.inl rfl⟩)

/-- **The torus.** A meridian of the torus bounds no disc, whatever the marked points. -/
theorem not_boundsDisc_torus_meridian (M : Set (Circle × Circle)) (k : ℕ) :
    ¬ BoundsDisc M k {p : Circle × Circle | p.2 = 1} :=
  fun h => Surface.CurveSanity.not_boundsDisk_torus_meridian (boundsDisk_of_boundsDisc h)

/-! ### Trivial loops and puncture loops -/

/-- **The two kinds.** A curve is a trivial loop or a puncture loop exactly when it contains no
marked point and bounds a disc in the punctured surface or goes around one marked point. -/
theorem isTrivialOrPunctureLoop_iff : IsTrivialOrPunctureLoop M C ↔
    Disjoint C M ∧ (BoundsDisk ((↑) ⁻¹' C : Set ↥Mᶜ) ∨ ∃ v, IsPeripheralLoopAround M v C) := by
  unfold IsTrivialOrPunctureLoop
  refine and_congr_right fun h => ?_
  rw [boundsDisc_zero_iff h, boundsDisc_one_iff h]

/-- **Round circles in the plane.** The circle of radius `r` about `c` is a trivial loop or a
puncture loop exactly when it contains no marked point and there is at most one marked point
inside. -/
theorem isTrivialOrPunctureLoop_sphere_iff {M : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) :
    IsTrivialOrPunctureLoop M (sphere c r) ↔
      Disjoint (sphere c r) M ∧ (M ∩ ball c r).Subsingleton := by
  unfold IsTrivialOrPunctureLoop
  rw [boundsDisc_sphere_iff hr, boundsDisc_sphere_iff hr, ← encard_le_one_iff_subsingleton,
    encard_le_one_iff_eq, Nat.cast_zero, Nat.cast_one, encard_eq_zero, encard_eq_one]

/-- **Around two marked points.** In the plane with the marked points `0` and `2` the circle of
radius `3` about `0` is neither a trivial loop nor a puncture loop. -/
theorem not_isTrivialOrPunctureLoop_two :
    ¬ IsTrivialOrPunctureLoop ({0, 2} : Set ℂ) (sphere 0 3) := by
  rw [isTrivialOrPunctureLoop_sphere_iff (by norm_num)]
  rintro ⟨-, h⟩
  have := h (x := 0) ⟨by simp, by simp⟩ (y := 2) ⟨by simp, by norm_num⟩
  norm_num at this

/-- **Through a marked point.** A curve through a marked point is neither. -/
theorem not_isTrivialOrPunctureLoop_of_mem {x : X} (hC : x ∈ C) (hM : x ∈ M) :
    ¬ IsTrivialOrPunctureLoop M C :=
  fun h => h.1.le_bot ⟨hC, hM⟩

end Published2.MarkedSurface.BoundsDiscSanity
