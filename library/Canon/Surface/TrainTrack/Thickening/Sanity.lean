import Canon.Surface.TrainTrack.Thickening
import Canon.Lemmas.Surface.BranchSpike
import Canon.Lemmas.Surface.CircleThickening
import Canon.Lemmas.Surface.CommaThickening
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# Tests of thickenings of train tracks

The annulus around a closed branch is a thickening, of genus `0`, with two pieces without spikes.
A circle with an S-shaped chord has two switches; its thickenings have two odd pieces and an even
one.  The track itself, the annulus with a further disc or with a hair, and any set around a track
that runs out to a cusp are no thickenings.  The cusp at a branching switch is one spike.
-/

namespace Surface.TrainTrack.ThickeningSanity

open Filter Set Topology AxisTrack
open scoped Manifold

/-- Example: the annulus is a thickening of the circle. -/
theorem exists_thickening_annulus : ∃ τ : TrainTrack CircleTrack.space,
    τ.carrier = CircleTrack.carrier ∧ ∃ U : τ.Thickening, U.carrier = CircleTrack.annulus := by
  obtain ⟨τ, hτ, -⟩ := CircleTrack.exists_trainTrack
  exact ⟨τ, hτ, CircleTrack.exists_thickening τ hτ⟩

/-- Value: both pieces of the annulus are free of spikes, so both are even. -/
theorem numEven_annulus (τ : TrainTrack CircleTrack.space) (h : τ.carrier = CircleTrack.carrier)
    (U : τ.Thickening) (hU : U.carrier = CircleTrack.annulus) : U.numEven = 2 :=
  (CircleTrack.numEven_annulus h hU).1

/-- Value: the annulus has no odd piece. -/
theorem numOdd_annulus (τ : TrainTrack CircleTrack.space) (h : τ.carrier = CircleTrack.carrier)
    (U : τ.Thickening) (hU : U.carrier = CircleTrack.annulus) : U.numOdd = 0 :=
  (CircleTrack.numEven_annulus h hU).2

/-- Example with switches: the unit circle with an S-shaped chord made of two half circles, in the
plane without one point on each side, is a train track that branches at the ends of the chord, and
it has a thickening. -/
theorem exists_thickening_chord : ∃ τ : TrainTrack (punctured {-(3 / 5), 3 / 5, 2}),
    τ.carrier = {x : punctured _ | ‖(x : Plane)‖ = 1 ∨
      ‖(x : Plane)‖ ^ 2 = |(x : Plane) 1| ∧ 0 ≤ (x : Plane) 0 * (x : Plane) 1} ∧
    τ.switches = {x : punctured _ | ‖(x : Plane)‖ = 1 ∧ (x : Plane) 0 = 0} ∧
    Nonempty τ.Thickening := by
  obtain ⟨τ, hτ, hs⟩ := CommaTrack.exists_trainTrack
  obtain ⟨U, -⟩ := CommaTrack.exists_thickening τ hτ
  exact ⟨τ, hτ.trans CommaTrack.carrier_eq, hs, ⟨U⟩⟩

/-- Value: inside the circle the chord leaves two regions with one spike each, and the outside has
none, so every thickening has one even and two odd pieces. -/
theorem numEven_and_numOdd_chord (τ : TrainTrack (punctured {-(3 / 5), 3 / 5, 2}))
    (h : τ.carrier = {x : punctured _ | ‖(x : Plane)‖ = 1 ∨
      ‖(x : Plane)‖ ^ 2 = |(x : Plane) 1| ∧ 0 ≤ (x : Plane) 0 * (x : Plane) 1})
    (U : τ.Thickening) : U.numEven = 1 ∧ U.numOdd = 2 :=
  have hτ := h.trans CommaTrack.carrier_eq.symm
  ⟨CommaTrack.numEven_eq_one hτ U, CommaTrack.numOdd_eq_two hτ U⟩

/-- Property: the numbers of even and of odd pieces are the same for all thickenings of a track. -/
theorem numEven_eq_and_numOdd_eq {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    {τ : TrainTrack S} (U V : τ.Thickening) : U.numEven = V.numEven ∧ U.numOdd = V.numOdd :=
  ⟨U.numEven_eq V, U.numOdd_eq V⟩

/-- Value: the annulus has genus `0`, although it has two boundary circles. -/
theorem genus_annulus (τ : TrainTrack CircleTrack.space) (U : τ.Thickening)
    (hU : U.carrier = CircleTrack.annulus) : U.genus = 0 := by
  rw [Thickening.genus, hU, CircleTrack.connectedComponentIn_image_annulus, finsum_mem_singleton]
  have hset : {g | ∃ k, IsOfType ↥CircleTrack.annulus g k 0} = {0} := by
    ext g
    exact ⟨fun ⟨k, hk⟩ => (hk.type_unique CircleTrack.isOfType_annulus).1,
      fun hg => ⟨2, by rw [hg]; exact CircleTrack.isOfType_annulus⟩⟩
  rw [borderedGenus, hset, csInf_singleton]

/-- Property: a connected thickening of genus `g` with `k` boundary circles has genus `g`. -/
theorem genus_eq_of_isOfType {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    {τ : TrainTrack S} (U : τ.Thickening) (hc : IsConnected U.carrier) {g k : ℕ}
    (hU : IsOfType ↥U.carrier g k 0) : U.genus = g := by
  have himage : connectedComponentIn U.carrier '' U.carrier = {U.carrier} := by
    refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨hc.nonempty.image _, ?_⟩
    rintro C ⟨x, hx, rfl⟩
    exact hc.isPreconnected.connectedComponentIn hx
  rw [Thickening.genus, himage, finsum_mem_singleton]
  have hset : {g' | ∃ k', IsOfType ↥U.carrier g' k' 0} = {g} := by
    ext g'
    exact ⟨fun ⟨k', hk⟩ => (hk.type_unique hU).1, fun hg => ⟨k, by rw [hg]; exact hU⟩⟩
  rw [borderedGenus, hset, csInf_singleton]

/-- Property: when the pieces are finitely many, each is either even or odd. -/
theorem numEven_add_numOdd {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] {τ : TrainTrack S}
    (U : τ.Thickening) (hfin : U.pieces.Finite) : U.numEven + U.numOdd = U.pieces.ncard := by
  rw [Thickening.numEven, Thickening.numOdd,
    ← ncard_union_eq (Set.disjoint_left.2 fun C hC hC' => Nat.not_even_iff_odd.2 hC'.2 hC.2)
      (hfin.subset fun C hC => hC.1) (hfin.subset fun C hC => hC.1)]
  congr 1
  ext C
  exact ⟨fun h => h.elim And.left And.left,
    fun h => (Nat.even_or_odd _).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩⟩

/-- Value: the cusp at a branching switch is one spike of the wedge. -/
theorem spikeCount_wedge (τ : TrainTrack BranchTrack.space) (h : τ.carrier = BranchTrack.carrier) :
    τ.spikeCount BranchTrack.wedge = 1 :=
  BranchTrack.spikeCount_wedge h

/-- Value: a smooth side has no spike. -/
theorem spikeCount_lower (τ : TrainTrack BranchTrack.space) (h : τ.carrier = BranchTrack.carrier) :
    τ.spikeCount BranchTrack.lower = 0 :=
  BranchTrack.spikeCount_lower h

/-- Value: a closed branch without switches has no spike. -/
theorem isEmpty_spike_circle (τ : TrainTrack CircleTrack.space)
    (h : τ.carrier = CircleTrack.carrier) : IsEmpty τ.Spike :=
  CircleTrack.isEmpty_spike h

/-- Non-example: the track is not its own thickening. -/
theorem carrier_ne_track (τ : TrainTrack CircleTrack.space) (h : τ.carrier = CircleTrack.carrier)
    (U : τ.Thickening) : U.carrier ≠ τ.carrier := by
  intro e
  have hm : pt 1 ∈ CircleTrack.space :=
    CircleTrack.mem_space_of_norm (by norm_num [norm_pt]) (by norm_num [norm_pt])
  let x : CircleTrack.space := ⟨pt 1, hm⟩
  have hx : x ∈ CircleTrack.carrier := by
    show ‖pt 1‖ = 1
    norm_num [norm_pt]
  have hi := U.carrier_subset_interior (h.symm ▸ hx : x ∈ τ.carrier)
  rw [e, h] at hi
  have hle : 0 ≤ 1 * (1 - ‖(x : Plane)‖) := by rw [show ‖(x : Plane)‖ = 1 from hx]; simp
  have hst := CircleTrack.startsIn_radial (σ := 1) (Or.inl rfl) (x := x) hle
  have hev := (TrackDouble.tendsto_ray_nhds (x, -(1 : ℝ) • (x : Plane))).eventually
    (mem_interior_iff_mem_nhds.1 hi)
  obtain ⟨t, ht, ht'⟩ := (hev.and hst).exists
  exact CircleTrack.region_subset_compl 1 ht' ht

/-- Non-example: an annulus on one side of the track. -/
theorem carrier_ne_outer_shell (τ : TrainTrack CircleTrack.space)
    (h : τ.carrier = CircleTrack.carrier) (U : τ.Thickening) :
    U.carrier ≠ CircleTrack.shell 1 (5 / 4) := by
  intro e
  have hm : pt 1 ∈ CircleTrack.space :=
    CircleTrack.mem_space_of_norm (by norm_num [norm_pt]) (by norm_num [norm_pt])
  let x : CircleTrack.space := ⟨pt 1, hm⟩
  have hx : x ∈ CircleTrack.carrier := by
    show ‖pt 1‖ = 1
    norm_num [norm_pt]
  have hi := U.carrier_subset_interior (h.symm ▸ hx : x ∈ τ.carrier)
  rw [e] at hi
  have hle : 0 ≤ 1 * (1 - ‖(x : Plane)‖) := by rw [show ‖(x : Plane)‖ = 1 from hx]; simp
  have hst := CircleTrack.startsIn_radial (σ := 1) (Or.inl rfl) (x := x) hle
  have hev := (TrackDouble.tendsto_ray_nhds (x, -(1 : ℝ) • (x : Plane))).eventually
    (mem_interior_iff_mem_nhds.1 hi)
  obtain ⟨t, ht, ht'⟩ := (hev.and hst).exists
  have h1 := ht.1
  have h2 : 0 < 1 * (1 - ‖((TrackDouble.ray (x, -(1 : ℝ) • (x : Plane)) t :
      CircleTrack.space) : Plane)‖) := ht'
  linarith

/-- Non-example: a track that runs out to a cusp has no thickening. -/
theorem isEmpty_thickening_axis (τ : TrainTrack (punctured {0, 1})) (h : τ.carrier = axis {0, 1}) :
    IsEmpty τ.Thickening := by
  refine ⟨fun U => ?_⟩
  have hc : IsCompact (axis {0, 1} : Set (punctured {0, 1})) := h ▸ U.isCompact_track
  obtain ⟨C, hC⟩ := (hc.image ((continuous_subtype_val.norm :
    Continuous fun x : punctured {0, 1} => ‖(x : Plane)‖))).bddAbove
  let r : ℝ := |C| + 2
  have hr : pt r ∈ punctured {0, 1} := by
    rintro ⟨a, ha, e⟩
    have e' : a = r := by simpa [pt] using congrArg (fun q : Plane => q 0) e
    simp at ha
    rcases ha with rfl | rfl <;> simp [r] at e' <;> linarith [abs_nonneg C]
  have : ‖pt r‖ ≤ C := hC ⟨⟨pt r, hr⟩, by simp [axis, pt], rfl⟩
  rw [norm_pt, abs_of_pos (by positivity)] at this
  linarith [le_abs_self C]

/-- Non-example: an annulus that runs out to a puncture is not compact. -/
theorem carrier_ne_shell_to_puncture (τ : TrainTrack CircleTrack.space) (U : τ.Thickening) :
    U.carrier ≠ CircleTrack.shell (3 / 4) 2 := by
  intro e
  have hc := (U.isCompact_carrier.image continuous_subtype_val).isClosed
  rw [e] at hc
  have hlim : Tendsto (fun t : ℝ => pt (2 - t)) (𝓝[>] 0) (𝓝 (pt 2)) := by
    have hcont : Continuous fun t : ℝ => pt (2 - t) :=
      TrackDouble.continuous_vec₂ (continuous_const.sub continuous_id) continuous_const
    exact (hcont.tendsto' 0 (pt 2) (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨x, -, hx⟩ := hc.mem_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hn : ‖pt (2 - t)‖ = 2 - t := by rw [norm_pt, abs_of_pos (by linarith [ht.2])]
    refine ⟨⟨pt (2 - t), CircleTrack.mem_space_of_norm (by rw [hn]; linarith [ht.2])
      (by rw [hn]; linarith [ht.1])⟩, ⟨?_, ?_⟩, rfl⟩
    · show 3 / 4 ≤ ‖pt (2 - t)‖
      rw [hn]; linarith [ht.2]
    · show ‖pt (2 - t)‖ ≤ 2
      rw [hn]; linarith [ht.1])
  exact x.2 ⟨2, by simp, hx.symm⟩

/-- Non-example: a further component that does not meet the track. -/
theorem carrier_ne_annulus_union_shell (τ : TrainTrack CircleTrack.space)
    (h : τ.carrier = CircleTrack.carrier) (U : τ.Thickening) :
    U.carrier ≠ CircleTrack.annulus ∪ CircleTrack.shell 3 4 := by
  intro e
  have hn : ‖pt 3‖ = 3 := by norm_num [norm_pt]
  have hm : pt 3 ∈ CircleTrack.space :=
    CircleTrack.mem_space_iff.2 (Or.inr (by norm_num [pt]))
  let u : CircleTrack.space := ⟨pt 3, hm⟩
  have hu : u ∈ U.carrier := by
    rw [e]
    exact Or.inr ⟨hn.ge, by show ‖pt 3‖ ≤ 4; rw [hn]; norm_num⟩
  obtain ⟨y, hy, hyc⟩ := U.connectedComponentIn_inter_nonempty hu
  have hsub := (isPreconnected_connectedComponentIn (x := u)
      (F := U.carrier)).subset_left_of_subset_union
    (isOpen_lt (continuous_const (y := (2 : ℝ))) CircleTrack.continuous_norm_coe)
    (isOpen_lt CircleTrack.continuous_norm_coe (continuous_const (y := (2 : ℝ))))
    (Set.disjoint_left.2 fun z hz hz' => lt_asymm (α := ℝ) hz hz') (fun z hz => by
      have hz' := connectedComponentIn_subset _ _ hz
      rw [e] at hz'
      rcases hz' with hz' | hz'
      · exact Or.inr (show ‖(z : Plane)‖ < 2 by linarith [hz'.2])
      · exact Or.inl (show 2 < ‖(z : Plane)‖ by linarith [hz'.1]))
    ⟨u, mem_connectedComponentIn hu, by
      show (2 : ℝ) < ‖pt 3‖
      rw [hn]; norm_num⟩
  have h2 : (2 : ℝ) < ‖(y : Plane)‖ := hsub hy
  rw [h] at hyc
  rw [show ‖(y : Plane)‖ = 1 from hyc] at h2
  norm_num at h2

/-- Non-example: an annulus with a hair is no subsurface. -/
theorem carrier_ne_annulus_union_hair (τ : TrainTrack CircleTrack.space) (U : τ.Thickening) :
    U.carrier ≠ CircleTrack.annulus ∪
      {x | (x : Plane) 1 = 0 ∧ (x : Plane) 0 ∈ Icc (5 / 4 : ℝ) (3 / 2)} := by
  intro e
  have hsub : interior U.carrier ⊆ CircleTrack.annulus := by
    intro x hx
    by_contra hxA
    have hx1 : (x : Plane) 1 = 0 := by
      have := interior_subset hx
      rw [e] at this
      exact (this.resolve_left hxA).1
    obtain ⟨t, ⟨ht, ht'⟩, htm, ht0⟩ := (((TrackDouble.tendsto_ray_nhds (x, normalVec 1)).eventually
      ((isOpen_interior.inter CircleTrack.isCompact_annulus.isClosed.isOpen_compl).mem_nhds
        ⟨hx, hxA⟩)).and ((eventually_mem x (normalVec 1)).and self_mem_nhdsWithin)).exists
    have := interior_subset ht
    rw [e] at this
    have h1 := (this.resolve_left ht').1
    rw [coe_ray x _ t htm] at h1
    simp [normalVec, hx1] at h1
    linarith [show (0 : ℝ) < t from ht0]
  have hm : pt (3 / 2) ∈ CircleTrack.space :=
    CircleTrack.mem_space_iff.2 (Or.inr (by norm_num [pt]))
  have hp : (⟨pt (3 / 2), hm⟩ : CircleTrack.space) ∈ U.carrier := by
    rw [e]; right; norm_num [pt]
  rw [← U.closure_interior_carrier] at hp
  have := (closure_minimal hsub CircleTrack.isCompact_annulus.isClosed hp).2
  norm_num [norm_pt] at this

end Surface.TrainTrack.ThickeningSanity
