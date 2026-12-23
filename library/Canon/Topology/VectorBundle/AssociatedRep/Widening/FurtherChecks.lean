import Canon.Topology.VectorBundle.AssociatedRep

noncomputable section

namespace Bundle.AssociatedRep

open Bundle Set PrincipalBundle Topology Filter

variable {B : Type*} [TopologicalSpace B] {n k : ℕ} (F : Type*) [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  (h : Module.finrank ℝ F = n) (ρ : GL (Fin n) ℝ →ₜ* GL (Fin k) ℝ)

/-- Over the base set of the chart of `E` at `x`, the bundle's trivialisation at `x` reads a point
`⟨b, z⟩` of the total space as `localTriv x` reads the class `z.1`.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology, Construction 55.4 and following paragraph; Cohen,
Bundles, Manifolds, and Homotopy.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
theorem trivializationAt_eq_localTriv (x : B)
    (q : TotalSpace (RepSpace ρ) (associatedRep F E h ρ))
    (hq : q.proj ∈ (trivializationAt F E x).baseSet) :
    trivializationAt (RepSpace ρ) (associatedRep F E h ρ) x q = localTriv F E h ρ x q.2.1 := by
  rcases q with ⟨_, z, rfl⟩
  exact (localTriv F E h ρ x).mk_proj_snd' hq

/-- The map `⟨b, z⟩ ↦ z.1` from the total space (prebundle topology) to the Borel construction
(quotient topology) is continuous.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology, Construction 55.4 and following paragraph; Cohen,
Bundles, Manifolds, and Homotopy.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
theorem continuous_totalSpace_val :
    Continuous fun q : TotalSpace (RepSpace ρ) (associatedRep F E h ρ) => q.2.1 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  let T := trivializationAt (RepSpace ρ) (associatedRep F E h ρ) q.proj
  let e := localTriv F E h ρ q.proj
  have hq : q.proj ∈ (trivializationAt F E q.proj).baseSet := mem_baseSet_trivializationAt F E _
  have hT : q ∈ T.source := T.mem_source.2 hq
  have heq : (e.toOpenPartialHomeomorph.symm ∘ T) =ᶠ[𝓝 q]
      fun q' : TotalSpace (RepSpace ρ) (associatedRep F E h ρ) => q'.2.1 := by
    filter_upwards [T.open_source.mem_nhds hT] with q' hq'
    have hb : q'.proj ∈ (trivializationAt F E q.proj).baseSet := T.mem_source.1 hq'
    have hb' : Associated.proj q'.2.1 ∈ e.baseSet := by
      rw [q'.2.2]
      exact hb
    exact (congrArg _ (trivializationAt_eq_localTriv F E h ρ _ q' hb)).trans
      (e.left_inv (e.mem_source.2 hb'))
  refine ContinuousAt.congr ?_ heq
  refine (e.toOpenPartialHomeomorph.continuousAt_symm ?_).comp
    (T.continuousOn.continuousAt (T.open_source.mem_nhds hT))
  rw [Trivialization.mem_target, T.coe_fst hT]
  exact hq

/-- The inverse map `w ↦ ⟨Associated.proj w, w⟩` from the Borel construction (quotient topology)
to the total space (prebundle topology) is continuous.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology, Construction 55.4 and following paragraph; Cohen,
Bundles, Manifolds, and Homotopy.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
theorem continuous_totalSpace_mk :
    Continuous fun w : (frameBundle F E h).Associated (RepSpace ρ) =>
      (⟨Associated.proj w, ⟨w, rfl⟩⟩ : TotalSpace (RepSpace ρ) (associatedRep F E h ρ)) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  let T := trivializationAt (RepSpace ρ) (associatedRep F E h ρ) (Associated.proj w)
  let e := localTriv F E h ρ (Associated.proj w)
  have hw0 : Associated.proj w ∈ (trivializationAt F E (Associated.proj w)).baseSet :=
    mem_baseSet_trivializationAt F E _
  have hw : w ∈ e.source := e.mem_source.2 hw0
  have heq : (T.toOpenPartialHomeomorph.symm ∘ e) =ᶠ[𝓝 w]
      fun w' : (frameBundle F E h).Associated (RepSpace ρ) =>
        (⟨Associated.proj w', ⟨w', rfl⟩⟩ : TotalSpace (RepSpace ρ) (associatedRep F E h ρ)) := by
    filter_upwards [e.open_source.mem_nhds hw] with w' hw'
    have hb : Associated.proj w' ∈ (trivializationAt F E (Associated.proj w)).baseSet :=
      e.mem_source.1 hw'
    exact (congrArg _ (trivializationAt_eq_localTriv F E h ρ _ ⟨_, w', rfl⟩ hb).symm).trans
      (T.left_inv (T.mem_source.2 hb))
  have hc : ContinuousAt e w :=
    e.continuousOn_toFun.continuousAt (e.open_source.mem_nhds hw)
  refine ContinuousAt.congr ?_ heq
  refine (T.toOpenPartialHomeomorph.continuousAt_symm ?_).comp hc
  rw [Trivialization.mem_target, e.coe_fst hw]
  exact hw0

/-- The map `⟨b, z⟩ ↦ z.1` is a homeomorphism over `B` from the total space of
`associatedRep F E h ρ`, with the topology of its vector prebundle, onto the Borel construction
`F(E) ×_ρ ℝᵏ = (frameBundle F E h).Associated (RepSpace ρ)` with the quotient topology: it is a
homeomorphism, and `Associated.proj` of the image of `⟨b, z⟩` is `b`.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Construction 55.4 and following
paragraph; Tu, Computing the Gysin map using fixed points, arXiv:1507.00283; Freed, Differential
geometry.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
theorem isHomeomorph_totalSpace_val :
    IsHomeomorph (fun q : TotalSpace (RepSpace ρ) (associatedRep F E h ρ) => q.2.1) ∧
      ∀ q : TotalSpace (RepSpace ρ) (associatedRep F E h ρ), Associated.proj q.2.1 = q.proj := by
  refine ⟨Homeomorph.isHomeomorph
    { toFun := fun q : TotalSpace (RepSpace ρ) (associatedRep F E h ρ) => q.2.1
      invFun := fun w => ⟨Associated.proj w, ⟨w, rfl⟩⟩
      left_inv := ?_
      right_inv := fun _ => rfl
      continuous_toFun := continuous_totalSpace_val F E h ρ
      continuous_invFun := continuous_totalSpace_mk F E h ρ }, fun q => q.2.2⟩
  rintro ⟨_, z, rfl⟩
  rfl

end Bundle.AssociatedRep
