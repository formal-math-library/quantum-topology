import Canon.Topology.VectorBundle.Flat

namespace FlatVectorBundleCore

open Bundle Filter Topology

variable {R B F ι : Type*} [NontriviallyNormedField R] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace R F]

/-- Compares the coordinate changes of the bundle built from a flat core with the core's own:
on the overlap of the charts `i` and `j`, the coordinate change between the local
trivialisations `i` and `j` of the bundle `Z.toVectorBundleCore.Fiber` is the core's
`coordChange i j`. So the core's maps are the coordinate changes of a coordinate covering of
the bundle, as in the source's definition.
See more: goldman-invariant-functions, §2.1, unnumbered. -/
theorem coordChangeL_localTriv_eq (Z : FlatVectorBundleCore R B F ι) (i j : ι) {b : B}
    (hb : b ∈ (Z.localTriv i).baseSet ∩ (Z.localTriv j).baseSet) :
    ((Z.localTriv i).coordChangeL R (Z.localTriv j) b : F →L[R] F) = Z.coordChange i j b :=
  ContinuousLinearMap.ext (Z.toVectorBundleCore.localTriv_coordChange_eq i j hb)

/-- Compares the bundle of a flat core with the source's flatness condition: in the charts given
by the local trivialisations of the bundle `Z.toVectorBundleCore.Fiber`, the coordinate changes,
as maps into the invertible continuous linear maps of the fibre, are locally constant on each
overlap.
See more: goldman-invariant-functions, §2.1, unnumbered. -/
theorem eventually_coordChangeL_localTriv_eq (Z : FlatVectorBundleCore R B F ι) (i j : ι) {x : B}
    (hx : x ∈ (Z.localTriv i).baseSet ∩ (Z.localTriv j).baseSet) :
    ∀ᶠ y in 𝓝 x, (Z.localTriv i).coordChangeL R (Z.localTriv j) y =
      (Z.localTriv i).coordChangeL R (Z.localTriv j) x := by
  have hopen : IsOpen ((Z.localTriv i).baseSet ∩ (Z.localTriv j).baseSet) :=
    (Z.localTriv i).open_baseSet.inter (Z.localTriv j).open_baseSet
  filter_upwards [hopen.mem_nhds hx, Z.eventually_coordChange_eq i j x hx] with y hy hconst
  refine ContinuousLinearEquiv.ext (funext fun v ↦ ?_)
  rw [Z.toVectorBundleCore.localTriv_coordChange_eq i j hy,
    Z.toVectorBundleCore.localTriv_coordChange_eq i j hx, hconst]

/-- Compares the flatness law of the module with the source's, in both directions, for a given
coordinate covering presented as a `VectorBundleCore`: the core extends to a flat core exactly
when, in the charts given by the local trivialisations of its bundle, the coordinate changes are
locally constant on each overlap.
See more: goldman-invariant-functions, §2.1, unnumbered. -/
theorem exists_flat_iff_eventually_coordChangeL_localTriv_eq (Z : VectorBundleCore R B F ι) :
    (∃ Z' : FlatVectorBundleCore R B F ι, Z'.toVectorBundleCore = Z) ↔
      ∀ (i j : ι) (x : B), x ∈ (Z.localTriv i).baseSet ∩ (Z.localTriv j).baseSet →
        ∀ᶠ y in 𝓝 x, (Z.localTriv i).coordChangeL R (Z.localTriv j) y =
          (Z.localTriv i).coordChangeL R (Z.localTriv j) x := by
  constructor
  · rintro ⟨Z', rfl⟩ i j x hx
    exact Z'.eventually_coordChangeL_localTriv_eq i j hx
  · intro h
    refine ⟨{ Z with eventually_coordChange_eq := fun i j x hx ↦ ?_ }, rfl⟩
    have hopen : IsOpen ((Z.localTriv i).baseSet ∩ (Z.localTriv j).baseSet) :=
      (Z.localTriv i).open_baseSet.inter (Z.localTriv j).open_baseSet
    filter_upwards [hopen.mem_nhds hx, h i j x hx] with y hy hconst
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [← Z.localTriv_coordChange_eq i j hy, ← Z.localTriv_coordChange_eq i j hx, hconst]

/-- Converse direction: a bundle with a family `e` of linear local trivialisations indexed by
`ι` gives a flat core. The base sets of `e` must cover the base, and the coordinate changes of
`e` must be locally constant on each overlap (the flatness condition of the source). The core
has the same base sets and the trivialisations' coordinate changes, and the local
trivialisations of that core's bundle then have the same coordinate changes as `e`. The
statement holds for any such family, in particular for a vector bundle and a covering family
of trivialisations from its atlas.
See more: goldman-invariant-functions, §2.1, unnumbered. -/
theorem exists_of_eventually_coordChangeL_eq {E : B → Type*} [∀ b, AddCommMonoid (E b)]
    [∀ b, Module R (E b)] [TopologicalSpace (TotalSpace F E)]
    (e : ι → Trivialization F (π F E)) [∀ i, (e i).IsLinear R]
    (h_cover : ∀ b : B, ∃ i, b ∈ (e i).baseSet)
    (h_flat : ∀ (i j : ι) (x : B), x ∈ (e i).baseSet ∩ (e j).baseSet →
      ∀ᶠ y in 𝓝 x, (e i).coordChangeL R (e j) y = (e i).coordChangeL R (e j) x) :
    ∃ Z : FlatVectorBundleCore R B F ι, (∀ i, Z.baseSet i = (e i).baseSet) ∧
      (∀ (i j : ι) (b : B), b ∈ (e i).baseSet ∩ (e j).baseSet →
        Z.coordChange i j b = ((e i).coordChangeL R (e j) b : F →L[R] F)) ∧
      ∀ (i j : ι) (b : B), b ∈ (e i).baseSet ∩ (e j).baseSet →
        (Z.localTriv i).coordChangeL R (Z.localTriv j) b = (e i).coordChangeL R (e j) b := by
  let Z : FlatVectorBundleCore R B F ι :=
    { baseSet := fun i ↦ (e i).baseSet
      isOpen_baseSet := fun i ↦ (e i).open_baseSet
      indexAt := fun b ↦ (h_cover b).choose
      mem_baseSet_at := fun b ↦ (h_cover b).choose_spec
      coordChange := fun i j b ↦ ((e i).coordChangeL R (e j) b : F →L[R] F)
      coordChange_self := fun i x hx v ↦ by
        rw [ContinuousLinearEquiv.coe_coe, (e i).coordChangeL_apply (e i) ⟨hx, hx⟩,
          (e i).apply_mk_symm hx]
      continuousOn_coordChange := fun i j x hx ↦
        (ContinuousAt.congr (f := fun _ : B ↦ ((e i).coordChangeL R (e j) x : F →L[R] F))
          continuousAt_const ((h_flat i j x hx).mono fun y hy ↦ by
            simp only [hy])).continuousWithinAt
      coordChange_comp := fun i j k x hx v ↦ by
        simp only [ContinuousLinearEquiv.coe_coe]
        rw [(e j).coordChangeL_apply (e k) ⟨hx.1.2, hx.2⟩,
          (e i).coordChangeL_apply (e j) ⟨hx.1.1, hx.1.2⟩, (e j).symm_apply_apply_mk hx.1.2,
          (e i).coordChangeL_apply (e k) ⟨hx.1.1, hx.2⟩]
      eventually_coordChange_eq := fun i j x hx ↦
        (h_flat i j x hx).mono fun y hy ↦ by simp only [hy] }
  refine ⟨Z, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun i j b hb ↦ ?_⟩
  refine ContinuousLinearEquiv.ext (funext fun v ↦ ?_)
  exact Z.toVectorBundleCore.localTriv_coordChange_eq i j hb v

end FlatVectorBundleCore
