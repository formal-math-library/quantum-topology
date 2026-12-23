/-
The triangulation of a union of components of a triangulated space.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.SubTriangulation
import Canon.Lemmas.Triangulation.ClassMap

/-!
# Unions of components of a triangulated space

A union of components of a triangulated space is triangulated by the simplices in it, with the
vertices in their order.  When the triangulation of the whole is of class `C¹`, so is this one.

## Main results

* `exists_componentTriangulation`: the triangulation of a union of components.
* `ShortProofs.TuraevViroExtended.isOfClass_of_isLocalDiffeomorph`: its class.
-/

open Set Function Topology Filter AbstractSimplicialComplex
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- A simplex with a point in a closed and open set lies in it. -/
theorem mem_of_mem_face {X : Type*} [TopologicalSpace X] (V : TriangulationB X) {A : Set X}
    (hA : IsClopen A) {s : Finset (Fin V.numVertices)} (hs : s ∈ V.faces)
    {x y : V.complex.stdRealization} (hx : x.1 ∈ closedFace s) (hy : y.1 ∈ closedFace s)
    (h : V.toHomeomorph x ∈ A) : V.toHomeomorph y ∈ A := by
  let F : closedFace s → X := fun z =>
    V.toHomeomorph ⟨z.1, closedFace_subset_realization V.complex hs z.2⟩
  have hF : Continuous F := V.toHomeomorph.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hc : IsPreconnected (univ : Set (closedFace s)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedFace s).isPreconnected |>.1
  exact hc.subset_isClopen (hA.preimage hF) ⟨⟨x.1, hx⟩, mem_univ _, h⟩ (mem_univ ⟨y.1, hy⟩)

/-- **A union of components is triangulated** by the simplices in it, in their order. -/
theorem exists_componentTriangulation {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] (V : TriangulationB X) {ι : Y → X} (hι : Continuous ι)
    (hi : Injective ι) (hr : IsClopen (range ι)) :
    ∃ (U : TriangulationB Y) (k : Fin U.numVertices → Fin V.numVertices), StrictMono k ∧
      (∀ s ∈ U.faces, s.image k ∈ V.faces) ∧
      ∀ (x : stdSimplex ℝ (Fin U.numVertices))
        (hx : (x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
        ∃ hy : (stdSimplex.map k x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization,
          V.toHomeomorph ⟨_, hy⟩ = ι (U.toHomeomorph ⟨_, hx⟩) := by
  let F : Set (Finset (Fin V.numVertices)) :=
    {s | s ∈ V.faces ∧ ∀ x : V.complex.stdRealization, x.1 ∈ closedFace s →
      V.toHomeomorph x ∈ range ι}
  obtain ⟨U, k, hk, -, hf, hp⟩ := exists_subTriangulation V hι hi F (fun s hs => hs.1)
    (fun s hs t hts ht => ⟨V.down_closed s hs.1 t hts ht, fun x hx =>
      hs.2 x (closedFace_mono hts hx)⟩) fun z hz => by
    have hs := (mem_stdRealization_iff V.complex z).1 hz
    have hzs : (z : Fin V.numVertices → ℝ) ∈ closedFace (carrier z) :=
      ⟨z.2, fun i hi => by_contra fun h => hi (mem_carrier.2 h)⟩
    exact ⟨fun h => ⟨hs, fun x hx => mem_of_mem_face V hr hs hzs hx h⟩,
      fun h => h.2 ⟨_, hz⟩ hzs⟩
  exact ⟨U, k, hk, fun s hs => ((hf s).1 hs).1, hp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- A triangulation whose simplices are parts of one of class `C¹`, seen along an injective local
diffeomorphism, is of class `C¹`. -/
theorem isOfClass_of_isLocalDiffeomorph {V : TriangulationB M} {U : TriangulationB N}
    (hV : V.IsOfClass I 1) {ι : N → M} {n : WithTop ℕ∞} (hι : IsLocalDiffeomorph I I n ι)
    (hn : 1 ≤ n) (hi : Injective ι) {k : Fin U.numVertices → Fin V.numVertices}
    (hk : Injective k) (hf : ∀ s ∈ U.faces, s.image k ∈ V.faces)
    (hp : ∀ (x : stdSimplex ℝ (Fin U.numVertices))
      (hx : (x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
      ∃ hy : (stdSimplex.map k x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization,
        V.toHomeomorph ⟨_, hy⟩ = ι (U.toHomeomorph ⟨_, hx⟩)) : U.IsOfClass I 1 := by
  classical
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨g, hg, hgc, hinj⟩ := hV.2 _ (hf s hs)
  -- the restriction of the coordinates to the vertices of `U`, and their extension by zero
  let p : (Fin V.numVertices → ℝ) →L[ℝ] (Fin U.numVertices → ℝ) :=
    ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj (k v)
  let e : (Fin U.numVertices → ℝ) →L[ℝ] (Fin V.numVertices → ℝ) :=
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ fun v => Pi.single (k v) 1)
  have he : ∀ z v, e z (k v) = z v := fun z v => by
    simp [e, Fintype.linearCombination_apply, Finset.sum_apply, Pi.single_apply, hk.eq_iff]
  have he0 : ∀ z i, (∀ v, k v ≠ i) → e z i = 0 := fun z i hi => by
    simp [e, Fintype.linearCombination_apply, Finset.sum_apply, fun v => (hi v).symm]
  have hsum : ∀ z, ∑ i, e z i = ∑ v, z v := fun z =>
    (Finset.sum_of_injOn k hk.injOn (fun _ _ => Finset.mem_univ _) (fun i _ hi => he0 z i
      fun v hv => hi ⟨v, Finset.mem_coe.2 (Finset.mem_univ v), hv⟩) fun v _ => (he z v).symm).symm
  have hes : ∀ z : Fin U.numVertices → ℝ, (∀ v, v ∉ s → z v = 0) →
      ∀ i, i ∉ s.image k → e z i = 0 := fun z hz i hi => by
    by_cases h : ∃ v, k v = i
    · obtain ⟨v, rfl⟩ := h
      rw [he]
      exact hz v fun hv => hi (Finset.mem_image_of_mem k hv)
    · exact he0 _ i fun v hv => h ⟨v, hv⟩
  have hmem : ∀ z ∈ closedFace s, e z ∈ closedFace (s.image k) := fun z hz => by
    refine ⟨⟨fun i => ?_, (hsum z).trans hz.1.2⟩, hes z hz.2⟩
    by_cases h : ∃ v, k v = i
    · obtain ⟨v, rfl⟩ := h
      exact (he z v).symm ▸ hz.1.1 v
    · exact (he0 _ i fun v hv => h ⟨v, hv⟩).ge
  have hpe : ∀ w ∈ closedFace (s.image k), e (p w) = w := fun w hw => funext fun i => by
    by_cases h : ∃ v, k v = i
    · obtain ⟨v, rfl⟩ := h
      exact he _ v
    · rw [he0 _ i fun v hv => h ⟨v, hv⟩, hw.2 i fun h' => by
        obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h'
        exact h ⟨v, hv⟩]
  have hpm : ∀ w ∈ closedFace (s.image k), p w ∈ closedFace s := fun w hw => by
    have h0 : ∀ v, v ∉ s → w (k v) = 0 := fun v hv => hw.2 _ fun h => hv (by
      obtain ⟨v', hv', h'⟩ := Finset.mem_image.1 h
      rwa [← hk h'])
    refine ⟨⟨fun v => hw.1.1 (k v), ?_⟩, h0⟩
    rw [← hsum, hpe w hw]
    exact hw.1.2
  have hgy : ∀ z (hz : z ∈ closedFace s), g (e z) =
      ι (U.toHomeomorph ⟨z, closedFace_subset_realization U.complex hs hz⟩) := fun z hz => by
    obtain ⟨hy, h⟩ := hp ⟨z, hz.1⟩ (closedFace_subset_realization U.complex hs hz)
    have hez : (stdSimplex.map k ⟨z, hz.1⟩ : Fin V.numVertices → ℝ) = e z := funext fun i => by
      by_cases hi : ∃ v, k v = i
      · obtain ⟨v, rfl⟩ := hi
        exact (map_apply_injective hk ⟨z, hz.1⟩ v).trans (he z v).symm
      · rw [he0 _ i fun v hv => hi ⟨v, hv⟩]
        exact by_contra fun h0 => hi ((exists_of_map_ne_zero h0).imp fun v hv => hv.1)
    rw [← hez]
    exact (hg ⟨_, hy⟩ (mem_of_eq_of_mem hez (hmem z hz))).trans h
  obtain ⟨v₀, hv₀⟩ := U.nonempty_of_mem s hs
  have : Nonempty N := ⟨U.toHomeomorph ⟨_, closedFace_subset_realization U.complex hs
    (single_mem_closedFace hv₀)⟩⟩
  have hinv : ∀ x, invFun ι (ι x) = x := leftInverse_invFun hi
  have hιg : ∀ z ∈ closedFace s, ι (invFun ι (g (e z))) = g (e z) := fun z hz => by
    rw [hgy z hz, hinv]
  refine ⟨invFun ι ∘ g ∘ e, fun y hy => ?_, fun y hy => ?_, fun y hy L hL v hv hv0 hLv => ?_⟩
  · rw [comp_apply, comp_apply, hgy _ hy, hinv]
  · set x := invFun ι (g (e y)) with hx
    have hxy : ι x = g (e y) := hιg y hy
    have hc : ContMDiffWithinAt 𝓘(ℝ, Fin U.numVertices → ℝ) I 1 (g ∘ e) (closedFace s) y :=
      (hgc _ (hmem y hy)).comp y e.contMDiff.contMDiffAt.contMDiffWithinAt hmem
    refine ((((hι x).localInverse_contMDiffAt.of_le hn).comp_contMDiffWithinAt_of_eq hc hxy.symm)
      ).congr_of_eventuallyEq_of_mem ?_ hy
    filter_upwards [hc.continuousWithinAt.eventually_mem ((hι x).localInverse.open_source.mem_nhds
      (show g (e y) ∈ _ from hxy ▸ (hι x).localInverse_mem_source))] with z hz
    have h := (hι x).localInverse_right_inv hz
    exact hi ((invFun_eq ⟨_, h⟩).trans h.symm)
  · have hpy : p (e y) = y := funext fun v => he y v
    have hL' : HasMFDerivWithinAt 𝓘(ℝ, Fin V.numVertices → ℝ) I (ι ∘ (invFun ι ∘ g ∘ e) ∘ p)
        (closedFace (s.image k)) (e y)
        ((mfderiv I I ι ((invFun ι ∘ g ∘ e) (p (e y)))).comp (L.comp p)) :=
      ((hι.mdifferentiable (zero_lt_one.trans_le hn).ne') _).hasMFDerivAt.comp_hasMFDerivWithinAt _
        (HasMFDerivWithinAt.comp (e y) (g := invFun ι ∘ g ∘ e) (by rwa [hpy])
          p.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
          (show closedFace (s.image k) ⊆ p ⁻¹' closedFace s from hpm))
    have hgw : ∀ w ∈ closedFace (s.image k), g w = (ι ∘ (invFun ι ∘ g ∘ e) ∘ p) w := fun w hw =>
      (congrArg g (hpe w hw)).symm.trans (hιg _ (hpm w hw)).symm
    have hev : e v = 0 := by
      refine hinj (e y) (hmem y hy) _ (hL'.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall hgw) (hgw _ (hmem y hy))) (e v)
        (hes v hv) ((hsum v).trans hv0) ?_
      exact (congrArg (fun t : E => mfderiv I I ι ((invFun ι ∘ g ∘ e) (p (e y))) t)
        ((congrArg L (funext fun i => he v i : p (e v) = v)).trans hLv)).trans (map_zero _)
    exact funext fun i => (he v i).symm.trans (congrFun hev (k i))

end ShortProofs.TuraevViroExtended
