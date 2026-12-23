import Canon.Topology.Pseudogroup.DevelopingMap
import Canon.Topology.Pseudogroup.Foliation.Sanity
import Canon.Geometry.GX.DevelopingMap.Sanity
import Canon.Lemmas.Covering.Continuation
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Tests for the developing map of a foliation with a transverse group structure

Properties: the developing map that continues the transverse map of a given chart from a given
base point exists and is unique; two developing maps differ by exactly one element of `J`; a
developing map is continuous and open and near each point it is a projection to `N` in a chart;
along a path from the base point it continues the transverse map of the chart through the
transverse maps of charts followed by elements of `J`, and every path of `M` from the base point
is the image of such a path, so the continuation exists along it; it is equivariant for exactly
one homomorphism from the group of the covering to `J`, the holonomy; the universal cover may be
replaced by a homeomorphic one; it is enough to look at the charts of one atlas. For a group of
real analytic diffeomorphisms of a connected real analytic manifold the rigidity clause holds.
The second coordinate of the developing map of a structure modelled on `E × N` is the
developing map of the foliation with the same charts.

Examples: the projection to `N` for the product foliation of `E × N`; the imaginary part for
the punctured plane foliated by the rays from the origin, with holonomy the translation by
`2 * π`, and the real part for the punctured plane foliated by the circles about the origin.
Non-examples: twice the imaginary part is not a developing map of the foliation by the rays,
and the imaginary part plus one is not the developing map that continues the transverse map
which the imaginary part continues; the imaginary part, a developing map, is not a local
homeomorphism.
-/

namespace Topology.Pseudogroup

open Topology Set Filter OpenPartialHomeomorph Topology.PseudogroupManifoldSanity

section Properties

variable {J N E M M' : Type*} [Group J] [TopologicalSpace N] [MulAction J N]
  [ContinuousConstSMul J N] [TopologicalSpace E]
  [TopologicalSpace M] [TopologicalSpace M'] [SimplyConnectedSpace M']
  {F : Foliation E (restrictions J N) M} {p : M' → M} {φ₁ : OpenPartialHomeomorph M (E × N)}
  {e₀ : M'} {D : M' → N}

/-- Two developing maps, which may continue the transverse maps of different charts from
different base points, differ by exactly one element of `J`. -/
theorem Foliation.IsDevelopingMap.existsUnique_forall_eq_smul
    {φ₂ : OpenPartialHomeomorph M (E × N)} {e₁ : M'} {D' : M' → N}
    (hD : F.IsDevelopingMap p φ₁ e₀ D) (hD' : F.IsDevelopingMap p φ₂ e₁ D') :
    ∃! g : J, ∀ e, D' e = g • D e := by
  have hcov : ∀ e : M', ∃ φ : F.charts, e ∈ p ⁻¹' φ.1.source := fun e => by
    obtain ⟨φ, hφ, he⟩ := F.exists_mem_charts (p e)
    exact ⟨⟨φ, hφ⟩, he⟩
  have hrigid : ∀ φ : F.charts, ∀ e ∈ p ⁻¹' φ.1.source, ∀ g : J,
      (∀ᶠ e' in 𝓝 e, g • (φ.1 (p e')).2 = (φ.1 (p e')).2) → g = 1 := fun φ e he g hg =>
    eq_one_of_eventually_smul_snd_chart_eq hD.rigid hD.isCoveringMap.continuous
      hD.isCoveringMap.isOpenMap he hg
  obtain ⟨g, hg⟩ := exists_forall_eq_smul_of_eventually_eq_smul (ι := F.charts)
    (U := fun φ => p ⁻¹' φ.1.source) (f := fun φ e => (φ.1 (p e)).2) hcov hrigid
    (fun φ e he => hD.exists_eventually_eq_smul e φ.1 φ.2 he)
    (fun φ e he => hD'.exists_eventually_eq_smul e φ.1 φ.2 he)
  refine ⟨g, hg, fun g' hg' => ?_⟩
  refine eq_of_eventually_smul_eq_smul (ι := F.charts) (U := fun φ => p ⁻¹' φ.1.source)
    (f := fun φ e => (φ.1 (p e)).2) hcov hrigid
    (fun φ e he => hD.exists_eventually_eq_smul e φ.1 φ.2 he) (x := e₀)
    (Eventually.of_forall fun e => ?_)
  rw [← hg, ← hg']

/-- The developing map that continues the transverse map of a given chart from a given base
point is unique. -/
theorem Foliation.IsDevelopingMap.eq {D' : M' → N} (hD : F.IsDevelopingMap p φ₁ e₀ D)
    (hD' : F.IsDevelopingMap p φ₁ e₀ D') : D = D' := by
  obtain ⟨g, hg, -⟩ := hD.existsUnique_forall_eq_smul hD'
  have h1 : g = 1 := by
    refine eq_one_of_eventually_smul_snd_chart_eq hD.rigid hD.isCoveringMap.continuous
      hD.isCoveringMap.isOpenMap hD.mem_source ?_
    filter_upwards [hD.eventually_eq, hD'.eventually_eq] with e he he'
    rw [← he, ← hg, he', he]
  funext e
  rw [hg e, h1, one_smul]

/-- Over a simply connected, locally path connected covering space of `M` there is exactly one
developing map that continues the transverse map of a given chart from a given base point, when
an element of `J` is determined by its action on a nonempty open set. -/
theorem Foliation.existsUnique_isDevelopingMap [LocallyPathConnectedSpace M']
    (F : Foliation E (restrictions J N) M)
    (hJ : ∀ g h : J, ∀ U : Set N, IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = h • y) → g = h)
    (hp : IsCoveringMap p) (hp' : Function.Surjective p) (hφ₁ : φ₁ ∈ F.charts)
    (he₀ : p e₀ ∈ φ₁.source) : ∃! D : M' → N, F.IsDevelopingMap p φ₁ e₀ D := by
  obtain ⟨D, ⟨hD1, hD2⟩, hD3⟩ := existsUnique_forall_eventually_eq_smul (B := M') (Y := N)
    (G := J) (ι := F.charts) (U := fun φ => p ⁻¹' φ.1.source) (f := fun φ e => (φ.1 (p e)).2)
    (fun φ => φ.1.open_source.preimage hp.continuous)
    (fun e => by
      obtain ⟨φ, hφ, he⟩ := F.exists_mem_charts (p e)
      exact ⟨⟨φ, hφ⟩, he⟩)
    (fun φ ψ e he => by
      obtain ⟨g, hg⟩ := F.exists_eventually_snd_eq_smul φ.2 ψ.2 he
      exact ⟨g, hp.continuous.continuousAt.eventually hg⟩)
    (fun φ e he g hg =>
      eq_one_of_eventually_smul_snd_chart_eq hJ hp.continuous hp.isOpenMap he hg)
    (i₀ := ⟨φ₁, hφ₁⟩) (x₀ := e₀) he₀
  exact ⟨D, ⟨hJ, hp, hp', hφ₁, he₀, hD2, fun e φ hφ he => hD1 ⟨φ, hφ⟩ e he⟩, fun D' hD' =>
    hD3 D' ⟨fun φ e he => hD'.exists_eventually_eq_smul e φ.1 φ.2 he, hD'.eventually_eq⟩⟩

/-- A developing map also continues the transverse map of any other chart `φ₂` from any other
base point `e₁` near which it is `p` followed by the transverse map of `φ₂`. -/
theorem Foliation.IsDevelopingMap.of_eventually_eq {φ₂ : OpenPartialHomeomorph M (E × N)}
    {e₁ : M'} (hD : F.IsDevelopingMap p φ₁ e₀ D) (hφ₂ : φ₂ ∈ F.charts) (he₁ : p e₁ ∈ φ₂.source)
    (h : ∀ᶠ e in 𝓝 e₁, D e = (φ₂ (p e)).2) : F.IsDevelopingMap p φ₂ e₁ D :=
  ⟨hD.rigid, hD.isCoveringMap, hD.surjective, hφ₂, he₁, h, hD.exists_eventually_eq_smul⟩

/-- At the base point the developing map takes the value of the transverse map that it
continues, a point of the image of this transverse map. -/
theorem Foliation.IsDevelopingMap.apply_base (hD : F.IsDevelopingMap p φ₁ e₀ D) :
    D e₀ = (φ₁ (p e₀)).2 ∧ D e₀ ∈ Prod.snd '' φ₁.target := by
  have h := hD.eventually_eq.self_of_nhds
  exact ⟨h, _, φ₁.map_source hD.mem_source, h.symm⟩

/-- Near each point a developing map is a projection to `N` in a chart: the covering
projection, then a chart of the foliation, then the projection of `E × N` to `N`, then an
element of `J`. -/
theorem Foliation.IsDevelopingMap.exists_mem_charts_eventually_eq
    (hD : F.IsDevelopingMap p φ₁ e₀ D) (e : M') :
    ∃ φ ∈ F.charts, p e ∈ φ.source ∧ ∃ g : J, ∀ᶠ e' in 𝓝 e, D e' = g • (φ (p e')).2 := by
  obtain ⟨φ, hφ, he⟩ := F.exists_mem_charts (p e)
  exact ⟨φ, hφ, he, hD.exists_eventually_eq_smul e φ hφ he⟩

/-- A developing map is continuous, when `J` acts by homeomorphisms. -/
theorem Foliation.IsDevelopingMap.continuous
    (hD : F.IsDevelopingMap p φ₁ e₀ D) : Continuous D := by
  refine continuous_iff_continuousAt.2 fun e => ?_
  obtain ⟨φ, -, he, g, hg⟩ := hD.exists_mem_charts_eventually_eq e
  have h1 : ContinuousAt (fun e' => g • (φ (p e')).2) e :=
    (continuous_const_smul g).continuousAt.comp (continuous_snd.continuousAt.comp
      ((φ.continuousAt he).comp hD.isCoveringMap.continuous.continuousAt))
  exact h1.congr (hg.mono fun _ h => h.symm)

/-- A developing map is an open map, when `J` acts by homeomorphisms: it is locally a
projection. -/
theorem Foliation.IsDevelopingMap.isOpenMap
    (hD : F.IsDevelopingMap p φ₁ e₀ D) : IsOpenMap D := by
  refine isOpenMap_iff_nhds_le.2 fun e => ?_
  obtain ⟨φ, -, he, g, hg⟩ := hD.exists_mem_charts_eventually_eq e
  have h1 : map D (𝓝 e) = map (fun e' => g • (φ (p e')).2) (𝓝 e) := map_congr hg
  have h2 : map (fun e' => g • (φ (p e')).2) (𝓝 e) =
      map (Homeomorph.smul g) (map Prod.snd (map φ (map p (𝓝 e)))) := by
    simp only [map_map]
    rfl
  have h3 : 𝓝 (g • (φ (p e)).2) ≤
      map (Homeomorph.smul g) (map Prod.snd (map φ (map p (𝓝 e)))) := by
    have h4 : 𝓝 (g • (φ (p e)).2) =
        map (Homeomorph.smul g) (map Prod.snd (map φ (𝓝 (p e)))) := by
      rw [φ.map_nhds_eq he, map_snd_nhds, (Homeomorph.smul g).map_nhds_eq]
      rfl
    rw [h4]
    exact map_mono (map_mono (map_mono (hD.isCoveringMap.isOpenMap.nhds_le e)))
  rw [hg.self_of_nhds, h1, h2]
  exact h3

/-- Along a path `a` of the universal cover from the base point, the developing map continues
the transverse map of the chart `φ₁`: at the start of the path it is this transverse map, and
near each time `t`, for each chart `φ` whose domain contains the point `p (a t)` of the path
`p ∘ a` of `M`, it is the transverse map of `φ` followed by an element of `J`. Its value at the
end of the path is the value of the developing map at the end point. -/
theorem Foliation.IsDevelopingMap.eventually_eq_smul_comp_path
    (hD : F.IsDevelopingMap p φ₁ e₀ D) {e : M'} (a : Path e₀ e) :
    (∀ᶠ t in 𝓝 (0 : unitInterval), D (a t) = (φ₁ (p (a t))).2) ∧
      (∀ t : unitInterval, ∀ φ ∈ F.charts, p (a t) ∈ φ.source →
        ∃ g : J, ∀ᶠ s in 𝓝 t, D (a s) = g • (φ (p (a s))).2) ∧ D (a 1) = D e := by
  refine ⟨?_, fun t φ hφ ht => ?_, by rw [a.target]⟩
  · have h := hD.eventually_eq
    rw [← a.source] at h
    exact a.continuous.continuousAt.eventually h
  · obtain ⟨g, hg⟩ := hD.exists_eventually_eq_smul (a t) φ hφ ht
    exact ⟨g, a.continuous.continuousAt.eventually hg⟩

/-- The transverse map of the chart `φ₁` can be continued along every path of `M` from the base
point: a path `γ` of `M` from `p e₀` is the image `p ∘ a` of a path `a` of the universal cover
from `e₀`, and along it the developing map is, near each time `t` and for each chart `φ` whose
domain contains `γ t`, the transverse map of `φ` followed by an element of `J`. -/
theorem Foliation.IsDevelopingMap.exists_path_forall_eventually_eq_smul
    (hD : F.IsDevelopingMap p φ₁ e₀ D) {x : M} (γ : Path (p e₀) x) :
    ∃ (e : M') (a : Path e₀ e), (∀ t, p (a t) = γ t) ∧
      ∀ t : unitInterval, ∀ φ ∈ F.charts, γ t ∈ φ.source →
        ∃ g : J, ∀ᶠ s in 𝓝 t, D (a s) = g • (φ (γ s)).2 := by
  have h0 : γ.toContinuousMap 0 = p e₀ := γ.source
  let Γ := hD.isCoveringMap.liftPath γ.toContinuousMap e₀ h0
  have hΓ : ∀ t, p (Γ t) = γ t := fun t =>
    congrFun (hD.isCoveringMap.liftPath_lifts γ.toContinuousMap e₀ h0) t
  let a : Path e₀ (Γ 1) :=
    { toContinuousMap := Γ
      source' := hD.isCoveringMap.liftPath_zero γ.toContinuousMap e₀ h0
      target' := rfl }
  refine ⟨Γ 1, a, hΓ, fun t φ hφ ht => ?_⟩
  have hat : p (a t) ∈ φ.source := by
    rw [show p (a t) = γ t from hΓ t]
    exact ht
  obtain ⟨g, hg⟩ := hD.exists_eventually_eq_smul (a t) φ hφ hat
  refine ⟨g, (a.continuous.continuousAt.eventually hg).mono fun s hs => ?_⟩
  rw [hs, show p (a s) = γ s from hΓ s]

/-- The universal cover may be replaced by a homeomorphic one: a developing map composed with a
homeomorphism `h` onto the universal cover is the developing map for the covering projection
composed with `h`. -/
theorem Foliation.IsDevelopingMap.comp_homeomorph {M'' : Type*} [TopologicalSpace M'']
    [SimplyConnectedSpace M''] (hD : F.IsDevelopingMap p φ₁ e₀ D) (h : M'' ≃ₜ M') :
    F.IsDevelopingMap (p ∘ h) φ₁ (h.symm e₀) (D ∘ h) where
  rigid := hD.rigid
  isCoveringMap := hD.isCoveringMap.comp_homeomorph h
  surjective := hD.surjective.comp h.surjective
  mem_charts := hD.mem_charts
  mem_source := by
    rw [Function.comp_apply, h.apply_symm_apply]
    exact hD.mem_source
  eventually_eq := by
    have h1 := hD.eventually_eq
    rw [← h.apply_symm_apply e₀] at h1
    exact h.continuous.continuousAt.eventually h1
  exists_eventually_eq_smul e φ hφ he := by
    obtain ⟨g, hg⟩ := hD.exists_eventually_eq_smul (h e) φ hφ he
    exact ⟨g, h.continuous.continuousAt.eventually hg⟩

/-- A space with a developing map is connected. -/
theorem Foliation.IsDevelopingMap.connectedSpace (hD : F.IsDevelopingMap p φ₁ e₀ D) :
    ConnectedSpace M :=
  hD.surjective.connectedSpace hD.isCoveringMap.continuous

/-- **Holonomy.** When the universal cover is the quotient map of an action of a group `Γ` of
covering transformations, a developing map is equivariant for exactly one homomorphism from `Γ`
to `J`. -/
theorem Foliation.IsDevelopingMap.existsUnique_monoidHom_forall_smul_eq {Γ : Type*} [Group Γ]
    [MulAction Γ M'] (hD : F.IsDevelopingMap p φ₁ e₀ D) (hp : IsQuotientCoveringMap p Γ) :
    ∃! ρ : Γ →* J, ∀ (γ : Γ) (e : M'), D (γ • e) = ρ γ • D e := by
  have := hp.toContinuousConstSMul
  have hcov : ∀ e : M', ∃ φ : F.charts, e ∈ p ⁻¹' φ.1.source := fun e => by
    obtain ⟨φ, hφ, he⟩ := F.exists_mem_charts (p e)
    exact ⟨⟨φ, hφ⟩, he⟩
  have hrigid : ∀ φ : F.charts, ∀ e ∈ p ⁻¹' φ.1.source, ∀ g : J,
      (∀ᶠ e' in 𝓝 e, g • (φ.1 (p e')).2 = (φ.1 (p e')).2) → g = 1 := fun φ e he g hg =>
    eq_one_of_eventually_smul_snd_chart_eq hD.rigid hD.isCoveringMap.continuous
      hD.isCoveringMap.isOpenMap he hg
  obtain ⟨ρ, hρ⟩ := exists_monoidHom_forall_smul_eq (Γ := Γ) (ι := F.charts)
    (U := fun φ => p ⁻¹' φ.1.source) (f := fun φ e => (φ.1 (p e)).2) hcov hrigid
    (fun φ e he => hD.exists_eventually_eq_smul e φ.1 φ.2 he) fun γ φ e he => by
      have he' : p (γ • e) ∈ φ.1.source := by
        rw [hp.map_smul]
        exact he
      obtain ⟨g, hg⟩ := hD.exists_eventually_eq_smul (γ • e) φ.1 φ.2 he'
      refine ⟨g, ((continuous_const_smul γ).continuousAt.eventually hg).mono fun e' he' => ?_⟩
      rw [he', hp.map_smul]
  refine ⟨ρ, hρ, fun ρ' hρ' => MonoidHom.ext fun γ => ?_⟩
  refine eq_of_eventually_smul_eq_smul (ι := F.charts) (U := fun φ => p ⁻¹' φ.1.source)
    (f := fun φ e => (φ.1 (p e)).2) hcov hrigid
    (fun φ e he => hD.exists_eventually_eq_smul e φ.1 φ.2 he) (x := e₀)
    (Eventually.of_forall fun e => ?_)
  rw [← hρ, ← hρ']

/-- To check that a map is the developing map of the foliation that an atlas defines, it is
enough to look at the charts of this atlas. -/
theorem Foliation.isDevelopingMap_toManifold [T2Space M] [SecondCountableTopology M]
    (A : (foliated E (restrictions J N)).Atlas M)
    (hJ : ∀ g h : J, ∀ U : Set N, IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = h • y) → g = h)
    (hp : IsCoveringMap p) (hp' : Function.Surjective p) (hφ₁ : φ₁ ∈ A.charts)
    (he₀ : p e₀ ∈ φ₁.source) (h₀ : ∀ᶠ e in 𝓝 e₀, D e = (φ₁ (p e)).2)
    (h : ∀ e : M', ∀ φ ∈ A.charts, p e ∈ φ.source →
      ∃ g : J, ∀ᶠ e' in 𝓝 e, D e' = g • (φ (p e')).2) :
    Foliation.IsDevelopingMap (Atlas.toManifold A) p φ₁ e₀ D :=
  ⟨hJ, hp, hp', A.charts_subset_charts_toManifold hφ₁, he₀, h₀, fun e _ hχ he =>
    Foliation.exists_eventually_eq_smul_of_mem_charts_toManifold A hp.continuous h e hχ he⟩

end Properties

section Analytic

open scoped _root_.Manifold ContDiff

variable {J V N E M M' : Type*} [Group J] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ, V) ω N] [ConnectedSpace N] [T2Space N]
  [MulAction J N] [FaithfulSMul J N] [ContinuousConstSMul J N] [TopologicalSpace E]
  [TopologicalSpace M]
  [TopologicalSpace M'] [SimplyConnectedSpace M'] [LocallyPathConnectedSpace M'] {p : M' → M}
  {φ₁ : OpenPartialHomeomorph M (E × N)} {e₀ : M'}

omit [Group J] [MulAction J N] [FaithfulSMul J N] [ContinuousConstSMul J N]
  [IsManifold 𝓘(ℝ, V) ω N] [ConnectedSpace N] [T2Space N] in
/-- A group of real analytic diffeomorphisms acts by homeomorphisms. -/
theorem continuous_smul_of_contMDiff [SMul J N]
    (hJ : ∀ g : J, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ω fun y : N => g • y) : ContinuousConstSMul J N :=
  ⟨fun g => (hJ g).continuous⟩

/-- In the setting of the source, a group `J` of real analytic diffeomorphisms of a connected
real analytic manifold `N`, the rigidity clause holds, so that the transverse map of a chart of
a foliation has exactly one developing map that continues it from a given base point of the
universal cover. -/
theorem Foliation.existsUnique_isDevelopingMap_of_contMDiff
    (F : Foliation E (restrictions J N) M)
    (hJ : ∀ g : J, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ω fun y : N => g • y) (hp : IsCoveringMap p)
    (hp' : Function.Surjective p) (hφ₁ : φ₁ ∈ F.charts) (he₀ : p e₀ ∈ φ₁.source) :
    ∃! D : M' → N, F.IsDevelopingMap p φ₁ e₀ D :=
  F.existsUnique_isDevelopingMap (GX.eq_of_forall_smul_eq_smul_of_contMDiff hJ) hp hp' hφ₁ he₀

end Analytic

section Structures

variable {J N E M M' G' : Type*} [Group J] [TopologicalSpace N] [MulAction J N]
  [ContinuousConstSMul J N] [TopologicalSpace E] [TopologicalSpace M] [TopologicalSpace M']
  [SimplyConnectedSpace M'] [Group G'] [MulAction G' (E × N)] [T2Space M]
  [SecondCountableTopology M]

/-- Let a group `G'` act on `E × N` through an action of `J` on the second coordinate. The
developing map of a structure on `M` modelled on `E × N` with the group `G'`, followed by the
projection to `N`, is the developing map of the foliation of `M` with the same charts. -/
theorem Foliation.isDevelopingMap_snd_of_structure {S : GX.Structure G' (E × N) M}
    (hG' : ∀ g' : G', ∃ g : J, ∀ z : E × N, (g' • z).2 = g • z.2)
    (hJ : ∀ g h : J, ∀ U : Set N, IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = h • y) → g = h)
    {p : M' → M} {φ₁ : OpenPartialHomeomorph M (E × N)} {e₀ : M'} {D' : M' → E × N}
    (hD' : S.IsDevelopingMap p φ₁ e₀ D') :
    Foliation.IsDevelopingMap (Atlas.toManifold (Foliation.atlasOfStructure S hG')) p φ₁ e₀
      fun e => (D' e).2 :=
  Foliation.isDevelopingMap_toManifold _ hJ hD'.isCoveringMap hD'.surjective hD'.mem_atlas
    hD'.mem_source (hD'.eventually_eq.mono fun e he => by rw [he]) fun e φ hφ he => by
      obtain ⟨g', hg'⟩ := hD'.exists_eventually_eq_smul e φ hφ he
      obtain ⟨g, hg⟩ := hG' g'
      exact ⟨g, hg'.mono fun e' he' => by rw [he', hg]⟩

end Structures

section Examples

/-- The product foliation of `E × N` by the slices `E × {y}` has the projection to `N` as
developing map, when `E × N` is simply connected: it continues the transverse map of the
identity chart. -/
theorem Foliation.isDevelopingMap_snd_product {J N E : Type*} [Group J] [TopologicalSpace N]
    [MulAction J N] [ContinuousConstSMul J N] [TopologicalSpace E] [T2Space (E × N)]
    [SecondCountableTopology (E × N)]
    [SimplyConnectedSpace (E × N)]
    (hJ : ∀ g h : J, ∀ U : Set N, IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = h • y) → g = h)
    (z₀ : E × N) :
    (Foliation.product E (restrictions J N) refl_mem_restrictions).IsDevelopingMap id
      (OpenPartialHomeomorph.refl (E × N)) z₀ Prod.snd :=
  Foliation.isDevelopingMap_toManifold _ hJ GX.isQuotientCoveringMap_id_bot.isCoveringMap
    Function.surjective_id rfl (mem_univ _) (Eventually.of_forall fun _ => rfl)
    fun e φ hφ _ => ⟨1, Eventually.of_forall fun e' => by
      rw [mem_singleton_iff.1 hφ, one_smul]
      rfl⟩

/-- The plane foliated by the horizontal lines, with the translations of the line across the
leaves, has the second coordinate as developing map. -/
theorem isDevelopingMap_snd_plane :
    (Foliation.product ℝ (restrictions (Multiplicative ℝ) ℝ)
      refl_mem_restrictions).IsDevelopingMap id (OpenPartialHomeomorph.refl (ℝ × ℝ)) 0 Prod.snd :=
  Foliation.isDevelopingMap_snd_product GX.rigid_translation 0

/-- The exponential map from the plane onto the punctured plane. -/
noncomputable def expPunctured (z : ℂ) : {z : ℂ // z ≠ 0} :=
  ⟨Complex.exp z, z.exp_ne_zero⟩

/-- The exponential map is the quotient map of the plane by the translations by the multiples of
`2 * π * I`, the universal cover of the punctured plane. -/
theorem isQuotientCoveringMap_expPunctured :
    IsQuotientCoveringMap expPunctured
      (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * Complex.I))) :=
  Complex.isAddQuotientCoveringMap_exp.toMultiplicative

/-- The translation of `ℝ × ℝ` by the image of a period of the exponential map under a real
linear isomorphism `L` of the plane onto `ℝ × ℝ`. -/
noncomputable def periodHom (L : ℂ ≃L[ℝ] ℝ × ℝ) :
    Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * Complex.I)) →*
      Multiplicative (ℝ × ℝ) :=
  AddMonoidHom.toMultiplicative ((L : ℂ →ₗ[ℝ] ℝ × ℝ).toAddMonoidHom.comp
    (AddSubgroup.zmultiples (2 * Real.pi * Complex.I)).subtype)

/-- The structure of the punctured plane modelled on `ℝ × ℝ` with its translations whose charts
are the branches of the logarithm followed by a real linear isomorphism `L` of the plane onto
`ℝ × ℝ`. -/
noncomputable def puncturedPlaneStructure (L : ℂ ≃L[ℝ] ℝ × ℝ) :
    GX.Structure (Multiplicative (ℝ × ℝ)) (ℝ × ℝ) {z : ℂ // z ≠ 0} :=
  GX.Structure.ofDeveloping isQuotientCoveringMap_expPunctured
    L.toHomeomorph.isLocalHomeomorph (periodHom L) fun _ _ => map_add L _ _

/-- A translation of `ℝ × ℝ` acts on the second coordinate by a translation of the line. -/
theorem exists_forall_snd_smul_eq (g' : Multiplicative (ℝ × ℝ)) :
    ∃ g : Multiplicative ℝ, ∀ z : ℝ × ℝ, (g' • z).2 = g • z.2 :=
  ⟨Multiplicative.ofAdd (Multiplicative.toAdd g').2, fun _ => rfl⟩

/-- The foliation of the punctured plane whose leaves are the images, under the exponential
map, of the lines on which the second coordinate of `L` is constant, with the translations of
the line across the leaves. For `L w = (re w, im w)` the leaves are the rays from the origin, and
for `L w = (im w, re w)` the circles about the origin. -/
noncomputable def puncturedPlane (L : ℂ ≃L[ℝ] ℝ × ℝ) :
    Foliation ℝ (restrictions (Multiplicative ℝ) ℝ) {z : ℂ // z ≠ 0} :=
  Atlas.toManifold
    (Foliation.atlasOfStructure (puncturedPlaneStructure L) exists_forall_snd_smul_eq)

/-- Two translations of `ℝ × ℝ` that agree at a point are equal. -/
theorem rigid_translation_prod (g h : Multiplicative (ℝ × ℝ)) (U : Set (ℝ × ℝ)) (_ : IsOpen U)
    (hU : U.Nonempty) (hgh : ∀ x ∈ U, g • x = h • x) : g = h := by
  obtain ⟨x, hx⟩ := hU
  have h1 : Multiplicative.toAdd g + x = Multiplicative.toAdd h + x := hgh x hx
  exact Multiplicative.toAdd.injective (add_right_cancel h1)

/-- The foliation of the punctured plane defined by `L` has the second coordinate of `L` as
developing map on the plane. -/
theorem exists_isDevelopingMap_puncturedPlane (L : ℂ ≃L[ℝ] ℝ × ℝ) :
    ∃ φ₁, (puncturedPlane L).IsDevelopingMap expPunctured φ₁ 0 fun w => (L w).2 := by
  obtain ⟨φ₁, h⟩ := GX.Structure.exists_isDevelopingMap_ofDeveloping rigid_translation_prod
    isQuotientCoveringMap_expPunctured L.toHomeomorph.isLocalHomeomorph (periodHom L)
    (fun _ _ => map_add L _ _) 0
  exact ⟨φ₁, Foliation.isDevelopingMap_snd_of_structure exists_forall_snd_smul_eq
    GX.rigid_translation h⟩

/-- The punctured plane foliated by the rays from the origin has the imaginary part as
developing map on the plane: the leaf through `exp w` is the ray of argument `im w`. -/
theorem exists_isDevelopingMap_puncturedPlane_im :
    ∃ φ₁, (puncturedPlane Complex.equivRealProdCLM).IsDevelopingMap expPunctured φ₁ 0
      Complex.im :=
  exists_isDevelopingMap_puncturedPlane _

/-- The punctured plane foliated by the circles about the origin has the real part as
developing map on the plane: the leaf through `exp w` is the circle of radius `exp (re w)`. -/
theorem exists_isDevelopingMap_puncturedPlane_re :
    ∃ φ₁, (puncturedPlane (Complex.equivRealProdCLM.trans
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ))).IsDevelopingMap expPunctured φ₁ 0 Complex.re :=
  exists_isDevelopingMap_puncturedPlane _

/-- The holonomy of the foliation of the punctured plane by the rays from the origin is not
trivial: a homomorphism for which the imaginary part is equivariant sends the translation by
`2 * π * I`, a generator of the group of the covering, to the translation by `2 * π`. -/
theorem holonomy_im_apply
    {ρ : Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * Complex.I)) →* Multiplicative ℝ}
    (hρ : ∀ (γ : Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * Complex.I))) (w : ℂ),
      (γ • w).im = ρ γ • w.im) :
    ρ (Multiplicative.ofAdd ⟨2 * Real.pi * Complex.I, AddSubgroup.mem_zmultiples _⟩) =
      Multiplicative.ofAdd (2 * Real.pi) := by
  have h := hρ (Multiplicative.ofAdd ⟨2 * Real.pi * Complex.I, AddSubgroup.mem_zmultiples _⟩) 0
  have h1 : (2 * Real.pi * Complex.I + 0 : ℂ).im = Multiplicative.toAdd (ρ (Multiplicative.ofAdd
      ⟨2 * Real.pi * Complex.I, AddSubgroup.mem_zmultiples _⟩)) + (0 : ℂ).im := h
  simp at h1
  exact Multiplicative.toAdd.injective h1.symm

/-- Twice the imaginary part is not a developing map of the foliation of the punctured plane by
the rays from the origin, whatever the chart and the base point: it does not differ from the
imaginary part by a translation. -/
theorem not_isDevelopingMap_puncturedPlane_two_mul_im :
    ¬ ∃ φ₁ e₀, (puncturedPlane Complex.equivRealProdCLM).IsDevelopingMap expPunctured φ₁ e₀
      fun w => 2 * w.im := by
  rintro ⟨φ₁, e₀, h⟩
  obtain ⟨φ₂, h'⟩ := exists_isDevelopingMap_puncturedPlane_im
  obtain ⟨g, hg, -⟩ := h'.existsUnique_forall_eq_smul h
  have h0 : (2 : ℝ) * (0 : ℂ).im = Multiplicative.toAdd g + (0 : ℂ).im := hg 0
  have h1 : (2 : ℝ) * Complex.I.im = Multiplicative.toAdd g + Complex.I.im := hg Complex.I
  simp at h0 h1
  linarith

/-- The imaginary part plus one is not the developing map that continues, from the base point
`0`, the transverse map which the imaginary part continues. -/
theorem not_isDevelopingMap_puncturedPlane_im_add_one
    {φ₁ : OpenPartialHomeomorph {z : ℂ // z ≠ 0} (ℝ × ℝ)}
    (h : (puncturedPlane Complex.equivRealProdCLM).IsDevelopingMap expPunctured φ₁ 0
      Complex.im) :
    ¬ (puncturedPlane Complex.equivRealProdCLM).IsDevelopingMap expPunctured φ₁ 0
      fun w => w.im + 1 := fun h' => by
  have := congrFun (h.eq h') 0
  simp at this

/-- A developing map need not be a local homeomorphism: the imaginary part, the developing map
of the foliation of the punctured plane by the rays from the origin, is not injective near any
point. -/
theorem not_isLocalHomeomorph_im : ¬ IsLocalHomeomorph Complex.im := by
  intro h
  obtain ⟨f, h0, hf⟩ := h 0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (f.open_source.mem_nhds h0)
  have ht : ((ε / 2 : ℝ) : ℂ) ∈ f.source := hball (by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith)
  have h1 : f ((ε / 2 : ℝ) : ℂ) = f 0 := by
    rw [← hf, Complex.ofReal_im, Complex.zero_im]
  have h2 := f.injOn ht h0 h1
  rw [Complex.ofReal_eq_zero] at h2
  linarith

/-- A developing map need not be a local homeomorphism: the punctured plane foliated by the rays
from the origin has the imaginary part as developing map on the plane, and the imaginary part is
not a local homeomorphism. -/
theorem exists_isDevelopingMap_not_isLocalHomeomorph :
    ∃ φ₁ D, (puncturedPlane Complex.equivRealProdCLM).IsDevelopingMap expPunctured φ₁ 0 D ∧
      ¬ IsLocalHomeomorph D := by
  obtain ⟨φ₁, h⟩ := exists_isDevelopingMap_puncturedPlane_im
  exact ⟨φ₁, Complex.im, h, not_isLocalHomeomorph_im⟩

end Examples

end Topology.Pseudogroup
