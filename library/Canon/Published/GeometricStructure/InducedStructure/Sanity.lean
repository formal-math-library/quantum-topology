import Canon.Geometry.GX.DevelopingMap.Sanity
import Canon.Geometry.GX.Structure.Sanity
import Canon.Published.GeometricStructure.InducedStructure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Covering.Quotient

/-!
# Tests for induced `(G, X)`-structures

Properties: every local homeomorphism into a `(G, X)`-manifold induces exactly one structure; the
identity induces the given structure, and a composition of local homeomorphisms the successive ones.
The structure pulled back along a local homeomorphism `D` into the model space consists of the
charts that are `D` followed by an element of the group near each point. An equivariant local
homeomorphism from a covering to the model space defines exactly one structure on the base, and the
developing map of a structure gives this structure back.

Examples: the universal covering of the circle by the line induces the structure of the line, and
the exponential function pulls back to the line an affine structure that is not the usual one.
Non-example: the doubling map of the line does not preserve the structure given by the translations,
although it preserves the one given by the dilations.
-/

namespace Published.GeometricStructure

open Topology GX

section Properties

variable {G X M N P : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]
  [TopologicalSpace N] [TopologicalSpace P]

/-- The structure induced by a local homeomorphism `f`: its charts agree near each point with a
chart of the target composed with `f` and followed by an element of `G`. -/
def pullback (S : Structure G X M) {f : N → M} (hf : IsLocalHomeomorph f) : Structure G X N where
  atlas := {φ | ∀ ψ ∈ S.atlas, ∀ x ∈ φ.source, f x ∈ ψ.source →
    ∃ g : G, ∀ᶠ y in 𝓝 x, φ y = g • ψ (f y)}
  exists_mem_atlas x := by
    obtain ⟨e, hx, rfl⟩ := hf x
    obtain ⟨ψ, hψ, hxψ⟩ := S.exists_mem_atlas (e x)
    refine ⟨e.trans ψ, fun χ hχ y hy hyχ => ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source] at hy
      obtain ⟨g, hg⟩ := S.compatible χ hχ ψ hψ (e y) ⟨hyχ, hy.2⟩
      exact ⟨g, (e.continuousAt hy.1).eventually hg⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hx, hxψ⟩
  compatible φ hφ χ hχ x hx := by
    obtain ⟨ψ, hψ, hxψ⟩ := S.exists_mem_atlas (f x)
    obtain ⟨g, hg⟩ := hφ ψ hψ x hx.1 hxψ
    obtain ⟨h, hh⟩ := hχ ψ hψ x hx.2 hxψ
    refine ⟨h * g⁻¹, ?_⟩
    filter_upwards [hg, hh] with y hy hy'
    rw [hy, hy', mul_smul, inv_smul_smul]
  maximal φ hφ ψ hψ x hx hxψ := by
    obtain ⟨e, hxe, rfl⟩ := hf x
    refine hφ (e.trans ψ) (fun χ hχ y hy hyχ => ?_) x ⟨hx, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source] at hy
      obtain ⟨g, hg⟩ := S.compatible χ hχ ψ hψ (e y) ⟨hyχ, hy.2⟩
      exact ⟨g, (e.continuousAt hy.1).eventually hg⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hxe, hxψ⟩

/-- A structure is induced by `f` exactly when it is the structure `pullback`. -/
theorem isInduced_iff_eq_pullback {T : Structure G X N} {S : Structure G X M} {f : N → M}
    (hf : IsLocalHomeomorph f) : IsInduced T S hf ↔ T = pullback S hf := by
  constructor
  · intro h
    refine Structure.eq_of_atlas_subset fun φ hφ ψ hψ x hx hxψ => ?_
    obtain ⟨g, hg⟩ := h x φ hφ hx ψ hψ hxψ
    exact ⟨g⁻¹, hg.mono fun y hy => by rw [hy, inv_smul_smul]⟩
  · rintro rfl x φ hφ hx ψ hψ hxψ
    obtain ⟨g, hg⟩ := hφ ψ hψ x hx hxψ
    exact ⟨g⁻¹, hg.mono fun y hy => by rw [hy, inv_smul_smul]⟩

/-- **Induced structures.** A local homeomorphism into a `(G, X)`-manifold induces exactly one
`(G, X)`-structure on its source. -/
theorem existsUnique_isInduced (S : Structure G X M) {f : N → M} (hf : IsLocalHomeomorph f) :
    ∃! T : Structure G X N, IsInduced T S hf :=
  ⟨pullback S hf, (isInduced_iff_eq_pullback hf).2 rfl,
    fun _ h => (isInduced_iff_eq_pullback hf).1 h⟩

/-- The identity induces the given structure and no other one. -/
theorem isInduced_refl_iff {T S : Structure G X M} :
    IsInduced T S (Homeomorph.refl M).isLocalHomeomorph ↔ T = S := by
  have hS : IsInduced S S (Homeomorph.refl M).isLocalHomeomorph :=
    fun x φ hφ hx ψ hψ hxψ => S.compatible φ hφ ψ hψ x ⟨hx, hxψ⟩
  refine ⟨fun h => (existsUnique_isInduced S _).unique h hS, ?_⟩
  rintro rfl
  exact hS

/-- Inducing structures is transitive. -/
theorem IsInduced.comp {U : Structure G X P} {T : Structure G X N} {S : Structure G X M} {f : N → M}
    {h : P → N} {hf : IsLocalHomeomorph f} {hh : IsLocalHomeomorph h} (hT : IsInduced T S hf)
    (hU : IsInduced U T hh) : IsInduced U S (hf.comp hh) := by
  intro x φ hφ hx ψ hψ hxψ
  obtain ⟨χ, hχ, hxχ⟩ := T.exists_mem_atlas (h x)
  obtain ⟨g, hg⟩ := hT (h x) χ hχ hxχ ψ hψ hxψ
  obtain ⟨k, hk⟩ := hU x φ hφ hx χ hχ hxχ
  refine ⟨g * k, ?_⟩
  filter_upwards [hh.continuous.continuousAt.eventually hg, hk] with y hy hy'
  rw [Function.comp_apply, hy, hy', mul_smul]

/-- **Structures pulled back from the model space.** A structure on `N` is induced by a local
homeomorphism `D : N → X` into the model space exactly when each of its charts is, near each point
of its domain, `D` followed by the action of an element of `G`. -/
theorem isInduced_model_iff {T : Structure G X N} {D : N → X} (hD : IsLocalHomeomorph D) :
    IsInduced T (Structure.model G X) hD ↔
      ∀ φ ∈ T.atlas, ∀ x ∈ φ.source, ∃ g : G, ∀ᶠ y in 𝓝 x, φ y = g • D y := by
  constructor
  · intro h φ hφ x hx
    obtain ⟨g, hg⟩ := h x φ hφ hx _ (Structure.refl_mem_atlas_model G X) (Set.mem_univ _)
    exact ⟨g⁻¹, hg.mono fun y hy => by rw [← inv_smul_smul g (φ y), ← hy]; rfl⟩
  · intro h x φ hφ hx ψ hψ hxψ
    obtain ⟨g, hg⟩ := h φ hφ x hx
    obtain ⟨k, hk⟩ := (Structure.mem_atlas_model_iff G X ψ).1 hψ (D x) hxψ
    refine ⟨k * g⁻¹, ?_⟩
    filter_upwards [hg, hD.continuous.continuousAt.eventually hk] with y hy hy'
    rw [hy, hy', mul_smul, inv_smul_smul]

end Properties

section DevelopingPair

variable {G X M E Γ : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]
  [TopologicalSpace E] [Group Γ] [MulAction Γ E]

/-- Let `p : E → M` be a covering with group `Γ` and let `D : E → X` be a local homeomorphism that
is equivariant for a homomorphism `ρ : Γ → G`. Then each point of `M` lies in the domain of a
homeomorphism `φ` between open subsets of `M` and of `X` for which `φ ∘ p` is, near each point over
the domain, `D` followed by an element of `G`. -/
theorem exists_chart_of_equivariant {p : E → M} (hp : IsQuotientCoveringMap p Γ) {D : E → X}
    (hD : IsLocalHomeomorph D) {ρ : Γ →* G} (hρ : ∀ (γ : Γ) (e : E), D (γ • e) = ρ γ • D e)
    (x : M) : ∃ φ : OpenPartialHomeomorph M X,
      (∀ e : E, p e ∈ φ.source → ∃ g : G, ∀ᶠ e' in 𝓝 e, φ (p e') = g • D e') ∧ x ∈ φ.source := by
  obtain ⟨e, rfl⟩ := hp.surjective x
  obtain ⟨a, hea, hpa⟩ := hp.isCoveringMap.isLocalHomeomorph e
  obtain ⟨b, heb, hDb⟩ := hD e
  refine ⟨a.symm.trans b, fun e' he' => ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source] at he'
    have hsource : a.symm (p e') ∈ a.source := a.map_target he'.1
    obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1
      (show p (a.symm (p e')) = p e' by rw [hpa]; exact a.right_inv (hpa ▸ he'.1))
    refine ⟨ρ γ, ?_⟩
    have := hp.toContinuousConstSMul
    have hev : ∀ᶠ e'' in 𝓝 e', γ • e'' ∈ a.source :=
      (continuous_const_smul γ).continuousAt.preimage_mem_nhds
        (a.open_source.mem_nhds (by simpa only [hγ] using hsource))
    filter_upwards [hev] with e'' he''
    rw [OpenPartialHomeomorph.trans_apply, ← hρ, ← hDb, ← hp.map_smul γ, hpa, a.left_inv he'']
  · rw [OpenPartialHomeomorph.trans_source, hpa]
    exact ⟨a.map_source hea, by simpa only [Set.mem_preimage, a.left_inv hea] using heb⟩

/-- The structure on `M` defined by a local homeomorphism `D : E → X` on a covering `p : E → M` with
group `Γ` that is equivariant for a homomorphism `ρ : Γ → G`: its charts are, composed with `p`,
near each point `D` followed by an element of `G`. -/
def ofDevelopingPair {p : E → M} (hp : IsQuotientCoveringMap p Γ) {D : E → X}
    (hD : IsLocalHomeomorph D) {ρ : Γ →* G} (hρ : ∀ (γ : Γ) (e : E), D (γ • e) = ρ γ • D e) :
    Structure G X M where
  atlas := {φ | ∀ e : E, p e ∈ φ.source → ∃ g : G, ∀ᶠ e' in 𝓝 e, φ (p e') = g • D e'}
  exists_mem_atlas := exists_chart_of_equivariant hp hD hρ
  compatible φ hφ ψ hψ x hx := by
    obtain ⟨e, rfl⟩ := hp.surjective x
    obtain ⟨g, hg⟩ := hφ e hx.1
    obtain ⟨h, hh⟩ := hψ e hx.2
    refine ⟨h * g⁻¹, ?_⟩
    rw [← hp.isCoveringMap.isLocalHomeomorph.map_nhds_eq, Filter.eventually_map]
    filter_upwards [hg, hh] with y hy hy'
    rw [hy, hy', mul_smul, inv_smul_smul]
  maximal φ hφ e he := by
    obtain ⟨ψ, hψ, heψ⟩ := exists_chart_of_equivariant hp hD hρ (p e)
    obtain ⟨g, hg⟩ := hφ ψ hψ (p e) ⟨he, heψ⟩
    obtain ⟨h, hh⟩ := hψ e heψ
    refine ⟨g * h, ?_⟩
    filter_upwards [hp.continuous.continuousAt.eventually hg, hh] with y hy hy'
    rw [hy, hy', mul_smul]

/-- **Developing pairs.** A local homeomorphism `D : E → X` on a covering `p : E → M`, equivariant
for a homomorphism from the group of the covering to `G`, defines exactly one structure on `M`: the
one from which `p` induces the structure that `D` pulls back from the model space. -/
theorem existsUnique_exists_isInduced {p : E → M} (hp : IsQuotientCoveringMap p Γ) {D : E → X}
    (hD : IsLocalHomeomorph D) {ρ : Γ →* G} (hρ : ∀ (γ : Γ) (e : E), D (γ • e) = ρ γ • D e) :
    ∃! S : Structure G X M, ∃ U : Structure G X E,
      IsInduced U S hp.isCoveringMap.isLocalHomeomorph ∧ IsInduced U (Structure.model G X) hD := by
  refine ⟨ofDevelopingPair hp hD hρ, ?_, ?_⟩
  · obtain ⟨U, hU, -⟩ := existsUnique_isInduced (ofDevelopingPair hp hD hρ)
      hp.isCoveringMap.isLocalHomeomorph
    refine ⟨U, hU, (isInduced_model_iff _).2 fun φ hφ e he => ?_⟩
    obtain ⟨ψ, hψ, heψ⟩ := (ofDevelopingPair hp hD hρ).exists_mem_atlas (p e)
    obtain ⟨g, hg⟩ := hU e φ hφ he ψ hψ heψ
    obtain ⟨k, hk⟩ := hψ e heψ
    refine ⟨g⁻¹ * k, ?_⟩
    filter_upwards [hg, hk] with y hy hy'
    rw [mul_smul, ← hy', hy, inv_smul_smul]
  · rintro S ⟨U, hUS, hUD⟩
    refine Structure.eq_of_atlas_subset fun φ hφ e he => ?_
    obtain ⟨ψ, hψ, heψ⟩ := U.exists_mem_atlas e
    obtain ⟨g, hg⟩ := hUS e ψ hψ heψ φ hφ he
    obtain ⟨k, hk⟩ := (isInduced_model_iff _).1 hUD ψ hψ e heψ
    refine ⟨g * k, ?_⟩
    filter_upwards [hg, hk] with y hy hy'
    rw [hy, hy', mul_smul]

end DevelopingPair

section DevelopingMap

variable {G X M E : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]
  [TopologicalSpace M] [TopologicalSpace E] [SimplyConnectedSpace E]

/-- **Developing maps.** The covering and the developing map induce the same structure on the
universal cover: the first from the manifold, the second from the model space. -/
theorem exists_isInduced_of_isDevelopingMap {S : Structure G X M} {p : E → M}
    {φ₁ : OpenPartialHomeomorph M X} {e₀ : E} {D : E → X} (h : S.IsDevelopingMap p φ₁ e₀ D) :
    ∃ U : Structure G X E, IsInduced U S h.isCoveringMap.isLocalHomeomorph ∧
      IsInduced U (Structure.model G X) h.isLocalHomeomorph := by
  obtain ⟨U, hU, -⟩ := existsUnique_isInduced S h.isCoveringMap.isLocalHomeomorph
  refine ⟨U, hU, (isInduced_model_iff _).2 fun φ hφ e he => ?_⟩
  obtain ⟨ψ, hψ, heψ⟩ := S.exists_mem_atlas (p e)
  obtain ⟨g, hg⟩ := hU e φ hφ he ψ hψ heψ
  obtain ⟨k, hk⟩ := h.exists_eventually_eq_smul e ψ hψ heψ
  refine ⟨g⁻¹ * k⁻¹, ?_⟩
  filter_upwards [hg, hk] with y hy hy'
  rw [hy', hy, mul_smul, inv_smul_smul, inv_smul_smul]

end DevelopingMap

section Examples

/-- The universal covering `x ↦ e^{ix}` of the circle induces on the line its own structure for the
group of translations. -/
theorem isInduced_circle_exp :
    IsInduced (Structure.model (Multiplicative ℝ) ℝ) Structure.circle
      Circle.isCoveringMap_exp.isLocalHomeomorph := by
  have hexp := Circle.isCoveringMap_exp.isLocalHomeomorph
  intro x φ hφ hx ψ hψ hxψ
  obtain ⟨g, hg⟩ := (Structure.mem_atlas_model_iff _ _ _).1 hφ x hx
  obtain ⟨a, ha⟩ := Structure.exists_eventually_of_mem_atlas_circle hψ hxψ
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ha.self_of_nhds
  obtain ⟨e, hxe, he⟩ := hexp x
  have hψc : ContinuousAt (fun y => a + ψ (Circle.exp y) - m * (2 * Real.pi)) x :=
    (continuousAt_const.add ((ψ.continuousAt hxψ).comp hexp.continuous.continuousAt)).sub
      continuousAt_const
  have hxψe : a + ψ (Circle.exp x) - m * (2 * Real.pi) = x := by rw [hm]; ring
  refine ⟨Multiplicative.ofAdd (m * (2 * Real.pi) - a - g.toAdd), ?_⟩
  filter_upwards [hg, hexp.continuous.continuousAt.eventually ha, e.open_source.mem_nhds hxe,
    hψc.preimage_mem_nhds (e.open_source.mem_nhds (by rwa [hxψe]))] with y hy hy' hye hyψe
  have key : a + ψ (Circle.exp y) - m * (2 * Real.pi) = y := by
    refine e.injOn hyψe hye ?_
    rw [← he]
    exact (Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩).trans hy'
  rw [hy]
  change ψ (Circle.exp y) = m * (2 * Real.pi) - a - g.toAdd + (g.toAdd + y)
  linarith

/-- The doubling map of the line does not preserve the structure given by the translations. -/
theorem not_isInduced_doubling (hf : IsLocalHomeomorph doubling) :
    ¬ IsInduced (Structure.model (Multiplicative ℝ) ℝ) (Structure.model (Multiplicative ℝ) ℝ)
      hf := by
  intro h
  refine Structure.doubling_notMem_atlas_model
    ((Structure.mem_atlas_model_iff _ _ _).2 fun x _ => ?_)
  obtain ⟨g, hg⟩ := (isInduced_model_iff _).1 h _ (Structure.refl_mem_atlas_model _ _) x
    (Set.mem_univ _)
  exact ⟨g⁻¹, hg.mono fun y hy => by rw [← inv_smul_smul g (doubling y), ← hy]; rfl⟩

/-- The doubling map of the line is a local homeomorphism and preserves the structure given by the
dilations. -/
theorem exists_isInduced_doubling_units : ∃ hf : IsLocalHomeomorph doubling,
    IsInduced (Structure.model ℝˣ ℝ) (Structure.model ℝˣ ℝ) hf := by
  refine ⟨(Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isLocalHomeomorph,
    (isInduced_model_iff _).2 fun φ hφ x hx => ?_⟩
  obtain ⟨g, hg⟩ := (Structure.mem_atlas_model_iff _ _ _).1 hφ x hx
  refine ⟨g * (Units.mk0 2 two_ne_zero)⁻¹, hg.mono fun y hy => ?_⟩
  rw [hy, mul_smul]
  exact congrArg (g • ·) (inv_smul_smul (Units.mk0 (2 : ℝ) two_ne_zero) y).symm

/-- The structure for the group of dilations that the exponential function pulls back to the line
is not the structure of the line itself: it is the affine structure of the positive half-line. -/
theorem not_isInduced_exp :
    ¬ IsInduced (Structure.model ℝˣ ℝ) (Structure.model ℝˣ ℝ)
      Real.isOpenEmbedding_exp.isLocalHomeomorph := by
  intro h
  obtain ⟨g, hg⟩ := (isInduced_model_iff _).1 h _ (Structure.refl_mem_atlas_model _ _) 0
    (Set.mem_univ _)
  have h0 : (0 : ℝ) = g * Real.exp 0 := hg.self_of_nhds
  rw [Real.exp_zero, mul_one] at h0
  exact g.ne_zero h0.symm

end Examples

end Published.GeometricStructure
