import Canon.Lemmas.Topology.ClassifyingMap
import Canon.Topology.ClassifyingMap
import Canon.Topology.FiberBundle.UniversalPrincipalBundle
import Canon.Topology.UniversalPrincipalBundle.Sanity

/-!
# Tests of classifying maps of principal bundles

General properties, for a universal principal bundle `π : EG → BG` of a topological group: every
principal bundle over a manifold has a classifying map, two classifying maps of a bundle are
homotopic, isomorphic bundles have homotopic classifying maps, classifying maps pull back along
morphisms of bundles, a bundle is the pull-back of the universal bundle along a classifying map,
two bundles with a common classifying map are isomorphic, and the bundles with a constant
classifying map are the trivial ones.

Examples: the identity of the base classifies a universal bundle, in particular Milnor's bundle
of the group of two elements, which no constant map classifies; for the integers, with the
universal bundle `ℝ → ℝ / ℤ`, the identity of the circle classifies `ℝ → ℝ / ℤ`, and neither the
constant maps nor the inversion of the circle do; for the additive group of the real numbers,
with the line over a point as universal bundle, the constant map classifies every principal
bundle over a manifold, which is therefore trivial.  Nothing is a classifying map with respect
to a bundle that is not universal, nor of a map that is not a principal bundle.  The classifying
maps of bundled principal bundles are the maps of bases of their morphisms into a bundled universal
bundle.
-/

namespace ClassifyingMapSanity

open Set Topology

section Properties

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG BG : Type*}
  [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG} {E M : Type*}
  [TopologicalSpace E] [TopologicalSpace M] [MulAction G E] {p : E → M}

/-- Classifying maps are taken with respect to a universal principal bundle. -/
theorem isUniversalPrincipalBundle_of_isClassifyingMap {γ : C(M, BG)}
    (h : IsPrincipalBundle.IsClassifyingMap G π p γ) : IsUniversalPrincipalBundle G π :=
  h.1

/-- Only a principal bundle has classifying maps. -/
theorem isPrincipalBundle_of_isClassifyingMap {γ : C(M, BG)}
    (h : IsPrincipalBundle.IsClassifyingMap G π p γ) : IsPrincipalBundle G p :=
  h.2.1

/-- The identity of the classifying space is a classifying map of the universal bundle. -/
theorem isClassifyingMap_id (h : IsUniversalPrincipalBundle G π) :
    IsPrincipalBundle.IsClassifyingMap G π π (ContinuousMap.id BG) :=
  h.isClassifyingMap_id

/-- Every principal bundle over a manifold has a classifying map: it has a morphism of bundles
into the universal bundle. -/
theorem exists_isClassifyingMap {n : ℕ} [NeZero n]
    (hM : TopManifold.IsTopologicalManifold n M) (h : IsUniversalPrincipalBundle G π)
    (hp : IsPrincipalBundle G p) : ∃ γ : C(M, BG), IsPrincipalBundle.IsClassifyingMap G π p γ := by
  have h1 := hM.secondCountableTopology
  have h2 := hM.normalSpace
  have h3 := hM.paracompactSpace
  exact h.exists_isClassifyingMap hp

/-- Two classifying maps of a principal bundle over a manifold are homotopic: the homotopy class
of the classifying map does not depend on the morphism of bundles that was chosen. -/
theorem homotopic {n : ℕ} [NeZero n]
    (hM : TopManifold.IsTopologicalManifold n M) {γ₀ γ₁ : C(M, BG)}
    (h₀ : IsPrincipalBundle.IsClassifyingMap G π p γ₀)
    (h₁ : IsPrincipalBundle.IsClassifyingMap G π p γ₁) : γ₀.Homotopic γ₁ := by
  have h1 := hM.secondCountableTopology
  have h2 := hM.normalSpace
  have h3 := hM.paracompactSpace
  exact h₀.homotopic h₁

/-- A classifying map of a principal bundle, composed with the map of bases of a morphism of
bundles into it, is a classifying map of the source bundle: classifying maps pull back. -/
theorem isClassifyingMap_comp {E' M' : Type*} [TopologicalSpace E'] [TopologicalSpace M']
    [MulAction G E'] {p' : E' → M'} {γ : C(M, BG)}
    (hγ : IsPrincipalBundle.IsClassifyingMap G π p γ) (hp' : IsPrincipalBundle G p')
    (Φ : C(E', E)) (hΦ : ∀ (g : G) (e : E'), Φ (g • e) = g • Φ e) (k : C(M', M))
    (hk : ∀ e : E', p (Φ e) = k (p' e)) :
    IsPrincipalBundle.IsClassifyingMap G π p' (γ.comp k) :=
  hγ.comp hp' Φ hΦ k hk

/-- Isomorphic principal bundles over one base have the same classifying maps. -/
theorem isClassifyingMap_of_homeomorph {E' : Type*} [TopologicalSpace E'] [MulAction G E']
    {p' : E' → M} {γ : C(M, BG)} (hγ : IsPrincipalBundle.IsClassifyingMap G π p γ)
    (hp' : IsPrincipalBundle G p') (Φ : E' ≃ₜ E) (hΦ : ∀ (g : G) (e : E'), Φ (g • e) = g • Φ e)
    (hpΦ : ∀ e : E', p (Φ e) = p' e) : IsPrincipalBundle.IsClassifyingMap G π p' γ :=
  hγ.comp hp' ⟨Φ, Φ.continuous⟩ hΦ (ContinuousMap.id M) hpΦ

/-- Isomorphic principal bundles over a manifold have homotopic classifying maps. -/
theorem homotopic_of_homeomorph {n : ℕ} [NeZero n]
    (hM : TopManifold.IsTopologicalManifold n M) {E' : Type*} [TopologicalSpace E']
    [MulAction G E'] {p' : E' → M} {γ γ' : C(M, BG)}
    (hγ : IsPrincipalBundle.IsClassifyingMap G π p γ)
    (hγ' : IsPrincipalBundle.IsClassifyingMap G π p' γ') (Φ : E' ≃ₜ E)
    (hΦ : ∀ (g : G) (e : E'), Φ (g • e) = g • Φ e) (hpΦ : ∀ e : E', p (Φ e) = p' e) :
    γ.Homotopic γ' :=
  homotopic hM (isClassifyingMap_of_homeomorph hγ hγ'.2.1 Φ hΦ hpΦ) hγ'

/-- Two principal bundles over one base with a common classifying map are isomorphic. -/
theorem exists_homeomorph {E₂ : Type*} [TopologicalSpace E₂] [MulAction G E₂] {p₂ : E₂ → M}
    {γ : C(M, BG)}
    (hγ : IsPrincipalBundle.IsClassifyingMap G π p γ)
    (hγ₂ : IsPrincipalBundle.IsClassifyingMap G π p₂ γ) :
    ∃ Φ : E ≃ₜ E₂, (∀ e : E, p₂ (Φ e) = p e) ∧ ∀ (g : G) (e : E), Φ (g • e) = g • Φ e :=
  hγ.exists_homeomorph hγ₂

/-- A principal bundle is the pull-back of the universal bundle along a classifying map `γ`: a
morphism of bundles over `γ`, taken together with the projection, is a homeomorphism of the total
space onto the fibre product of `γ` and `π`. -/
theorem exists_isEmbedding_prodMk {γ : C(M, BG)}
    (hγ : IsPrincipalBundle.IsClassifyingMap G π p γ) :
    ∃ f : C(E, EG), (∀ (g : G) (e : E), f (g • e) = g • f e) ∧
      IsEmbedding (fun e : E => (p e, f e)) ∧
      range (fun e : E => (p e, f e)) = {q : M × EG | γ q.1 = π q.2} :=
  hγ.exists_isEmbedding_prodMk

/-- A principal bundle with a constant classifying map is trivial: its total space has a
continuous map to the group that carries the action of `g` to left multiplication by `g`. -/
theorem exists_continuousMap_smul_of_const {b : BG}
    (hγ : IsPrincipalBundle.IsClassifyingMap G π p (ContinuousMap.const M b)) :
    ∃ τ : C(E, G), ∀ (g : G) (e : E), τ (g • e) = g * τ e :=
  hγ.exists_continuousMap_smul_of_const

/-- A trivial principal bundle is classified by the constant maps. -/
theorem isClassifyingMap_const (h : IsUniversalPrincipalBundle G π) (hp : IsPrincipalBundle G p)
    (τ : C(E, G)) (hτ : ∀ (g : G) (e : E), τ (g • e) = g * τ e) (y : EG) :
    IsPrincipalBundle.IsClassifyingMap G π p (ContinuousMap.const M (π y)) :=
  h.isClassifyingMap_const hp τ hτ y

/-- A product bundle, a space with an equivariant homeomorphism onto `M × G`, is classified by
the constant maps. -/
theorem isClassifyingMap_const_of_homeomorph_prod (h : IsUniversalPrincipalBundle G π)
    (f : E ≃ₜ M × G)
    (hf : ∀ (g : G) (e : E), f (g • e) = ((f e).1, g * (f e).2)) (y : EG) :
    IsPrincipalBundle.IsClassifyingMap G π (fun e => (f e).1) (ContinuousMap.const M (π y)) :=
  h.isClassifyingMap_const (IsPrincipalBundle.of_homeomorph f hf)
    ⟨fun e => (f e).2, continuous_snd.comp f.continuous⟩ (fun g e => congrArg Prod.snd (hf g e)) y

end Properties

section Milnor

/-- The identity of Milnor's classifying space `B G` of a topological group is a classifying map
of Milnor's universal bundle `E G → B G`. -/
theorem isClassifyingMap_id_milnorJoin (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsPrincipalBundle.IsClassifyingMap G (MilnorJoin.proj G) (MilnorJoin.proj G)
      (ContinuousMap.id (MilnorJoin.Base G)) :=
  (IsUniversalPrincipalBundle.milnorJoin_proj G).isClassifyingMap_id

/-- The identity of the classifying space of the group of two elements is a classifying map of
its universal bundle. -/
theorem isClassifyingMap_id_units_int :
    IsPrincipalBundle.IsClassifyingMap ℤˣ (MilnorJoin.proj ℤˣ) (MilnorJoin.proj ℤˣ)
      (ContinuousMap.id (MilnorJoin.Base ℤˣ)) :=
  isClassifyingMap_id_milnorJoin ℤˣ

/-- No constant map is a classifying map of the universal bundle of the group of two elements:
this bundle, whose total space is connected, is not trivial. -/
theorem not_isClassifyingMap_const_units_int (b : MilnorJoin.Base ℤˣ) :
    ¬ IsPrincipalBundle.IsClassifyingMap ℤˣ (MilnorJoin.proj ℤˣ) (MilnorJoin.proj ℤˣ)
      (ContinuousMap.const (MilnorJoin.Base ℤˣ) b) := fun h => by
  have hnt : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  exact IsPrincipalBundle.not_exists_continuousMap_smul h.exists_continuousMap_smul_of_const

end Milnor

section Circle

/-- The identity of the circle is a classifying map of the bundle `ℝ → ℝ / ℤ` of the group of
the integers, with respect to this bundle as universal bundle. -/
theorem isClassifyingMap_id_addCircle :
    IsPrincipalBundle.IsClassifyingMap (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle) (ContinuousMap.id UnitAddCircle) :=
  UnitAddCircle.isUniversalPrincipalBundle_coe.isClassifyingMap_id

/-- No constant map is a classifying map of the bundle `ℝ → ℝ / ℤ`: this bundle is not
trivial. -/
theorem not_isClassifyingMap_const_addCircle (b : UnitAddCircle) :
    ¬ IsPrincipalBundle.IsClassifyingMap (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)
      (ContinuousMap.const UnitAddCircle b) := fun h =>
  UnitAddCircle.not_exists_continuousMap_real_smul h.exists_continuousMap_smul_of_const

/-- The inversion `x ↦ -x` of the circle is not a classifying map of the bundle `ℝ → ℝ / ℤ`: a
continuous map of the line over the inversion carries the translation by `1` to the translation
by `-1`, so it is not equivariant. -/
theorem not_isClassifyingMap_neg_addCircle :
    ¬ IsPrincipalBundle.IsClassifyingMap (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)
      (⟨fun x => -x, continuous_neg⟩ : C(UnitAddCircle, UnitAddCircle)) := by
  rintro ⟨-, -, f, hf, hc⟩
  have hint : ∀ x : ℝ, ∃ m : ℤ, f x + x = m := by
    intro x
    have h1 : ((f x + x : ℝ) : UnitAddCircle) = 0 := by
      have h2 : ((f x : ℝ) : UnitAddCircle) = -(x : UnitAddCircle) := hc x
      rw [AddCircle.coe_add, h2, neg_add_cancel]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h1
    exact ⟨m, by rw [← hm]; simp⟩
  have hone : f (1 + 0) = 1 + f 0 :=
    hf (Multiplicative.ofAdd ⟨1, AddSubgroup.mem_zmultiples 1⟩) 0
  obtain ⟨m, hm⟩ := hint 0
  have hk : ContinuousOn (fun x : ℝ => f x + x) (Icc 0 1) :=
    (f.continuous.add continuous_id).continuousOn
  have hmem : (m : ℝ) + 1 / 2 ∈ Icc (f 0 + 0) (f 1 + 1) := by
    rw [add_zero] at hone hm
    rw [add_zero, hone, hm]
    constructor <;> linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc zero_le_one hk hmem
  obtain ⟨m', hm'⟩ := hint x
  have h3 : (m' : ℝ) = m + 1 / 2 := by rw [← hm', ← hx]
  have h4 : (2 * m' : ℤ) = 2 * m + 1 := by
    have h5 : ((2 * m' : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h5
  omega

end Circle

section Line

/-- With the line over a point as universal bundle of the additive group of the real numbers,
the constant map is a classifying map of every principal bundle over a manifold. -/
theorem isClassifyingMap_const_real {n : ℕ} [NeZero n] {M E : Type*} [TopologicalSpace M]
    [TopologicalSpace E] [MulAction (Multiplicative ℝ) E] {p : E → M}
    (hM : TopManifold.IsTopologicalManifold n M) (hp : IsPrincipalBundle (Multiplicative ℝ) p) :
    IsPrincipalBundle.IsClassifyingMap (Multiplicative ℝ)
      (fun _ : Multiplicative ℝ => PUnit.unit.{1}) p (ContinuousMap.const M PUnit.unit) := by
  obtain ⟨γ, hγ⟩ := exists_isClassifyingMap hM IsUniversalPrincipalBundle.real_over_point hp
  exact hγ

/-- Every principal bundle for the additive group of the real numbers over a manifold is
trivial. -/
theorem exists_continuousMap_smul_real {n : ℕ} [NeZero n] {M E : Type*} [TopologicalSpace M]
    [TopologicalSpace E] [MulAction (Multiplicative ℝ) E] {p : E → M}
    (hM : TopManifold.IsTopologicalManifold n M) (hp : IsPrincipalBundle (Multiplicative ℝ) p) :
    ∃ τ : C(E, Multiplicative ℝ), ∀ (g : Multiplicative ℝ) (e : E), τ (g • e) = g * τ e :=
  exists_continuousMap_smul_of_const (isClassifyingMap_const_real hM hp)

end Line

section NonExamples

/-- The group of two elements over a point is not a universal bundle, so nothing is a classifying
map with respect to it, not even the identity of the point for this bundle itself. -/
theorem not_isClassifyingMap_units_int_punit :
    ¬ IsPrincipalBundle.IsClassifyingMap ℤˣ (fun _ : ℤˣ => PUnit.unit.{1})
      (fun _ : ℤˣ => PUnit.unit.{1}) (ContinuousMap.id PUnit.{1}) := fun h =>
  IsUniversalPrincipalBundle.not_units_int_over_point h.1

/-- The identity map of the line, on which the additive group of the real numbers acts by
translations, is not a principal bundle, so it has no classifying map, although the line maps
equivariantly to the universal bundle over a point. -/
theorem not_isClassifyingMap_id_real (γ : C(Multiplicative ℝ, PUnit.{1})) :
    ¬ IsPrincipalBundle.IsClassifyingMap (Multiplicative ℝ)
      (fun _ : Multiplicative ℝ => PUnit.unit.{1}) (id : Multiplicative ℝ → Multiplicative ℝ)
      γ := fun h => by
  have h1 : Multiplicative.ofAdd (1 : ℝ) * 1 = 1 := h.2.1.map_smul (Multiplicative.ofAdd 1) 1
  rw [mul_one] at h1
  exact one_ne_zero (α := ℝ) (congrArg Multiplicative.toAdd h1)

end NonExamples

section Bundled

universe u

/-- The maps of bases of the morphisms from a bundled principal bundle `P` into a
bundled universal bundle `U` are the classifying maps of its
projection with respect to the projection of `U` onto the space of orbits, when the right action
`p · g` of the group on the total space of `P` is turned into the left action `g • p = p · g⁻¹`. -/
theorem principalBundle_isClassifyingMap_iff {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : UniversalPrincipalBundle G) {M : Type*}
    [TopologicalSpace M] (P : PrincipalBundle.{u} G M) (γ : C(M, U.base)) :
    (∃ φ : C(P.E, U.E), (∀ p, U.proj (φ p) = γ (P.proj p)) ∧
        ∀ (g : G) p, φ (MulOpposite.op g • p) = g⁻¹ • φ p) ↔
      @IsPrincipalBundle.IsClassifyingMap G _ _ _ U.E (Quotient (MulAction.orbitRel G U.E)) _ _ _
        (Quotient.mk _) P.E M _ _ (MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom) P.proj
        γ := by
  let _ : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
  have hsmul : ∀ (g : G) (p : P.E), g • p = MulOpposite.op g⁻¹ • p := fun _ _ => rfl
  have hP : IsPrincipalBundle G P.proj := by
    intro b
    obtain ⟨e, hb, he⟩ := P.exists_trivialization b
    refine ⟨e, hb, fun p hp g => ?_⟩
    have h1 : P.proj (g • p) = P.proj p := P.proj_smul _ p
    have h2 : g • p ∈ e.source := e.mem_source.2 (by rw [h1]; exact e.mem_source.1 hp)
    refine ⟨h2, Prod.ext ?_ (he p hp g⁻¹)⟩
    change (e (g • p)).1 = (e p).1
    rw [e.coe_fst h2, e.coe_fst hp, h1]
  constructor
  · rintro ⟨φ, hφ, hφg⟩
    refine ⟨IsUniversalPrincipalBundle.of_universalPrincipalBundle U, hP, φ, fun g p => ?_, hφ⟩
    rw [hsmul, hφg, inv_inv]
  · rintro ⟨-, -, φ, hφg, hφ⟩
    refine ⟨φ, hφ, fun g p => ?_⟩
    have h1 := hφg g⁻¹ p
    rwa [hsmul, inv_inv] at h1

end Bundled

end ClassifyingMapSanity
