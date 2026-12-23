import Canon.Topology.UniversalPrincipalBundle
import Canon.Topology.FiberBundle.UniversalPrincipalBundle
import Canon.Topology.MilnorJoin
import Canon.Topology.PrincipalBundle
import Canon.Lemmas.Topology.ClassifyingMap
import Canon.Lemmas.Topology.NumerableBundle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Separation.Connected

/-!
# Tests for universal principal bundles

Examples: Milnor's bundle `E G → B G` of a topological group, the real line over the circle for the
translations by integers, and a contractible group over a point. Properties: a universal principal
bundle is a principal bundle with contractible total space, and over a paracompact normal base these
are all of them; the action is free and continuous, the fibres are the orbits, the projection is an
open quotient map; two bases are homotopy equivalent; for the trivial group the base is
contractible; the numerable bundled universal bundles `UniversalPrincipalBundle` are universal
principal bundles over their spaces of orbits. Non-examples: a group of two elements over a point,
the identity map of a nontrivial group, a point with the trivial action of a nontrivial group, the
real line over its quotient by the translations by rational numbers, which is not locally trivial,
and a principal bundle with contractible total space that has no numerable trivialising cover.
-/

namespace IsUniversalPrincipalBundle

universe u v w

section Properties

/-- A universal principal bundle is a principal bundle: every point of the base lies in the
base set of an equivariant local trivialisation. -/
theorem isPrincipalBundle {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type w} {B : Type v} [TopologicalSpace Y] [TopologicalSpace B] [MulAction G Y] {ξ : Y → B}
    (h : IsUniversalPrincipalBundle G ξ) : IsPrincipalBundle G ξ := by
  obtain ⟨⟨ι, ρ, e, he⟩, -⟩ := h
  intro b
  obtain ⟨i, hi⟩ := ρ.exists_pos (Set.mem_univ b)
  exact ⟨e i, (he i).1 (subset_tsupport _ (Function.mem_support.2 hi.ne')), (he i).2⟩

/-- The total space of a universal principal bundle is contractible. -/
theorem contractibleSpace {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type w} {B : Type v} [TopologicalSpace Y] [TopologicalSpace B] [MulAction G Y] {ξ : Y → B}
    (h : IsUniversalPrincipalBundle G ξ) : ContractibleSpace Y :=
  h.2.2.2.2

/-- The bases of two universal principal bundles of one group are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_base {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Y Y' : Type w} {B B' : Type v} [TopologicalSpace Y]
    [TopologicalSpace Y'] [TopologicalSpace B] [TopologicalSpace B'] [MulAction G Y]
    [MulAction G Y'] {ξ : Y → B} {ξ' : Y' → B'} (h : IsUniversalPrincipalBundle G ξ)
    (h' : IsUniversalPrincipalBundle G ξ') : Nonempty (ContinuousMap.HomotopyEquiv B B') :=
  h'.nonempty_homotopyEquiv h

/-- The group acts freely on the total space of a universal principal bundle. -/
theorem eq_one_of_smul_eq {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type w} {B : Type v} [TopologicalSpace Y] [TopologicalSpace B] [MulAction G Y] {ξ : Y → B}
    (h : IsUniversalPrincipalBundle G ξ) {g : G} {y : Y} (hg : g • y = y) : g = 1 :=
  h.isPrincipalBundle.eq_one_of_smul_eq hg

/-- The projection of a universal principal bundle is invariant under the action. -/
theorem map_smul {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Y : Type w}
    {B : Type v} [TopologicalSpace Y] [TopologicalSpace B] [MulAction G Y] {ξ : Y → B}
    (h : IsUniversalPrincipalBundle G ξ) (g : G) (y : Y) : ξ (g • y) = ξ y :=
  h.isPrincipalBundle.map_smul g y

/-- The action of the group on the total space of a universal principal bundle is continuous,
although the definition does not ask it: the equivariant local trivialisations carry it to the
multiplication of the group. -/
theorem continuous_smul {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type w} {B : Type v} [TopologicalSpace Y] [TopologicalSpace B] [MulAction G Y] {ξ : Y → B}
    (h : IsUniversalPrincipalBundle G ξ) : Continuous fun p : G × Y => p.1 • p.2 :=
  h.isPrincipalBundle.continuousSMul.continuous_smul

/-- Two points of the total space of a universal principal bundle over one point of the base
differ by a unique element of the group: each fibre is one free orbit. -/
theorem existsUnique_smul_eq {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type w} {B : Type v} [TopologicalSpace Y] [TopologicalSpace B] [MulAction G Y] {ξ : Y → B}
    (h : IsUniversalPrincipalBundle G ξ) {y y' : Y} (hy : ξ y = ξ y') : ∃! g : G, g • y = y' := by
  obtain ⟨g, rfl⟩ := h.isPrincipalBundle.exists_smul_eq hy
  refine ⟨g, rfl, fun g' hg' => ?_⟩
  have h1 : (g⁻¹ * g') • y = y := by rw [mul_smul, hg', inv_smul_smul]
  exact inv_mul_eq_one.1 (h.eq_one_of_smul_eq h1) |>.symm

/-- The projection of a universal principal bundle is an open quotient map: the base is the
space of orbits. -/
theorem isOpenQuotientMap {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type w} {B : Type v} [TopologicalSpace Y] [TopologicalSpace B] [MulAction G Y] {ξ : Y → B}
    (h : IsUniversalPrincipalBundle G ξ) : IsOpenQuotientMap ξ :=
  h.isPrincipalBundle.isOpenQuotientMap

/-- A principal bundle over a paracompact normal base with contractible total space is a
universal principal bundle: every open cover of such a base is numerable. -/
theorem of_isPrincipalBundle {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Y : Type w} {B : Type v} [TopologicalSpace Y] [TopologicalSpace B] [MulAction G Y] {ξ : Y → B}
    [NormalSpace B] [ParacompactSpace B] [ContractibleSpace Y] (h : IsPrincipalBundle G ξ) :
    IsUniversalPrincipalBundle G ξ := by
  obtain ⟨ρ, e, he⟩ := h.exists_partitionOfUnity_trivialization
  exact ⟨⟨B, ρ, e, he⟩, fun g y => h.eq_one_of_smul_eq, fun y y' => h.apply_eq_iff,
    h.isOpenQuotientMap.isQuotientMap, inferInstance⟩

/-- Over a paracompact normal base, the universal principal bundles are the principal bundles
with contractible total space. -/
theorem iff_isPrincipalBundle_and_contractibleSpace {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Y : Type w} {B : Type v} [TopologicalSpace Y] [TopologicalSpace B]
    [MulAction G Y] {ξ : Y → B} [NormalSpace B] [ParacompactSpace B] :
    IsUniversalPrincipalBundle G ξ ↔ IsPrincipalBundle G ξ ∧ ContractibleSpace Y :=
  ⟨fun h => ⟨h.isPrincipalBundle, h.contractibleSpace⟩, fun h =>
    have := h.2
    of_isPrincipalBundle h.1⟩

/-- For the trivial group the base of a universal principal bundle is contractible: the
projection is a homeomorphism. -/
theorem contractibleSpace_base {G : Type u} [Group G] [Subsingleton G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Y : Type w} {B : Type v} [TopologicalSpace Y] [TopologicalSpace B]
    [MulAction G Y] {ξ : Y → B} (h : IsUniversalPrincipalBundle G ξ) : ContractibleSpace B := by
  have hinj : Function.Injective ξ := by
    intro y y' hy
    obtain ⟨g, rfl⟩ := h.isPrincipalBundle.exists_smul_eq hy
    rw [Subsingleton.elim g 1, one_smul]
  have := h.contractibleSpace
  exact ((isHomeomorph_iff_isQuotientMap_injective.2
    ⟨h.isOpenQuotientMap.isQuotientMap, hinj⟩).homeomorph ξ).symm.contractibleSpace

/-- A universal principal bundle of the bundled kind, a contractible free `G`-space whose orbit
map has a numerable cover by equivariant trivialisations, is a universal principal bundle over
its space of orbits. -/
theorem of_universalPrincipalBundle {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : UniversalPrincipalBundle G) :
    IsUniversalPrincipalBundle G (Quotient.mk (MulAction.orbitRel G P.E)) := by
  obtain ⟨ρ, hρ⟩ := P.isNumerable
  have hmk : ∀ (g : G) (y : P.E), Quotient.mk (MulAction.orbitRel G P.E) (g • y) =
      Quotient.mk _ y := fun g y => Quotient.sound (MulAction.mem_orbit y g)
  refine ⟨⟨_, ρ, fun i => i.1, fun i => ⟨hρ i, fun y hy g => ?_⟩⟩, P.free, fun y y' => ?_,
    isQuotientMap_quotient_mk', inferInstance⟩
  · have hy' : Quotient.mk (MulAction.orbitRel G P.E) y ∈ i.1.baseSet := i.1.mem_source.1 hy
    have hgy : Quotient.mk (MulAction.orbitRel G P.E) (g • y) ∈ i.1.baseSet := by
      rw [hmk]; exact hy'
    refine ⟨i.1.mem_source.2 hgy, Prod.ext ?_ ?_⟩
    · exact (i.1.coe_fst' hgy).trans ((hmk g y).trans (i.1.coe_fst' hy').symm)
    · have h2 : (i.1 (g⁻¹⁻¹ • y)).2 = (i.1 y).2 * g⁻¹ := i.2 y hy g⁻¹
      rwa [inv_inv] at h2
  · refine ⟨fun hq => ?_, fun ⟨g, hg⟩ => hg ▸ (hmk g y).symm⟩
    obtain ⟨g, (hg : g • y' = y)⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hq)
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

end Properties

section Examples

/-- Milnor's bundle `E G → B G` of a topological group is a universal principal bundle: the
standard construction of the classifying space. -/
theorem milnorJoin_proj (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    IsUniversalPrincipalBundle G (MilnorJoin.proj G) := by
  obtain ⟨ρ, e, he⟩ := MilnorJoin.exists_partitionOfUnity_trivialization (G := G)
  exact ⟨⟨_, ρ, e, he⟩, fun g x => MilnorJoin.eq_one_of_smul_eq,
    fun x y => MilnorJoin.proj_eq_proj_iff.trans
      ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
        fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩,
    MilnorJoin.isPrincipalBundle_proj.isOpenQuotientMap.isQuotientMap, inferInstance⟩

/-- A group with continuous inversion, acting on itself by left multiplication, is a universal
principal bundle over a point exactly when it is contractible. -/
theorem self_iff_contractibleSpace (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsUniversalPrincipalBundle G (fun _ : G => PUnit.unit.{v + 1}) ↔ ContractibleSpace G :=
  iff_isPrincipalBundle_and_contractibleSpace.trans <| and_iff_right <|
    IsPrincipalBundle.of_homeomorph (Homeomorph.punitProd G).symm fun _ _ => rfl

/-- The additive group of the real numbers is a universal principal bundle over a point. -/
theorem real_over_point :
    IsUniversalPrincipalBundle (Multiplicative ℝ) (fun _ : Multiplicative ℝ => PUnit.unit.{1}) :=
  (self_iff_contractibleSpace _).2 (inferInstanceAs (ContractibleSpace ℝ))

/-- The universal covering `ℝ → ℝ / ℤ` of the circle is a universal principal bundle for the
group of the translations by integers: the circle is a classifying space of the integers. -/
theorem addCircle_coe :
    IsUniversalPrincipalBundle (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      ((↑) : ℝ → UnitAddCircle) :=
  of_isPrincipalBundle
    ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _).isPrincipalBundle

end Examples

section NonExamples

/-- The group of two elements over a point is not a universal principal bundle, although it is
a principal bundle: the total space is not contractible. -/
theorem not_units_int_over_point :
    ¬ IsUniversalPrincipalBundle ℤˣ (fun _ : ℤˣ => PUnit.unit.{1}) := by
  rw [self_iff_contractibleSpace]
  intro h
  have : Subsingleton ℤˣ := PreconnectedSpace.trivial_of_discrete
  exact absurd (Subsingleton.elim (1 : ℤˣ) (-1)) (by decide)

/-- The identity map of a nontrivial group acting on itself by left multiplication is not a
universal principal bundle, even when the group is contractible: it is not invariant. -/
theorem not_id (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Nontrivial G] :
    ¬ IsUniversalPrincipalBundle G (id : G → G) := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h1 : g * 1 = 1 := h.map_smul g 1
  exact hg (by simpa using h1)

/-- A point with the trivial action of a nontrivial group is not a universal principal bundle
over itself, although it is contractible: the action is not free. -/
theorem not_point (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Nontrivial G] :
    ¬ IsUniversalPrincipalBundle G (fun _ : PUnit.{w + 1} => PUnit.unit.{v + 1}) := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (h.eq_one_of_smul_eq (g := g) (y := PUnit.unit) rfl)

/-- The translations of the real line by the rational numbers are not a universal principal
bundle over the space of orbits, although the action is free, the real line is contractible and
the orbit map is a quotient map: the orbit map is not locally trivial. -/
theorem not_real_mod_rat :
    ¬ IsUniversalPrincipalBundle (Multiplicative (Rat.castHom ℝ).toAddMonoidHom.range)
      (QuotientAddGroup.mk : ℝ → ℝ ⧸ (Rat.castHom ℝ).toAddMonoidHom.range) := by
  intro h
  obtain ⟨e, he, hequiv⟩ := h.isPrincipalBundle (QuotientAddGroup.mk 0)
  have h0 : (0 : ℝ) ∈ e.source := e.mem_source.2 he
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_source 0 h0
  -- the second coordinate of the trivialisation, as a real number, is constant on the ball
  let f : ℝ → ℝ := fun y => ((e y).2.toAdd : ℝ)
  have he' : ContinuousOn e (Metric.ball 0 ε) := e.toOpenPartialHomeomorph.continuousOn.mono hball
  have hf : ContinuousOn f (Metric.ball 0 ε) :=
    (continuous_subtype_val.comp (continuous_toAdd.comp continuous_snd)).comp_continuousOn he'
  have hord : (f '' Metric.ball 0 ε).OrdConnected :=
    isPreconnected_iff_ordConnected.1 ((convex_ball (0 : ℝ) ε).isPreconnected.image f hf)
  have hconst : ∀ y ∈ Metric.ball (0 : ℝ) ε, f y = f 0 := by
    intro y hy
    by_contra hne
    obtain ⟨r, hr, hr1, hr2⟩ := exists_irrational_btwn (min_lt_max.2 hne)
    obtain ⟨z, -, hz⟩ := hord.uIcc_subset (Set.mem_image_of_mem f hy)
      (Set.mem_image_of_mem f (Metric.mem_ball_self hε)) ⟨hr1.le, hr2.le⟩
    obtain ⟨q, hq⟩ := (e z).2.toAdd.2
    exact hr ⟨q, hq.trans hz⟩
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  let g : Multiplicative (Rat.castHom ℝ).toAddMonoidHom.range := Multiplicative.ofAdd ⟨q, q, rfl⟩
  have hg : g • (0 : ℝ) = q := add_zero _
  have h1 : f (g • (0 : ℝ)) = f 0 - q := by
    simp only [f, (hequiv 0 h0 g).2]
    rfl
  have h2 : f (g • (0 : ℝ)) = f 0 := by
    rw [hg]
    exact hconst _ (by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hq0.le]; exact hqε)
  rw [h2] at h1
  exact hq0.ne' (by linarith)

open Filter Topology in
/-- The integers act on the plane without its closed third quadrant by
`n • (x, y) = (2ⁿ x, 2⁻ⁿ y)`. The orbit map is a principal bundle with contractible total space,
but not a universal principal bundle: no continuous function on the base separates the orbits of
`(1, 0)` and `(0, 1)`, and no trivialisation contains both, so that no trivialising cover is
numerable. -/
theorem exists_isPrincipalBundle_not :
    ∃ _ : MulAction (Multiplicative ℤ) {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2},
      (∀ (n : ℤ) (p : {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2}),
        (Multiplicative.ofAdd n • p).1 = (2 ^ n * p.1.1, 2 ^ (-n) * p.1.2)) ∧
      IsPrincipalBundle (Multiplicative ℤ) (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ)
        {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2})) ∧
      ContractibleSpace {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} ∧
      ¬ IsUniversalPrincipalBundle (Multiplicative ℤ) (Quotient.mk
        (MulAction.orbitRel (Multiplicative ℤ) {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2})) := by
  have h2 (n : ℤ) : (0 : ℝ) < 2 ^ n := zpow_pos two_pos n
  let act : MulAction (Multiplicative ℤ) {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} :=
    { smul := fun g p => ⟨(2 ^ g.toAdd * p.1.1, 2 ^ (-g.toAdd) * p.1.2),
        p.2.imp (mul_pos (h2 _)) (mul_pos (h2 _))⟩
      one_smul := fun p => Subtype.ext (Prod.ext (one_mul p.1.1) (one_mul p.1.2))
      mul_smul := fun g g' p => Subtype.ext <| Prod.ext
        (show (2 : ℝ) ^ (g.toAdd + g'.toAdd) * p.1.1 = _ by
          rw [zpow_add₀ two_ne_zero, mul_assoc]; rfl)
        (show (2 : ℝ) ^ (-(g.toAdd + g'.toAdd)) * p.1.2 = _ by
          rw [neg_add, zpow_add₀ two_ne_zero, mul_assoc]; rfl) }
  have hcs : ContinuousConstSMul (Multiplicative ℤ) {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} :=
    ⟨fun g => Continuous.subtype_mk (by fun_prop) _⟩
  -- a number in `(1/2, 2)` that is a power of two is one
  have hpow (n : ℤ) {a x : ℝ} (hx : x ∈ Set.Ioo (2 / 3 * a) (4 / 3 * a))
      (hx' : 2 ^ n * x ∈ Set.Ioo (2 / 3 * a) (4 / 3 * a)) : n = 0 := by
    have ha : 0 < a := by linarith [hx.1.trans hx.2]
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 : (2 : ℝ) ^ n < 2 ^ (1 : ℤ) :=
      lt_of_mul_lt_mul_right (by linarith [hx.1, hx'.2]) hx0.le
    have h3 : (2 : ℝ) ^ (-1 : ℤ) < 2 ^ n :=
      lt_of_mul_lt_mul_right (by norm_num; linarith [hx.2, hx'.1]) hx0.le
    have h4 := (zpow_lt_zpow_iff_right₀ one_lt_two).1 h1
    have h5 := (zpow_lt_zpow_iff_right₀ one_lt_two).1 h3
    omega
  have hq : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ)
      {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2})) (Multiplicative ℤ) :=
    { isQuotientMap_quotient_mk', hcs with
      apply_eq_iff_mem_orbit := Quotient.eq
      disjoint := by
        rintro ⟨⟨x, y⟩, hx | hy⟩
        · refine ⟨{p | p.1.1 ∈ Set.Ioo (2 / 3 * x) (4 / 3 * x)},
            (isOpen_Ioo.preimage (by fun_prop)).mem_nhds ?_, ?_⟩
          · have hx' : 0 < x := hx
            exact ⟨by change _ < x; linarith, by change x < _; linarith⟩
          · rintro g ⟨_, ⟨p, hp, rfl⟩, hp'⟩
            exact hpow g.toAdd hp hp'
        · refine ⟨{p | p.1.2 ∈ Set.Ioo (2 / 3 * y) (4 / 3 * y)},
            (isOpen_Ioo.preimage (by fun_prop)).mem_nhds ?_, ?_⟩
          · have hy' : 0 < y := hy
            exact ⟨by change _ < y; linarith, by change y < _; linarith⟩
          · rintro g ⟨_, ⟨p, hp, rfl⟩, hp'⟩
            exact neg_eq_zero.1 (hpow (-g.toAdd) hp hp') }
  refine ⟨act, fun n p => rfl, hq.isPrincipalBundle, ?_, ?_⟩
  · have hstar : StarConvex ℝ ((1, 1) : ℝ × ℝ) {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} := by
      rintro ⟨x, y⟩ hxy s t hs ht hst
      have key {a : ℝ} (ha : 0 < a) : 0 < s * 1 + t * a := by
        rcases hs.eq_or_lt with rfl | hs'
        · rw [zero_add] at hst
          simpa [hst] using ha
        · have := mul_nonneg ht ha.le
          linarith
      exact hxy.imp key key
    exact hstar.contractibleSpace ⟨(1, 1), Or.inl one_pos⟩
  · rintro ⟨⟨ι, ρ, e, he⟩, -⟩
    let ξ := Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2})
    have hξ : Continuous ξ := continuous_quotient_mk'
    -- the points `(2⁻ᵏ, 1)` and their translates `(1, 2⁻ᵏ)`
    let a : {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} := ⟨(0, 1), Or.inr one_pos⟩
    let b : {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} := ⟨(1, 0), Or.inl one_pos⟩
    let p (k : ℕ) : {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} := ⟨((1 / 2) ^ k, 1), Or.inr one_pos⟩
    let q (k : ℕ) : {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2} := ⟨(1, (1 / 2) ^ k), Or.inl one_pos⟩
    have hpq (k : ℕ) : Multiplicative.ofAdd (k : ℤ) • p k = q k := Subtype.ext <| Prod.ext
      (show (2 : ℝ) ^ (k : ℤ) * (1 / 2) ^ k = 1 by
        rw [zpow_natCast, ← mul_pow, mul_one_div_cancel two_ne_zero, one_pow])
      (show (2 : ℝ) ^ (-(k : ℤ)) * 1 = (1 / 2) ^ k by
        rw [mul_one, zpow_neg, zpow_natCast, one_div, inv_pow])
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)
    have hp : Tendsto p atTop (𝓝 a) :=
      tendsto_subtype_rng.2 (hlim.prodMk_nhds tendsto_const_nhds)
    have hqb : Tendsto q atTop (𝓝 b) :=
      tendsto_subtype_rng.2 (tendsto_const_nhds.prodMk_nhds hlim)
    have hξpq (k : ℕ) : ξ (q k) = ξ (p k) := hpq k ▸ hq.map_smul _
    -- a continuous function on the base has the same value at the orbits of `a` and `b`
    obtain ⟨i, hi⟩ := ρ.exists_pos (Set.mem_univ (ξ a))
    have hab : ρ i (ξ a) = ρ i (ξ b) :=
      tendsto_nhds_unique (((ρ i).continuous.comp hξ).continuousAt.tendsto.comp hp)
        ((((ρ i).continuous.comp hξ).continuousAt.tendsto.comp hqb).congr
          fun k => congrArg (ρ i) (hξpq k))
    have ha : a ∈ (e i).source := (e i).mem_source.2
      ((he i).1 (subset_tsupport _ (Function.mem_support.2 hi.ne')))
    have hb : b ∈ (e i).source := (e i).mem_source.2
      ((he i).1 (subset_tsupport _ (Function.mem_support.2 (hab ▸ hi.ne'))))
    -- the second coordinates of the trivialisation are constant near `a` and near `b`
    have hconst {x : {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2}} {u : ℕ → {p : ℝ × ℝ | 0 < p.1 ∨ 0 < p.2}}
        (hx : x ∈ (e i).source) (hu : Tendsto u atTop (𝓝 x)) :
        ∀ᶠ k in atTop, (e i (u k)).2 = (e i x).2 :=
      (((continuous_snd.continuousAt.comp ((e i).continuousAt hx)).tendsto.comp hu).eventually
        ((isOpen_discrete {(e i x).2}).mem_nhds rfl))
    obtain ⟨k, hk⟩ := (((hconst ha hp).and (hconst hb hqb)).and
      (hp.eventually ((e i).open_source.mem_nhds ha))).exists_forall_of_atTop
    have hstep (l : ℕ) (hl : k ≤ l) :
        (e i b).2 = (e i a).2 * (Multiplicative.ofAdd (l : ℤ))⁻¹ := by
      rw [← (hk l hl).1.1, ← (hk l hl).1.2, ← hpq, ((he i).2 _ (hk l hl).2 _).2]
    have hcontra := mul_left_cancel ((hstep k le_rfl).symm.trans (hstep (k + 1) k.le_succ))
    exact k.succ_ne_self
      (Int.natCast_inj.1 (Multiplicative.ofAdd.injective (inv_injective hcontra))).symm

end NonExamples

end IsUniversalPrincipalBundle
