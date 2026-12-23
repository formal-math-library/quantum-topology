/-
Tests for the skein module of a marked surface.
-/
import Canon.Skein.Muller
import Canon.Skein.Stated
import Canon.Skein.TangleMonoid
import Canon.Lemmas.Skein.ClaspedTeardrop
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.MullerEnds
import Canon.Lemmas.Skein.MarkedHalfPlane
import Canon.Lemmas.Skein.VerticalTangle
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Skein.MullerSkein` and `Skein.MullerSkein.mk`

* Properties: isotopic tangles have the same class; the three defining relations hold between
  classes; the class of a formal combination of tangles is the combination of their classes; the
  classes of tangles span the module; the module has the universal property of the
  quotient: a function on tangles that respects isotopy and the three relations extends to a
  unique linear map.  A kink is removed at the cost of the factor `-q³`, or `-q⁻³` for the other
  kink; a crossing one of whose smoothings has a trivial arc is removed at the cost of the
  factor `q`, or `q⁻¹` for the other smoothing.  A trivial arc is a component of the larger
  tangle and not of the smaller one, and its two ends lie over one connected component of the
  set of marked points: over one marked point when the marked points are isolated, as in the
  source.  Then the two ends are different ends of the larger tangle, with a gap between them,
  every end point of the larger tangle that is not on the smaller one lies over this marked
  point, and the vertical segment between the two ends does not meet the smaller tangle.
  The module is a quotient of the skein module of tangles with ends over the marked
  points, and it is that module when there are no marked points.  Stacking one tangle above
  another gives an associative bilinear product with unit the class of the empty tangle.
* Real examples, in the half-plane with the two marked boundary points `(0, 0)` and `(0, 1)`,
  the tangles being given by explicit sets of points: the teardrop, an arc leaving and reaching
  the first marked point, is a trivial arc, so its class is zero; the U-turn, an arc joining the
  two marked points, has a non-zero class when `q + q⁻¹ = 1`, and so has the empty tangle, for
  instance over the integers modulo `3` at `q = -1`; the class of the trivial knot, a flat
  annulus, is `-(q² + q⁻²)` times the class of the empty tangle.
* A real skein triple, in the half-plane with the four marked boundary points `(0, -10)`,
  `(0, -8)`, `(0, 9)`, `(0, 11)` and its standard orientation: two arcs with ends over the marked
  points which cross once over the point `(1, 0)`, and the two smoothings of the crossing, form a
  skein triple.  The three tangles are given by explicit sets of points, unions of ribbons over
  explicit curves: the upper strand runs in the direction `(1, 1)`, the lower one in the
  direction `(-1, 1)`, and the smoothing whose class carries the coefficient `q` passes the
  crossing point on the sides `x₀ < 1` and `x₀ > 1`, so it joins each end of the upper strand to
  the end of the lower strand that comes next clockwise.  When `q + q⁻¹ = 1` the three classes
  are not zero, so that both terms of the skein relation are needed.
* A real crossing next to a marked point, in the half-plane with the three marked boundary
  points `(0, -10)`, `(0, -8)`, `(0, 9)`: the same crossing, given by explicit sets of points,
  with two of its four ends over the marked point `(0, 9)`.  Its second smoothing is the union of
  a tangle and a trivial arc, so the class of the crossing is `q` times the class of its first
  smoothing.  This is how the skein relation and the trivial arc relation give a relation
  between tangles which differ next to a marked point, of the kind of the boundary skein relation
  of Muller, which is not among the defining relations here.
* The disc matters, in the half-plane with the three marked boundary points `(0, 0)`, `(0, -1)`,
  `(0, 9)`: the teardrop at `(0, 0)` clasped with an arc from `(0, -1)` to `(0, 9)`, both given
  by explicit sets of points, is not a trivial arc next to that arc, although its two ends lie
  over one marked point and the vertical segment between them does not meet the arc.
* Things that fail: the U-turn is not a trivial arc; no tangle is the union of itself with a
  trivial arc; without marked points there is no trivial arc; the clasped teardrop is not a
  trivial arc; the smoothings of the crossing do not pass over the crossing point.
-/

namespace Skein.MullerSanity

open scoped Manifold ContDiff
open Set

/-! ### Properties -/

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

/-- Isotopic tangles have the same class. -/
theorem mk_eq_of_isotopic {T T' : MarkedTangle I P} (h : T.IsotopicB T') :
    MullerSkein.mk o P R q T = MullerSkein.mk o P R q T' :=
  MullerSkein.mk_eq_of_isotopic o P R q h

/-- The skein relation `T₊ = q T₀ + q⁻¹ T∞` holds between the classes of a skein triple. -/
theorem skein_relation {Tp T0 Ti : MarkedTangle I P}
    (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) :
    MullerSkein.mk o P R q Tp =
      (q : R) • MullerSkein.mk o P R q T0 + ((q⁻¹ : Rˣ) : R) • MullerSkein.mk o P R q Ti :=
  MullerSkein.mk_skein o P R q h

/-- The trivial loop relation `T ⊔ O = -(q² + q⁻²) T` holds between classes. -/
theorem trivial_loop_relation {T T' : MarkedTangle I P}
    (h : StatedTangle.IsTrivialLoopUnion o T T') :
    MullerSkein.mk o P R q T' =
      -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) • MullerSkein.mk o P R q T) :=
  MullerSkein.mk_trivialLoop o P R q h

/-- The trivial arc relation: the class of a tangle with a trivial arc is zero. -/
theorem trivial_arc_relation {T T' : MarkedTangle I P} (h : T.IsContractibleArcUnion T') :
    MullerSkein.mk o P R q T' = 0 :=
  MullerSkein.mk_contractibleArc o P R q h

/-- A crossing whose `∞`-smoothing has a trivial arc is removed at the cost of the factor `q`:
if `T₊`, `T₀`, `T∞` form a skein triple and `T∞` is the union of a tangle with a trivial arc,
then the class of `T₊` is `q` times the class of `T₀`. -/
theorem mk_eq_smul_of_isContractibleArcUnion_infty {Tp T0 Ti T : MarkedTangle I P}
    (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) (hT : T.IsContractibleArcUnion Ti) :
    MullerSkein.mk o P R q Tp = (q : R) • MullerSkein.mk o P R q T0 := by
  rw [skein_relation o P R q h, trivial_arc_relation o P R q hT, smul_zero, add_zero]

/-- A crossing whose `0`-smoothing has a trivial arc is removed at the cost of the factor
`q⁻¹`: if `T₊`, `T₀`, `T∞` form a skein triple and `T₀` is the union of a tangle with a trivial
arc, then the class of `T₊` is `q⁻¹` times the class of `T∞`. -/
theorem mk_eq_smul_of_isContractibleArcUnion_zero {Tp T0 Ti T : MarkedTangle I P}
    (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) (hT : T.IsContractibleArcUnion T0) :
    MullerSkein.mk o P R q Tp = ((q⁻¹ : Rˣ) : R) • MullerSkein.mk o P R q Ti := by
  rw [skein_relation o P R q h, trivial_arc_relation o P R q hT, smul_zero, zero_add]

/-- The framing relation: a kink is removed at the cost of the factor `-q³`.  If `T₊`, `T₀`,
`T∞` form a skein triple and `T₀` is the union of a trivial loop and a tangle isotopic to `T∞`,
then the class of `T₊` is `-q³` times the class of `T∞`. -/
theorem mk_eq_neg_pow_three_smul {Tp T0 Ti T : MarkedTangle I P}
    (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) (hO : StatedTangle.IsTrivialLoopUnion o T T0)
    (hT : T.IsotopicB Ti) :
    MullerSkein.mk o P R q Tp = -((q : R) ^ 3 • MullerSkein.mk o P R q Ti) := by
  have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  rw [skein_relation o P R q h, trivial_loop_relation o P R q hO, mk_eq_of_isotopic o P R q hT,
    smul_neg, smul_smul, ← neg_smul, ← add_smul, ← neg_smul]
  congr 1
  linear_combination (-((q⁻¹ : Rˣ) : R)) * hq

/-- The framing relation for the other kink: if `T₊`, `T₀`, `T∞` form a skein triple and `T∞` is
the union of a trivial loop and a tangle isotopic to `T₀`, then the class of `T₊` is `-q⁻³`
times the class of `T₀`. -/
theorem mk_eq_neg_inv_pow_three_smul {Tp T0 Ti T : MarkedTangle I P}
    (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) (hO : StatedTangle.IsTrivialLoopUnion o T Ti)
    (hT : T.IsotopicB T0) :
    MullerSkein.mk o P R q Tp = -(((q⁻¹ : Rˣ) : R) ^ 3 • MullerSkein.mk o P R q T0) := by
  have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  rw [skein_relation o P R q h, trivial_loop_relation o P R q hO, mk_eq_of_isotopic o P R q hT,
    smul_neg, smul_smul, ← neg_smul, ← add_smul, ← neg_smul]
  congr 1
  linear_combination (-(q : R)) * hq

/-- The classes of `P`-tangles span the skein module of the marked surface. -/
theorem span_range_mk : Submodule.span R (Set.range (MullerSkein.mk o P R q)) = ⊤ :=
  MullerSkein.span_range_mk o P R q

/-- The class of a formal linear combination of isotopy classes of tangles is the linear
combination of the classes of the tangles. -/
theorem quotient_mk_eq_linearCombination (f : StatedTangle.Class I P Unit → MullerSkein o P R q)
    (hf : ∀ T, f (Quot.mk _ T) = MullerSkein.mk o P R q T) (c : StatedTangle.Class I P Unit →₀ R) :
    (Submodule.Quotient.mk c : MullerSkein o P R q) = Finsupp.linearCombination R f c := by
  have key : (mullerSubmodule o P R q).mkQ = Finsupp.linearCombination R f := by
    refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
    induction t using Quot.ind with
    | mk T =>
      exact (hf T).symm.trans ((one_smul R _).symm.trans
        (Finsupp.linearCombination_single R (v := f) (1 : R) (Quot.mk _ T)).symm)
  exact congrArg (fun F => F c) key

/-- Two linear maps on the skein module which agree on the classes of tangles are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module R M] {F G : MullerSkein o P R q →ₗ[R] M}
    (h : ∀ T, F (MullerSkein.mk o P R q T) = G (MullerSkein.mk o P R q T)) : F = G :=
  LinearMap.ext_on_range (span_range_mk o P R q) h

/-- The universal property of the skein module of a marked surface: a function on `P`-tangles
with values in an `R`-module which respects isotopy, the skein relation, the trivial loop
relation and the trivial arc relation extends to a linear map on the skein module. -/
theorem exists_lift {M : Type*} [AddCommGroup M] [Module R M] (f : MarkedTangle I P → M)
    (hiso : ∀ T T' : MarkedTangle I P, T.IsotopicB T' → f T = f T')
    (hskein : ∀ Tp T0 Ti : MarkedTangle I P, StatedTangle.IsSkeinTriple o Tp T0 Ti →
      f Tp = (q : R) • f T0 + ((q⁻¹ : Rˣ) : R) • f Ti)
    (hloop : ∀ T T' : MarkedTangle I P, StatedTangle.IsTrivialLoopUnion o T T' →
      f T' = -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) • f T))
    (harc : ∀ T T' : MarkedTangle I P, T.IsContractibleArcUnion T' → f T' = 0) :
    ∃ F : MullerSkein o P R q →ₗ[R] M, ∀ T, F (MullerSkein.mk o P R q T) = f T :=
  MullerSkein.exists_lift o P R q f hiso hskein hloop harc

omit [FiniteDimensional ℝ E] in
/-- The tangle without the trivial arc is contained in the tangle with it. -/
theorem subset_of_isContractibleArcUnion {T T' : MarkedTangle I P}
    (h : T.IsContractibleArcUnion T') : T.1.1 ⊆ T'.1.1 := by
  obtain ⟨n, m, c, a, σ, j, D, -, hT', hT, -⟩ := h
  rw [congrArg Prod.fst hT, congrArg Prod.fst hT']
  exact sdiff_subset

omit [FiniteDimensional ℝ E] in
/-- No tangle is the union of itself with a trivial arc: the arc is a component of the larger
tangle and not of the smaller one. -/
theorem not_isContractibleArcUnion_self (T : MarkedTangle I P) :
    ¬T.IsContractibleArcUnion T := by
  rintro ⟨n, m, c, a, σ, j, D, -, hT', hT, -⟩
  have h1 : a j (0, 0) ∈ T.1.1 := by
    rw [congrArg Prod.fst hT']
    exact HalfPlaneBand.arc_mem_bandSystemSet c a j
      ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  rw [congrArg Prod.fst hT] at h1
  exact h1.2 ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩, rfl⟩

/-- The trivial arc relation in the setting of the source.  When the marked points are isolated,
a tangle `T'` which is the union of a tangle `T` and a trivial arc has class zero, and the two
ends of the arc lie over one marked point `x`, at two different heights `h₀ < h₁`.  The points
`(x, h₀)` and `(x, h₁)` are end points of `T'`, on two different ends: some point of the vertical
segment between them is not on `T'`.  They are the ends of the arc: every end point of `T'`
which is not on `T` lies over `x`.  And the vertical segment between them, which bounds the disc
of the arc together with the arc, does not meet `T`: no other end lies between the two ends of
the arc. -/
theorem trivial_arc_over_marked_point [T2Space S] (hP : ∀ x ∈ P, connectedComponentIn P x = {x})
    {T T' : MarkedTangle I P} (h : T.IsContractibleArcUnion T') :
    MullerSkein.mk o P R q T' = 0 ∧
      ∃ x ∈ P, ∃ h₀ h₁ : ℝ, h₀ < h₁ ∧ (x, h₀) ∈ T'.1.2 () ∧ (x, h₁) ∈ T'.1.2 () ∧
        (∃ t ∈ Ioo h₀ h₁, (x, t) ∉ T'.1.1) ∧ (∀ p ∈ T'.1.2 (), p ∉ T.1.1 → p.1 = x) ∧
        ∀ t ∈ Icc h₀ h₁, (x, t) ∉ T.1.1 := by
  refine ⟨trivial_arc_relation o P R q h, ?_⟩
  obtain ⟨n, m, c, a, σ, j, D, hca, hT', hT, hD, htop, hside, -, hdisj⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbot : ContinuousOn (fun t : ℝ => D (t, 0)) (Icc 0 1) :=
    hD.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop) fun t ht => ⟨ht, h0⟩
  have hcont : ContinuousOn (fun t : ℝ => (D (t, 0)).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn hbot
  have hsub : (fun t : ℝ => (D (t, 0)).1) '' Icc 0 1 ⊆ P := by
    rintro _ ⟨t, ht, rfl⟩
    exact (htop t ht).2
  have hmem := (isPreconnected_Icc.image _ hcont).subset_connectedComponentIn
    (mem_image_of_mem _ h0) hsub
  have hx0 : (a j (0, 0)).1 ∈ P := (hca.2.1 j 0 (Or.inl rfl) 0 hz).1
  simp only [(hside 0 h0).1] at hmem
  rw [hP _ hx0] at hmem
  have hfoot : ∀ t ∈ Icc (0 : ℝ) 1, (D (t, 0)).1 = (a j (0, 0)).1 := fun t ht =>
    hmem (mem_image_of_mem _ ht)
  have hx : (a j (1, 0)).1 = (a j (0, 0)).1 := by
    rw [← (hside 0 h0).2]
    exact hfoot 1 h1
  have hne : (a j (0, 0)).2 ≠ (a j (1, 0)).2 := by
    intro e
    have := (hca.1.2.2.2.1 j j (0, 0) ⟨h0, hz⟩ (1, 0) ⟨h1, hz⟩ (Prod.ext hx.symm e)).2
    exact zero_ne_one (congrArg Prod.fst this)
  have m0 : ((a j (0, 0)).1, (a j (0, 0)).2) ∈ T'.1.2 () := by
    rw [congrArg Prod.snd hT']
    exact ⟨j, 0, hz, Or.inl ⟨rfl, rfl⟩⟩
  have m1 : ((a j (0, 0)).1, (a j (1, 0)).2) ∈ T'.1.2 () := by
    rw [congrArg Prod.snd hT', ← hx]
    exact ⟨j, 0, hz, Or.inr ⟨rfl, rfl⟩⟩
  have hgap : ∃ t ∈ uIcc (a j (0, 0)).2 (a j (1, 0)).2, t ≠ (a j (0, 0)).2 ∧
      t ≠ (a j (1, 0)).2 ∧ ((a j (0, 0)).1, t) ∉ T'.1.1 := by
    obtain ⟨t, ht, hnot⟩ := hca.exists_notMem_between (e := (j, false)) (e' := (j, true))
      (by simp) hx
    rw [congrArg Prod.fst hT']
    refine ⟨t, ht, ?_, ?_, hnot⟩
    · rintro rfl
      exact hnot (HalfPlaneBand.arc_mem_bandSystemSet c a j ⟨h0, hz⟩)
    · rintro rfl
      refine hnot ?_
      have := HalfPlaneBand.arc_mem_bandSystemSet c a j (p := (1, 0)) ⟨h1, hz⟩
      rwa [show a j (1, 0) = ((a j (0, 0)).1, (a j (1, 0)).2) from Prod.ext hx rfl] at this
  have hends : ∀ p ∈ T'.1.2 (), p ∉ T.1.1 → p.1 = (a j (0, 0)).1 := by
    intro p hp hpT
    rw [congrArg Prod.snd hT'] at hp
    rw [congrArg Prod.fst hT] at hpT
    obtain ⟨j', s, hs, hp⟩ := hp
    have key : ∀ t' ∈ ({0, 1} : Set ℝ), p = a j' (t', s) → p.1 = (a j (0, 0)).1 := by
      intro t' ht' hpe
      have hrect : (t', s) ∈ bandRect := by
        refine ⟨?_, hs⟩
        rcases ht' with rfl | rfl
        · exact h0
        · exact h1
      have hpB : p ∈ bandSystemSet c a := hpe ▸ HalfPlaneBand.arc_mem_bandSystemSet c a j' hrect
      obtain ⟨p', hp', hpe'⟩ := not_not.1 fun hn => hpT ⟨hpB, hn⟩
      obtain ⟨rfl, -⟩ := hca.1.2.2.2.1 j j' p' hp' (t', s) hrect (hpe'.trans hpe)
      rw [hpe, (hca.2.1 j t' ht' s hs).2]
      rcases ht' with rfl | rfl
      · rfl
      · exact hx
    rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
    · exact key 0 (Or.inl rfl) hp.symm
    · exact key 1 (Or.inr rfl) hp.symm
  have hseg : ∀ t ∈ uIcc (a j (0, 0)).2 (a j (1, 0)).2, ((a j (0, 0)).1, t) ∉ T.1.1 := by
    intro t ht hmemT
    have hg : ContinuousOn (fun t : ℝ => (D (t, 0)).2) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuous_snd.comp_continuousOn hbot
    have hsubset := intermediate_value_uIcc hg
    simp only [(hside 0 h0).1, (hside 0 h0).2] at hsubset
    obtain ⟨u, hu, rfl⟩ := hsubset ht
    rw [uIcc_of_le zero_le_one] at hu
    refine (Set.disjoint_left.1 hdisj) ⟨(u, 0), ⟨hu, h0⟩, rfl⟩ ?_
    rw [show D (u, 0) = ((a j (0, 0)).1, (D (u, 0)).2) from Prod.ext (hfoot u hu) rfl]
    exact hmemT
  obtain ⟨t, ht, ht0, ht1, hnot⟩ := hgap
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [uIcc_of_le hlt.le] at ht
    refine ⟨(a j (0, 0)).1, hx0, (a j (0, 0)).2, (a j (1, 0)).2, hlt, m0, m1,
      ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩, hnot⟩, hends,
      fun t ht => ?_⟩
    exact hseg t (by rwa [uIcc_of_le hlt.le])
  · rw [uIcc_of_ge hlt.le] at ht
    refine ⟨(a j (0, 0)).1, hx0, (a j (1, 0)).2, (a j (0, 0)).2, hlt, m1, m0,
      ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht1), lt_of_le_of_ne ht.2 ht0⟩, hnot⟩, hends,
      fun t ht => ?_⟩
    exact hseg t (by rwa [uIcc_of_ge hlt.le])

omit [FiniteDimensional ℝ E] in
/-- A tangle with a trivial arc has two ends over one connected component of the set of marked
points: the set of its end points over that component is not connected. -/
theorem exists_not_isPreconnected_ends [T2Space S] {T T' : MarkedTangle I P}
    (h : T.IsContractibleArcUnion T') :
    ∃ x : S, ¬IsPreconnected {p | p ∈ T'.1.2 () ∧ p.1 ∈ connectedComponentIn P x} := by
  obtain ⟨x, hx⟩ := not_forall.1 h.not_hasSimpleEnds
  refine ⟨x, fun hpre => hx ?_⟩
  have he : {p | p ∈ T'.endPoints ∧ p.1 ∈ connectedComponentIn P x} =
      {p | p ∈ T'.1.2 () ∧ p.1 ∈ connectedComponentIn P x} := by
    ext p
    exact and_congr_left fun _ => ⟨fun ⟨_, hl⟩ => hl, fun hl => ⟨(), hl⟩⟩
  rw [he]
  exact hpre

omit [FiniteDimensional ℝ E] in
/-- The notion of the source: when the marked points are isolated, a tangle with a trivial arc
has two ends over one marked point: the set of its end points over that point is not
connected. -/
theorem exists_two_ends_over_marked_point [T2Space S]
    (hP : ∀ x ∈ P, connectedComponentIn P x = {x}) {T T' : MarkedTangle I P}
    (h : T.IsContractibleArcUnion T') :
    ∃ x ∈ P, ¬IsPreconnected {p | p ∈ T'.1.2 () ∧ p.1 = x} := by
  obtain ⟨x, hx⟩ := exists_not_isPreconnected_ends P h
  by_cases hxP : x ∈ P
  · refine ⟨x, hxP, fun hpre => hx ?_⟩
    rw [hP x hxP]
    exact hpre
  · refine absurd ?_ hx
    rw [connectedComponentIn_eq_empty hxP]
    simp only [mem_empty_iff_false, and_false, ofPred_false]
    exact isPreconnected_empty

/-- The skein module of the marked surface is a quotient of the skein module of tangles with
ends over the marked points: a surjective linear map sends the class of a tangle in the skein
module of tangles to its class in the skein module of the marked surface. -/
theorem exists_surjective_tangleSkein :
    ∃ π : TangleSkein o P Unit R q →ₗ[R] MullerSkein o P R q, Function.Surjective π ∧
      ∀ T, π (TangleSkein.mk o P Unit R q T) = MullerSkein.mk o P R q T := by
  have hle : TangleSkein.relSubmodule o P Unit R q ≤ mullerSubmodule o P R q :=
    Submodule.span_mono subset_union_left
  refine ⟨Submodule.mapQ (TangleSkein.relSubmodule o P Unit R q) (mullerSubmodule o P R q)
    LinearMap.id hle, ?_, fun T => rfl⟩
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Without marked points there is no trivial arc. -/
theorem not_isContractibleArcUnion_empty (T T' : MarkedTangle I (∅ : Set S)) :
    ¬T.IsContractibleArcUnion T' := by
  rintro ⟨n, m, c, a, σ, j, D, -, -, -, -, htop, -⟩
  exact (htop 0 ⟨le_rfl, zero_le_one⟩).2

/-- The notion of the source for a surface without marked points: the skein module of the marked
surface is then the skein module of framed links in the thickened surface, the classes of links
corresponding to each other. -/
theorem exists_linearEquiv_tangleSkein :
    ∃ e : TangleSkein o (∅ : Set S) Unit R q ≃ₗ[R] MullerSkein o (∅ : Set S) R q,
      ∀ T, e (TangleSkein.mk o ∅ Unit R q T) = MullerSkein.mk o ∅ R q T := by
  have h : TangleSkein.relSubmodule o (∅ : Set S) Unit R q = mullerSubmodule o ∅ R q := by
    rw [TangleSkein.relSubmodule, mullerSubmodule, mullerRelators]
    congr 1
    refine (union_eq_left.2 ?_).symm
    rintro x ⟨T, T', hT, -⟩
    exact absurd hT (not_isContractibleArcUnion_empty T T')
  exact ⟨Submodule.quotEquivOfEq _ _ h, fun T => rfl⟩

/-- Stacking makes the skein module of a marked surface an algebra: there is an associative
`R`-bilinear product for which the product of the classes of two tangles is the class of the
first stacked above the second, and the class of the empty tangle is a unit on both sides.  The
stack is given explicitly: the first tangle is moved to the positive heights by `t ↦ exp t`, the
second to the negative heights by `t ↦ -exp (-t)`, and the union is again a tangle. -/
theorem exists_stacking_product :
    ∃ μ : MullerSkein o P R q →ₗ[R] MullerSkein o P R q →ₗ[R] MullerSkein o P R q,
      (∀ T₁ T₂ : MarkedTangle I P, ∃ T : MarkedTangle I P,
        T.1.1 = Prod.map id Real.exp '' T₁.1.1 ∪
          Prod.map id (fun t : ℝ => -Real.exp (-t)) '' T₂.1.1 ∧
        μ (MullerSkein.mk o P R q T₁) (MullerSkein.mk o P R q T₂) = MullerSkein.mk o P R q T) ∧
      (∀ x y z, μ (μ x y) z = μ x (μ y z)) ∧
      ∀ T₀ : MarkedTangle I P, T₀.1.1 = ∅ → ∀ x,
        μ (MullerSkein.mk o P R q T₀) x = x ∧ μ x (MullerSkein.mk o P R q T₀) = x := by
  refine ⟨MullerSkein.mul o P R q, fun T₁ T₂ => ⟨T₁.stack T₂, rfl,
    MullerSkein.mk_mul_mk o P R q T₁ T₂⟩, fun x y z => mul_assoc x y z, fun T₀ hT₀ x => ?_⟩
  obtain rfl : T₀ = StatedTangle.empty I P Unit := StatedTangle.ext_of_fst_eq hT₀
  exact ⟨one_mul x, mul_one x⟩

/-- The skein module has only one stacking product, so that the skein algebra of the source is
determined by it: exactly one `R`-bilinear product sends the classes of two tangles to the class of
the first stacked above the second. -/
theorem existsUnique_stacking_product :
    ∃! μ : MullerSkein o P R q →ₗ[R] MullerSkein o P R q →ₗ[R] MullerSkein o P R q,
      ∀ T₁ T₂ T : MarkedTangle I P, T.1.1 = Prod.map id Real.exp '' T₁.1.1 ∪
          Prod.map id (fun t : ℝ => -Real.exp (-t)) '' T₂.1.1 →
        μ (MullerSkein.mk o P R q T₁) (MullerSkein.mk o P R q T₂) = MullerSkein.mk o P R q T := by
  refine ⟨MullerSkein.mul o P R q, fun T₁ T₂ T hT => ?_, fun μ hμ =>
    hom_ext o P R q fun T₁ => hom_ext o P R q fun T₂ => ?_⟩
  · obtain rfl : T = T₁.stack T₂ := StatedTangle.ext_of_fst_eq hT
    exact MullerSkein.mk_mul_mk o P R q T₁ T₂
  · exact (hμ T₁ T₂ (T₁.stack T₂) rfl).trans (MullerSkein.mk_mul_mk o P R q T₁ T₂).symm

end Properties

/-! ### Examples in the half-plane with two marked points -/

section Examples

/-- The two marked points `(0, 0)` and `(0, 1)` on the boundary line of the closed half-plane
`{x | 0 ≤ x 0}`. -/
def marks : Set (EuclideanHalfSpace 2) :=
  {x | x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = 1)}

/-- The band of half-width `r` standing vertically over the curve `t ↦ (t (1 - t), g t)`,
`0 ≤ t ≤ 1`, of the half-plane, at the heights `η t`: the curve leaves the boundary point
`(0, g 0)` at the height `η 0` and reaches the boundary point `(0, g 1)` at the height `η 1`. -/
def archBand (g η : ℝ → ℝ) (r : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
    p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = g t ∧ p.2 = η t + r * s}

/-- The teardrop, the arc over the closed curve `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))` which
leaves the marked point `(0, 0)` at height `0` and comes back to it at height `1`, is a tangle of
the marked half-plane, and it is the union of the empty tangle and a trivial arc. -/
theorem exists_teardrop_isContractibleArcUnion :
    ∃ T : MarkedTangle (𝓡∂ 2) marks,
      T.1.1 = archBand (fun t => t * (1 - t) * (1 - 2 * t)) (fun t => t) (1 / 4) ∧
        (StatedTangle.empty (𝓡∂ 2) marks Unit).IsContractibleArcUnion T := by
  refine ⟨MarkedHalfPlane.teardrop, ?_, MarkedHalfPlane.exists_teardrop_disc⟩
  refine (MarkedHalfPlane.arcTangle_arch_fst _ () ()).trans ?_
  simp only [archBand, sub_zero, zero_add, one_mul]
  rfl

/-- The class of the teardrop is zero: the teardrop is the union of the empty tangle and a
trivial arc. -/
theorem exists_teardrop_mk_eq_zero (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ T : MarkedTangle (𝓡∂ 2) marks,
      T.1.1 = archBand (fun t => t * (1 - t) * (1 - 2 * t)) (fun t => t) (1 / 4) ∧
        (∃ T₀ : MarkedTangle (𝓡∂ 2) marks, T₀.1.1 = ∅ ∧ T₀.IsContractibleArcUnion T) ∧
        MullerSkein.mk halfPlaneOrientation marks R q T = 0 := by
  obtain ⟨T, hT, h⟩ := exists_teardrop_isContractibleArcUnion
  exact ⟨T, hT, ⟨_, rfl, h⟩, trivial_arc_relation halfPlaneOrientation marks R q h⟩

/-- The U-turn, the arc over the curve `t ↦ (t (1 - t), t)` which goes from the marked point
`(0, 0)` at height `h₀` to the marked point `(0, 1)` at height `h₁`, is a tangle of the marked
half-plane, and it is not the union of a tangle with a trivial arc. -/
theorem exists_uTurn_not_isContractibleArcUnion (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) :
    ∃ T : MarkedTangle (𝓡∂ 2) marks,
      T.1.1 = archBand (fun t => t) (fun t => h₀ + (h₁ - h₀) * t) (1 / 2) ∧
        ∀ T₀ : MarkedTangle (𝓡∂ 2) marks, ¬T₀.IsContractibleArcUnion T := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  exact ⟨MarkedHalfPlane.uTurn h₀ h₁ hh, MarkedHalfPlane.arcTangle_arch_fst _ () (),
    fun T₀ h => h.not_hasSimpleEnds (MarkedHalfPlane.uTurn_hasSimpleEnds h₀ h₁ hh)⟩

/-- When `q + q⁻¹ = 1` over a nontrivial ring, the class of the U-turn is not zero. -/
theorem exists_uTurn_mk_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (q : Rˣ)
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) :
    ∃ T : MarkedTangle (𝓡∂ 2) marks,
      T.1.1 = archBand (fun t => t) (fun t => h₀ + (h₁ - h₀) * t) (1 / 2) ∧
        MullerSkein.mk halfPlaneOrientation marks R q T ≠ 0 := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  exact ⟨MarkedHalfPlane.uTurn h₀ h₁ hh, MarkedHalfPlane.arcTangle_arch_fst _ () (),
    MullerSkein.mk_ne_zero_of_hasSimpleEnds halfPlaneOrientation marks hq
      (MarkedHalfPlane.uTurn_hasSimpleEnds h₀ h₁ hh)⟩

/-- When `q + q⁻¹ = 1` over a nontrivial ring, the class of the empty tangle of the marked
half-plane is not zero. -/
theorem mk_ne_zero_of_eq_empty (R : Type*) [CommRing R] [Nontrivial R] (q : Rˣ)
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) (T : MarkedTangle (𝓡∂ 2) marks)
    (hT : T.1.1 = ∅) : MullerSkein.mk halfPlaneOrientation marks R q T ≠ 0 := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain rfl : T = StatedTangle.empty (𝓡∂ 2) marks Unit := StatedTangle.ext_of_fst_eq hT
  exact MullerSkein.mk_ne_zero_of_hasSimpleEnds halfPlaneOrientation marks hq
    (StatedTangle.hasSimpleEnds_of_forall_eq_empty fun _ => rfl)

/-- The trivial knot of the marked half-plane.  The flat annulus at the height `0` between two
closed curves around the point `(1, 0)` of the open half-plane is a tangle without ends; it is
the union of the empty tangle and a trivial loop, and its class is `-(q² + q⁻²)` times the class
of the empty tangle. -/
theorem exists_unknot_mk (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ T T₀ : MarkedTangle (𝓡∂ 2) marks,
      T.1.1 = {x | x.2 = 0 ∧ ∃ u : ℝ, x.1.val 0 = Real.exp u ∧
        1 ≤ u * u + x.1.val 1 * x.1.val 1 ∧ u * u + x.1.val 1 * x.1.val 1 ≤ 4} ∧
      T₀.1.1 = ∅ ∧ StatedTangle.IsTrivialLoopUnion halfPlaneOrientation T₀ T ∧
      MullerSkein.mk halfPlaneOrientation marks R q T =
        -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) •
          MullerSkein.mk halfPlaneOrientation marks R q T₀) := by
  have h : (linkTangle marks Unit (HalfPlaneBand.isBandFamily_halfPlaneBall_tiltedBand 0)).1.1 =
      HalfPlaneBand.halfPlaneBall '' standardAnnulus :=
    HalfPlaneBand.bandSet_halfPlaneBall_tiltedBand_zero
  have hO : StatedTangle.IsTrivialLoopUnion halfPlaneOrientation
      (StatedTangle.empty (𝓡∂ 2) marks Unit)
      (linkTangle marks Unit (HalfPlaneBand.isBandFamily_halfPlaneBall_tiltedBand 0)) := by
    refine ⟨HalfPlaneBand.halfPlaneBall, HalfPlaneBand.isOrientedBall_halfPlaneBall,
      disjoint_empty _, ?_, rfl⟩
    rw [h]
    exact (empty_union _).symm
  refine ⟨_, StatedTangle.empty (𝓡∂ 2) marks Unit, ?_, rfl, hO,
    trivial_loop_relation halfPlaneOrientation marks R q hO⟩
  rw [h]
  ext x
  constructor
  · rintro ⟨p, ⟨h2, h1, h4⟩, rfl⟩
    refine ⟨h2, p 0, ?_, ?_, ?_⟩
    · simp [HalfPlaneBand.halfPlaneBall, HalfPlaneBand.halfPlaneChart,
        HalfPlaneBand.pt_val_zero, (Real.exp_pos _).le]
    · simpa [HalfPlaneBand.halfPlaneBall, HalfPlaneBand.halfPlaneChart,
        HalfPlaneBand.pt_val_one] using h1
    · simpa [HalfPlaneBand.halfPlaneBall, HalfPlaneBand.halfPlaneChart,
        HalfPlaneBand.pt_val_one] using h4
  · rintro ⟨h2, u, hu, h1, h4⟩
    refine ⟨!₂[u, x.1.val 1, 0], ⟨by simp, by simpa using h1, by simpa using h4⟩, ?_⟩
    refine Prod.ext (Subtype.ext ?_) (by simp [HalfPlaneBand.halfPlaneBall, h2])
    ext i
    fin_cases i
    · simp [HalfPlaneBand.halfPlaneBall, HalfPlaneBand.halfPlaneChart,
        HalfPlaneBand.pt_val_zero, (Real.exp_pos _).le, hu]
    · simp [HalfPlaneBand.halfPlaneBall, HalfPlaneBand.halfPlaneChart,
        HalfPlaneBand.pt_val_one]

/-- When `q + q⁻¹ = 1` over a nontrivial ring, where `-(q² + q⁻²) = 1`, the class of the trivial
knot is the class of the empty tangle, and it is not zero. -/
theorem exists_unknot_mk_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (q : Rˣ)
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) :
    ∃ T T₀ : MarkedTangle (𝓡∂ 2) marks,
      T.1.1 = {x | x.2 = 0 ∧ ∃ u : ℝ, x.1.val 0 = Real.exp u ∧
        1 ≤ u * u + x.1.val 1 * x.1.val 1 ∧ u * u + x.1.val 1 * x.1.val 1 ≤ 4} ∧
      T₀.1.1 = ∅ ∧
      MullerSkein.mk halfPlaneOrientation marks R q T =
        MullerSkein.mk halfPlaneOrientation marks R q T₀ ∧
      MullerSkein.mk halfPlaneOrientation marks R q T ≠ 0 := by
  obtain ⟨T, T₀, hT, hT₀, -, hmk⟩ := exists_unknot_mk R q
  have hqq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  have h1 : -((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) = 1 := by
    linear_combination (-((q : R) + ((q⁻¹ : Rˣ) : R)) - 1) * hq + 2 * hqq
  have hmk' : MullerSkein.mk halfPlaneOrientation marks R q T =
      MullerSkein.mk halfPlaneOrientation marks R q T₀ := by
    rw [hmk, ← neg_smul, h1, one_smul]
  refine ⟨T, T₀, hT, hT₀, hmk', ?_⟩
  rw [hmk']
  exact mk_ne_zero_of_eq_empty R q hq T₀ hT₀

/-- Over the integers modulo `3` at `q = -1` the class of the U-turn from height `0` to height
`2` is not zero, while the class of the teardrop is zero: the two arcs are told apart. -/
theorem exists_mk_uTurn_ne_mk_teardrop :
    ∃ T T' : MarkedTangle (𝓡∂ 2) marks,
      T.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧
      T'.1.1 = archBand (fun t => t * (1 - t) * (1 - 2 * t)) (fun t => t) (1 / 4) ∧
        MullerSkein.mk halfPlaneOrientation marks (ZMod 3) (-1) T ≠
          MullerSkein.mk halfPlaneOrientation marks (ZMod 3) (-1) T' := by
  obtain ⟨T, hT, h⟩ := exists_uTurn_mk_ne_zero (ZMod 3) (-1) (by decide) 0 2 (by norm_num)
  obtain ⟨T', hT', -, h'⟩ := exists_teardrop_mk_eq_zero (ZMod 3) (-1)
  exact ⟨T, T', hT, hT', by rw [h']; exact h⟩

end Examples

/-! ### A clasped teardrop in the half-plane with three marked points -/

section Clasp

/-- The three marked points `(0, 0)`, `(0, -1)`, `(0, 9)` on the boundary line of the closed
half-plane `{x | 0 ≤ x 0}`. -/
def claspMarks : Set (EuclideanHalfSpace 2) :=
  {x | x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = -1 ∨ x.val 1 = 9)}

/-- The disc of a trivial arc must avoid the rest of the tangle.  In the half-plane with the
three marked boundary points `(0, 0)`, `(0, -1)`, `(0, 9)`, which are isolated, let `T` be the
arc from `(0, -1)` to `(0, 9)` given by the band of half-width `1/10` over the curve
`t ↦ (t (1 - t), 10 t - 1)` at the heights `10 t - 1/2`, and let `T'` be the union of `T` and of
the teardrop of the first example, the band of half-width `1/4` over the closed curve
`t ↦ (t (1 - t), t (1 - t) (1 - 2 t))` at the heights `t`, which leaves the marked point `(0, 0)`
at the height `0` and comes back to it at the height `1`; the arc `T` passes through the loop
of the teardrop.  The two ends of the teardrop lie over the one marked point `(0, 0)`, the point
at the height `1/2` between them is not on `T'`, and no point over `(0, 0)` is on `T`, so that
the vertical segment between the two ends does not meet `T`.  Yet `T'` is not the union of `T`
and a trivial arc: every disc bounded by the teardrop and a path over the marked points meets
`T`. -/
theorem exists_clasped_teardrop_not_isContractibleArcUnion :
    (∀ y ∈ claspMarks, connectedComponentIn claspMarks y = {y}) ∧
      ∃ T T' : MarkedTangle (𝓡∂ 2) claspMarks,
        T.1.1 = archBand (fun t => 10 * t - 1) (fun t => 10 * t - 1 / 2) (1 / 10) ∧
        T'.1.1 = archBand (fun t => t * (1 - t) * (1 - 2 * t)) (fun t => t) (1 / 4) ∪ T.1.1 ∧
        (∀ x : EuclideanHalfSpace 2, x.val 0 = 0 → x.val 1 = 0 →
          (x, (0 : ℝ)) ∈ T'.1.2 () ∧ (x, (1 : ℝ)) ∈ T'.1.2 () ∧ (x, (1 / 2 : ℝ)) ∉ T'.1.1 ∧
            ∀ h : ℝ, (x, h) ∉ T.1.1) ∧
        ¬T.IsContractibleArcUnion T' := by
  have hm : ClaspedTeardrop.marks = claspMarks :=
    Set.ext fun _ => ClaspedTeardrop.mem_marks_iff
  suffices key : ∀ P : Set (EuclideanHalfSpace 2), ClaspedTeardrop.marks = P →
      (∀ y ∈ P, connectedComponentIn P y = {y}) ∧
      ∃ T T' : MarkedTangle (𝓡∂ 2) P,
        T.1.1 = archBand (fun t => 10 * t - 1) (fun t => 10 * t - 1 / 2) (1 / 10) ∧
        T'.1.1 = archBand (fun t => t * (1 - t) * (1 - 2 * t)) (fun t => t) (1 / 4) ∪ T.1.1 ∧
        (∀ x : EuclideanHalfSpace 2, x.val 0 = 0 → x.val 1 = 0 →
          (x, (0 : ℝ)) ∈ T'.1.2 () ∧ (x, (1 : ℝ)) ∈ T'.1.2 () ∧ (x, (1 / 2 : ℝ)) ∉ T'.1.1 ∧
            ∀ h : ℝ, (x, h) ∉ T.1.1) ∧
        ¬T.IsContractibleArcUnion T' from key _ hm
  rintro _ rfl
  refine ⟨fun y hy => ClaspedTeardrop.connectedComponentIn_marks hy, ClaspedTeardrop.arc,
    ClaspedTeardrop.pair, ClaspedTeardrop.arc_fst, ClaspedTeardrop.pair_fst, fun x h0 h1 => ?_,
    ClaspedTeardrop.not_isContractibleArcUnion⟩
  obtain rfl : x = arch teardropCoord 0 := by
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · exact h0.trans ClaspedTeardrop.arch_teardropCoord_zero_val.1.symm
    · exact h1.trans ClaspedTeardrop.arch_teardropCoord_zero_val.2.symm
  exact ⟨ClaspedTeardrop.mem_pair_ends_zero, ClaspedTeardrop.mem_pair_ends_one,
    ClaspedTeardrop.notMem_pair, ClaspedTeardrop.notMem_arc⟩

/-- The trivial arc relation kills the class of a tangle with a trivial arc, and the clasped
teardrop is not such a tangle: its disc meets the clasping arc. -/
theorem trivial_arc_relation_not_clasped_teardrop :
    (∀ T T' : MarkedTangle (𝓡∂ 2) claspMarks, T.IsContractibleArcUnion T' →
        MullerSkein.mk halfPlaneOrientation claspMarks ℤ 1 T' = 0) ∧
      ∃ T T' : MarkedTangle (𝓡∂ 2) claspMarks,
        T.1.1 = archBand (fun t => 10 * t - 1) (fun t => 10 * t - 1 / 2) (1 / 10) ∧
        T'.1.1 = archBand (fun t => t * (1 - t) * (1 - 2 * t)) (fun t => t) (1 / 4) ∪ T.1.1 ∧
        ¬T.IsContractibleArcUnion T' := by
  refine ⟨fun T T' h => trivial_arc_relation halfPlaneOrientation claspMarks ℤ 1 h, ?_⟩
  obtain ⟨-, T, T', hT, hT', -, h⟩ := exists_clasped_teardrop_not_isContractibleArcUnion
  exact ⟨T, T', hT, hT', h⟩

end Clasp

/-! ### A crossing in the half-plane with four marked points -/

section Crossing

/-- The four marked points `(0, -10)`, `(0, -8)`, `(0, 9)`, `(0, 11)` on the boundary line of the
closed half-plane `{x | 0 ≤ x 0}`. -/
def fourMarks : Set (EuclideanHalfSpace 2) :=
  {x | x.val 0 = 0 ∧ (x.val 1 = -10 ∨ x.val 1 = -8 ∨ x.val 1 = 9 ∨ x.val 1 = 11)}

/-- The vertical segment of half-length `1/4` over the boundary point `(0, y)` of the half-plane,
centred at the height `h`. -/
def endAt (y h : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | x.1.val 0 = 0 ∧ x.1.val 1 = y ∧ |x.2 - h| ≤ 1 / 4}

/-- The standard orientation of the half-plane `{x | 0 ≤ x 0}`: that of the standard basis, the
first coordinate axis followed by the second. -/
noncomputable def planeOrientation : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2) :=
  Manifold.Orientation.ofModel (𝓡∂ 2)
    (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)

/-- The standard orientation of the tests is the orientation of the half-plane used for the
stated skein algebra, `Skein.halfPlaneOrientation`. -/
theorem planeOrientation_eq : planeOrientation = halfPlaneOrientation :=
  rfl

/-- A cutoff function: it is positive exactly on the open interval `(p, q)` and equal to `1` on
`[p + 1, q - 1]`. -/
noncomputable def cut (p q w : ℝ) : ℝ :=
  Real.smoothTransition (w - p) * Real.smoothTransition (q - w)

/-- The upper strand of the crossing: the ribbon of half-width `1/4` standing vertically over the
graph `x₀ = exp x₁ * cut (-8) r x₁`, `-8 ≤ x₁ ≤ r`, with its middle line at the heights
`hill x₁ - x₁`.  It joins the boundary points `(0, -8)` and `(0, r)`, and passes over the point
`(1, 0)` at the height `1`, in the direction `(1, 1)`. -/
def overStrand (r : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | ∃ w ∈ Icc (-8 : ℝ) r,
    x.1.val 0 = Real.exp w * cut (-8) r w ∧ x.1.val 1 = w ∧ |x.2 - (hill w - w)| ≤ 1 / 4}

/-- The lower strand of the crossing: the ribbon over the graph
`x₀ = exp (-x₁) * cut (-10) 9 x₁`, `-10 ≤ x₁ ≤ 9`, at the heights `x₁ - hill x₁`.  It joins the
boundary points `(0, -10)` and `(0, 9)`, and passes over the point `(1, 0)` at the height `-1`,
in the direction `(-1, 1)`. -/
def underStrand : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | ∃ w ∈ Icc (-10 : ℝ) 9,
    x.1.val 0 = Real.exp (-w) * cut (-10) 9 w ∧ x.1.val 1 = w ∧ |x.2 - (-hill w + w)| ≤ 1 / 4}

/-- The strand of the `0`-smoothing nearer to the boundary line: the ribbon over the graph
`x₀ = exp (-smoothAbs x₁) * cut (-8) 9 x₁`, `-8 ≤ x₁ ≤ 9`, at the heights `smoothAbs x₁`, where
`smoothAbs x₁` is `|x₁|` for `x₁² ≥ 2` and at least `1` everywhere.  It follows the upper strand
for `x₁ ≤ -3/2` and the lower strand for `x₁ ≥ 3/2`, and passes the crossing point `(1, 0)` on
the side `x₀ < 1`. -/
def zeroLow : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | ∃ w ∈ Icc (-8 : ℝ) 9,
    x.1.val 0 = Real.exp (-smoothAbs w) * cut (-8) 9 w ∧ x.1.val 1 = w ∧
      |x.2 - smoothAbs w| ≤ 1 / 4}

/-- The strand of the `0`-smoothing farther from the boundary line: the ribbon over the graph
`x₀ = exp (smoothAbs x₁) * cut (-10) r x₁`, `-10 ≤ x₁ ≤ r`, at the heights `-smoothAbs x₁`.  It
follows the lower strand for `x₁ ≤ -3/2` and the upper strand for `x₁ ≥ 3/2`, and passes the
crossing point `(1, 0)` on the side `x₀ > 1`. -/
def zeroHigh (r : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | ∃ w ∈ Icc (-10 : ℝ) r,
    x.1.val 0 = Real.exp (smoothAbs w) * cut (-10) r w ∧ x.1.val 1 = w ∧
      |x.2 - -smoothAbs w| ≤ 1 / 4}

/-- The strand of the `∞`-smoothing on the side `x₁ > 0`: the ribbon over the curve
`w ↦ (exp (-w) * cut (-r) 9 w, smoothAbs w)`, `-r ≤ w ≤ 9`, at the heights `w`.  It follows the
upper strand, at its points with `x₁ = -w`, for `w ≤ -3/2` and the lower strand for `w ≥ 3/2`,
and joins the boundary points `(0, r)` and `(0, 9)`, passing the crossing point `(1, 0)` on the
side `x₁ > 0`. -/
def inftyRight (r : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | ∃ w ∈ Icc (-r) 9,
    x.1.val 0 = Real.exp (-w) * cut (-r) 9 w ∧ x.1.val 1 = smoothAbs w ∧ |x.2 - w| ≤ 1 / 4}

/-- The strand of the `∞`-smoothing on the side `x₁ < 0`: the ribbon over the curve
`w ↦ (exp (-w) * cut (-10) 8 w, -smoothAbs w)`, `-10 ≤ w ≤ 8`, at the heights `w`.  It follows
the lower strand for `w ≤ -3/2` and the upper strand, at its points with `x₁ = -w`, for
`w ≥ 3/2`, and joins the boundary points `(0, -10)` and `(0, -8)`. -/
def inftyLeft : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | ∃ w ∈ Icc (-10 : ℝ) 8,
    x.1.val 0 = Real.exp (-w) * cut (-10) 8 w ∧ x.1.val 1 = -smoothAbs w ∧ |x.2 - w| ≤ 1 / 4}

/-- A real skein triple of tangles with ends.  In the half-plane with four marked points there
are three tangles `T₊`, `T₀`, `T∞` which form a skein triple.  Each of them has four ends: over
the marked points `(0, -8)`, `(0, 11)`, `(0, -10)`, `(0, 9)`, at the heights `8`, `-11`, `-10`,
`9`.  Over the point `(1, 0)` the tangle `T₊` has a strand at the height `1` and a strand at the
height `-1`, which cross there, while `T₀` and `T∞` do not pass over this point.  The upper
strand runs over the graph `x₀ = exp x₁`, at the heights `hill x₁ - x₁`, and the lower strand
over the graph `x₀ = exp (-x₁)`, at the heights `x₁ - hill x₁`, where `hill` is `1` at `0`.  The
tangle `T₀` passes over the point `(e, 0)` at the height `-1` and the tangle `T∞` over the point
`(1, 1)` at the height `0`, and neither of the other two tangles does.  The point `(e, 0)` lies
between the part `x₁ > 0` of the upper strand and the part `x₁ < 0` of the lower strand, which
comes next clockwise around the crossing point when the first coordinate axis points to the
right and the second one upwards. -/
theorem exists_isSkeinTriple_fourMarks :
    ∃ Tp T0 Ti : MarkedTangle (𝓡∂ 2) fourMarks,
      StatedTangle.IsSkeinTriple halfPlaneOrientation Tp T0 Ti ∧
      Tp.1.2 () = endAt (-8) 8 ∪ endAt 11 (-11) ∪ endAt (-10) (-10) ∪ endAt 9 9 ∧
      (∀ x : EuclideanHalfSpace 2 × ℝ, x.1.val 0 = 1 → x.1.val 1 = 0 → |x.2| ≤ 3 →
        (x ∈ Tp.1.1 ↔ |x.2 - 1| ≤ 1 / 4 ∨ |x.2 + 1| ≤ 1 / 4) ∧ x ∉ T0.1.1 ∧ x ∉ Ti.1.1) ∧
      (∀ (w : ℝ) (x : EuclideanHalfSpace 2 × ℝ), w ≠ 0 → |w| ≤ 3 → x.1.val 0 = Real.exp w →
        x.1.val 1 = w → |x.2 + w| ≤ 3 → (x ∈ Tp.1.1 ↔ |x.2 + w - hill w| ≤ 1 / 4)) ∧
      (∀ (w : ℝ) (x : EuclideanHalfSpace 2 × ℝ), w ≠ 0 → |w| ≤ 3 → x.1.val 0 = Real.exp (-w) →
        x.1.val 1 = w → |x.2 - w| ≤ 3 → (x ∈ Tp.1.1 ↔ |x.2 - w + hill w| ≤ 1 / 4)) ∧
      (∀ x : EuclideanHalfSpace 2 × ℝ, x.1.val 0 = Real.exp 1 → x.1.val 1 = 0 → x.2 = -1 →
        x ∈ T0.1.1 ∧ x ∉ Tp.1.1 ∧ x ∉ Ti.1.1) ∧
      (∀ x : EuclideanHalfSpace 2 × ℝ, x.1.val 0 = 1 → x.1.val 1 = 1 → x.2 = 0 →
        x ∈ Ti.1.1 ∧ x ∉ Tp.1.1 ∧ x ∉ T0.1.1) := by
  have h9 : (9 : ℝ) ≤ 11 := by norm_num
  have h10 : (1 : ℝ) / 2 < |(11 : ℝ) - 10| := by norm_num
  have hZ : HalfPlaneBand.pt 0 (-8) ∈ fourMarks ∧ HalfPlaneBand.pt 0 11 ∈ fourMarks ∧
      HalfPlaneBand.pt 0 (-10) ∈ fourMarks ∧ HalfPlaneBand.pt 0 9 ∈ fourMarks := by
    simp [fourMarks, HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one]
  have hs0 : smoothAbs 0 = 1 := by
    simp [smoothAbs, Real.smoothTransition.one_of_one_le]
  refine ⟨HalfPlaneCrossing.crossingTangle h9 h10 hZ () () () (),
    HalfPlaneCrossing.zeroTangle h9 h10 hZ () () () (),
    HalfPlaneCrossing.inftyTangle h9 h10 hZ () () () (),
    HalfPlaneCrossing.isSkeinTriple_crossingTangle h9 h10 hZ () () () (), ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [HalfPlaneCrossing.crossingTangle_snd]
    ext x
    simp only [HalfPlaneCrossing.tripleEnds, true_and, mem_union, or_assoc]
    rfl
  · intro x h0 h1 hz
    have e0 : x.1.val 0 = Real.exp (0 - 0) := by rw [h0]; simp
    have e1 : x.1.val 1 = 0 + 0 := by rw [h1]; simp
    have a0 : |(0 : ℝ)| ≤ 3 := by norm_num
    have hz' : |x.2 - (0 - 0)| ≤ 3 := by simpa using hz
    refine ⟨?_, ?_, ?_⟩
    · rw [HalfPlaneCrossing.mem_crossingTangle_iff h9 h10 hZ () () () () a0 a0 hz' e0 e1,
        hill_zero]
      simp
    · rw [HalfPlaneCrossing.mem_zeroTangle_iff h9 h10 hZ () () () () a0 a0 hz' e0 e1]
      simp [hs0]
    · rw [HalfPlaneCrossing.mem_inftyTangle_iff h9 h10 hZ () () () () a0 a0 hz' e0 e1]
      simp [hs0]
  · intro w x hw hw3 h0 h1 hz
    have e0 : x.1.val 0 = Real.exp (w - 0) := by rw [h0, sub_zero]
    have e1 : x.1.val 1 = w + 0 := by rw [h1, add_zero]
    have a0 : |(0 : ℝ)| ≤ 3 := by norm_num
    have hz' : |x.2 - (0 - w)| ≤ 3 := by rwa [zero_sub, sub_neg_eq_add]
    rw [HalfPlaneCrossing.mem_crossingTangle_iff h9 h10 hZ () () () () hw3 a0 hz' e0 e1,
      zero_sub, sub_neg_eq_add]
    simp [hw]
  · intro w x hw hw3 h0 h1 hz
    have e0 : x.1.val 0 = Real.exp (0 - w) := by rw [h0, zero_sub]
    have e1 : x.1.val 1 = 0 + w := by rw [h1, zero_add]
    have a0 : |(0 : ℝ)| ≤ 3 := by norm_num
    have hz' : |x.2 - (w - 0)| ≤ 3 := by rwa [sub_zero]
    rw [HalfPlaneCrossing.mem_crossingTangle_iff h9 h10 hZ () () () () a0 hw3 hz' e0 e1,
      sub_zero]
    simp [hw]
  · intro x h0 h1 h2
    have e0 : x.1.val 0 = Real.exp (1 / 2 - -(1 / 2)) := by rw [h0]; norm_num
    have e1 : x.1.val 1 = 1 / 2 + -(1 / 2) := by rw [h1]; norm_num
    have a0 : |(1 / 2 : ℝ)| ≤ 3 := by rw [abs_of_pos] <;> norm_num
    have a1 : |(-(1 / 2) : ℝ)| ≤ 3 := by rw [abs_neg, abs_of_pos] <;> norm_num
    have hz : |x.2 - (-(1 / 2) - 1 / 2)| ≤ 3 := by rw [h2]; norm_num
    refine ⟨?_, ?_, ?_⟩
    · rw [HalfPlaneCrossing.mem_zeroTangle_iff h9 h10 hZ () () () () a0 a1 hz e0 e1, h2]
      norm_num [hs0]
    · rw [HalfPlaneCrossing.mem_crossingTangle_iff h9 h10 hZ () () () () a0 a1 hz e0 e1]
      norm_num
    · rw [HalfPlaneCrossing.mem_inftyTangle_iff h9 h10 hZ () () () () a0 a1 hz e0 e1]
      have := smoothAbs_pos (-(1 / 2) - 1 / 2)
      norm_num at this ⊢
      intro _ h
      rw [← h] at this
      exact lt_irrefl _ this
  · intro x h0 h1 h2
    have e0 : x.1.val 0 = Real.exp (1 / 2 - 1 / 2) := by rw [h0]; simp
    have e1 : x.1.val 1 = 1 / 2 + 1 / 2 := by rw [h1]; norm_num
    have a0 : |(1 / 2 : ℝ)| ≤ 3 := by rw [abs_of_pos] <;> norm_num
    have hz : |x.2 - (1 / 2 - 1 / 2)| ≤ 3 := by rw [h2]; norm_num
    refine ⟨?_, ?_, ?_⟩
    · rw [HalfPlaneCrossing.mem_inftyTangle_iff h9 h10 hZ () () () () a0 a0 hz e0 e1, h2]
      norm_num [hs0]
    · rw [HalfPlaneCrossing.mem_crossingTangle_iff h9 h10 hZ () () () () a0 a0 hz e0 e1]
      norm_num
    · rw [HalfPlaneCrossing.mem_zeroTangle_iff h9 h10 hZ () () () () a0 a0 hz e0 e1]
      have := smoothAbs_pos (1 / 2 + 1 / 2)
      norm_num at this ⊢
      intro _ h
      rw [← h] at this
      exact lt_irrefl _ this

/-- The skein relation on an explicit crossing.  In the half-plane with four marked points,
with its standard orientation, the union `T₊` of the upper and the lower strand, the union `T₀`
of the two strands passing the crossing point on the sides `x₀ < 1` and `x₀ > 1`, and the union
`T∞` of the two strands passing it on the sides `x₁ > 0` and `x₁ < 0` are tangles and form a
skein triple.  The upper strand runs in the direction `(1, 1)` and the lower one in the direction
`(-1, 1)`, so `T₀` joins each end of the upper strand to the end of the lower strand that comes
next clockwise, and its class carries the coefficient `q`.  When `q + q⁻¹ = 1` over a nontrivial
ring the three classes are not zero, so that both terms of the skein relation are needed. -/
theorem exists_isSkeinTriple_mk_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (q : Rˣ)
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) :
    ∃ Tp T0 Ti : MarkedTangle (𝓡∂ 2) fourMarks,
      StatedTangle.IsSkeinTriple planeOrientation Tp T0 Ti ∧
      Tp.1.1 = overStrand 11 ∪ underStrand ∧ T0.1.1 = zeroLow ∪ zeroHigh 11 ∧
      Ti.1.1 = inftyRight 11 ∪ inftyLeft ∧
      MullerSkein.mk planeOrientation fourMarks R q Tp ≠ 0 ∧
      MullerSkein.mk planeOrientation fourMarks R q T0 ≠ 0 ∧
      MullerSkein.mk planeOrientation fourMarks R q Ti ≠ 0 ∧
      MullerSkein.mk planeOrientation fourMarks R q Tp =
        (q : R) • MullerSkein.mk planeOrientation fourMarks R q T0 +
          ((q⁻¹ : Rˣ) : R) • MullerSkein.mk planeOrientation fourMarks R q Ti := by
  have h9 : (9 : ℝ) ≤ 11 := by norm_num
  have h10 : (1 : ℝ) / 2 < |(11 : ℝ) - 10| := by norm_num
  have hr : (9 : ℝ) < 11 := by norm_num
  have hZ : HalfPlaneBand.pt 0 (-8) ∈ fourMarks ∧ HalfPlaneBand.pt 0 11 ∈ fourMarks ∧
      HalfPlaneBand.pt 0 (-10) ∈ fourMarks ∧ HalfPlaneBand.pt 0 9 ∈ fourMarks := by
    simp [fourMarks, HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one]
  have hZc : ((fun y : EuclideanHalfSpace 2 => y.val 1) '' fourMarks).Countable := by
    refine ((Set.toFinite ({-10, -8, 9, 11} : Set ℝ)).subset ?_).countable
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  exact ⟨HalfPlaneCrossing.crossingTangle h9 h10 hZ () () () (),
    HalfPlaneCrossing.zeroTangle h9 h10 hZ () () () (),
    HalfPlaneCrossing.inftyTangle h9 h10 hZ () () () (),
    HalfPlaneCrossing.isSkeinTriple_crossingTangle h9 h10 hZ () () () (),
    HalfPlaneCrossing.crossingTangle_fst h9 h10 hZ () () () (),
    HalfPlaneCrossing.zeroTangle_fst h9 h10 hZ () () () (),
    HalfPlaneCrossing.inftyTangle_fst h9 h10 hZ () () () (),
    MullerSkein.mk_ne_zero_of_hasSimpleEnds halfPlaneOrientation fourMarks hq
      (HalfPlaneCrossing.crossingTangle_hasSimpleEnds h9 h10 hZ () () () () hr hZc),
    MullerSkein.mk_ne_zero_of_hasSimpleEnds halfPlaneOrientation fourMarks hq
      (HalfPlaneCrossing.zeroTangle_hasSimpleEnds h9 h10 hZ () () () () hr hZc),
    MullerSkein.mk_ne_zero_of_hasSimpleEnds halfPlaneOrientation fourMarks hq
      (HalfPlaneCrossing.inftyTangle_hasSimpleEnds h9 h10 hZ () () () () hr hZc),
    skein_relation halfPlaneOrientation fourMarks R q
      (HalfPlaneCrossing.isSkeinTriple_crossingTangle h9 h10 hZ () () () ())⟩

end Crossing

/-! ### A crossing next to a marked point -/

section MarkedCrossing

/-- The three marked points `(0, -10)`, `(0, -8)`, `(0, 9)` on the boundary line of the closed
half-plane `{x | 0 ≤ x 0}`. -/
def threeMarks : Set (EuclideanHalfSpace 2) :=
  {x | x.val 0 = 0 ∧ (x.val 1 = -10 ∨ x.val 1 = -8 ∨ x.val 1 = 9)}

/-- A real crossing next to a marked point.  In the half-plane with three marked points there
are three tangles `T₊`, `T₀`, `T∞` which form a skein triple.  Each of them has four ends: one
over the marked point `(0, -8)` at the height `8`, one over the marked point `(0, -10)` at the
height `-10`, and two over the marked point `(0, 9)`, at the heights `-9` and `9`.  Over the
point `(1, 0)` the tangle `T₊` has a strand at the height `1` and a strand at the height `-1`,
which cross there, while `T₀` and `T∞` do not pass over this point.  The tangle `T∞` is the
union of a tangle `T`, whose two ends lie over the marked points `(0, -10)` and `(0, -8)`, and
of a trivial arc, which joins the two ends over the marked point `(0, 9)`. -/
theorem exists_isSkeinTriple_threeMarks :
    ∃ Tp T0 Ti T : MarkedTangle (𝓡∂ 2) threeMarks,
      StatedTangle.IsSkeinTriple halfPlaneOrientation Tp T0 Ti ∧
      T.IsContractibleArcUnion Ti ∧
      Tp.1.2 () = endAt (-8) 8 ∪ endAt 9 (-9) ∪ endAt (-10) (-10) ∪ endAt 9 9 ∧
      T.1.2 () = endAt (-10) (-10) ∪ endAt (-8) 8 ∧
      (∀ x : EuclideanHalfSpace 2 × ℝ, x.1.val 0 = 1 → x.1.val 1 = 0 → |x.2| ≤ 3 →
        (x ∈ Tp.1.1 ↔ |x.2 - 1| ≤ 1 / 4 ∨ |x.2 + 1| ≤ 1 / 4) ∧ x ∉ T0.1.1 ∧ x ∉ Ti.1.1) := by
  have h9 : (9 : ℝ) ≤ 9 := le_rfl
  have h10 := HalfPlaneCrossing.half_lt_abs_nine_sub_ten
  have hZ : HalfPlaneBand.pt 0 (-8) ∈ threeMarks ∧ HalfPlaneBand.pt 0 9 ∈ threeMarks ∧
      HalfPlaneBand.pt 0 (-10) ∈ threeMarks ∧ HalfPlaneBand.pt 0 9 ∈ threeMarks := by
    simp [threeMarks, HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one]
  have hs0 : smoothAbs 0 = 1 := by
    simp [smoothAbs, Real.smoothTransition.one_of_one_le]
  refine ⟨HalfPlaneCrossing.crossingTangle h9 h10 hZ () () () (),
    HalfPlaneCrossing.zeroTangle h9 h10 hZ () () () (),
    HalfPlaneCrossing.inftyTangle h9 h10 hZ () () () (),
    HalfPlaneCrossing.inftyLeftTangle hZ () (),
    HalfPlaneCrossing.isSkeinTriple_crossingTangle h9 h10 hZ () () () (),
    HalfPlaneCrossing.exists_inftyTangle_disc hZ () () () (), ?_, ?_, ?_⟩
  · rw [HalfPlaneCrossing.crossingTangle_snd]
    ext x
    simp only [HalfPlaneCrossing.tripleEnds, true_and, mem_union, or_assoc]
    rfl
  · rw [HalfPlaneCrossing.inftyLeftTangle_snd]
    ext x
    simp only [true_and, mem_union]
    rfl
  · intro x h0 h1 hz
    have e0 : x.1.val 0 = Real.exp (0 - 0) := by rw [h0]; simp
    have e1 : x.1.val 1 = 0 + 0 := by rw [h1]; simp
    have a0 : |(0 : ℝ)| ≤ 3 := by norm_num
    have hz' : |x.2 - (0 - 0)| ≤ 3 := by simpa using hz
    refine ⟨?_, ?_, ?_⟩
    · rw [HalfPlaneCrossing.mem_crossingTangle_iff h9 h10 hZ () () () () a0 a0 hz' e0 e1,
        hill_zero]
      simp
    · rw [HalfPlaneCrossing.mem_zeroTangle_iff h9 h10 hZ () () () () a0 a0 hz' e0 e1]
      simp [hs0]
    · rw [HalfPlaneCrossing.mem_inftyTangle_iff h9 h10 hZ () () () () a0 a0 hz' e0 e1]
      simp [hs0]

/-- The relation at an explicit crossing next to a marked point.  In the half-plane with three
marked points, with its standard orientation, the two strands of the crossing `T₊` both end over
the marked point `(0, 9)`.  The strand of `T∞` on the side `x₁ > 0` of the crossing point joins
these two ends and is a trivial arc: `T∞` is the union of the other strand, a tangle `T`, and of
this arc.  So the class of `T∞` is zero, and the class of the crossing `T₊` is `q` times the
class of `T₀`, the smoothing which joins each end of the upper strand to the end of the lower
strand that comes next clockwise.  This holds over every commutative ring and at every unit
`q`. -/
theorem exists_isSkeinTriple_mk_eq_smul (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ Tp T0 Ti T : MarkedTangle (𝓡∂ 2) threeMarks,
      StatedTangle.IsSkeinTriple planeOrientation Tp T0 Ti ∧
      Tp.1.1 = overStrand 9 ∪ underStrand ∧ T0.1.1 = zeroLow ∪ zeroHigh 9 ∧
      Ti.1.1 = inftyRight 9 ∪ inftyLeft ∧ T.1.1 = inftyLeft ∧ T.IsContractibleArcUnion Ti ∧
      MullerSkein.mk planeOrientation threeMarks R q Ti = 0 ∧
      MullerSkein.mk planeOrientation threeMarks R q Tp =
        (q : R) • MullerSkein.mk planeOrientation threeMarks R q T0 := by
  have h9 : (9 : ℝ) ≤ 9 := le_rfl
  have h10 := HalfPlaneCrossing.half_lt_abs_nine_sub_ten
  have hZ : HalfPlaneBand.pt 0 (-8) ∈ threeMarks ∧ HalfPlaneBand.pt 0 9 ∈ threeMarks ∧
      HalfPlaneBand.pt 0 (-10) ∈ threeMarks ∧ HalfPlaneBand.pt 0 9 ∈ threeMarks := by
    simp [threeMarks, HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one]
  have h := HalfPlaneCrossing.isSkeinTriple_crossingTangle h9 h10 hZ () () () ()
  have hT := HalfPlaneCrossing.exists_inftyTangle_disc hZ () () () ()
  exact ⟨HalfPlaneCrossing.crossingTangle h9 h10 hZ () () () (),
    HalfPlaneCrossing.zeroTangle h9 h10 hZ () () () (),
    HalfPlaneCrossing.inftyTangle h9 h10 hZ () () () (),
    HalfPlaneCrossing.inftyLeftTangle hZ () (), h,
    HalfPlaneCrossing.crossingTangle_fst h9 h10 hZ () () () (),
    HalfPlaneCrossing.zeroTangle_fst h9 h10 hZ () () () (),
    HalfPlaneCrossing.inftyTangle_fst h9 h10 hZ () () () (),
    HalfPlaneCrossing.inftyLeftTangle_fst hZ () (), hT,
    trivial_arc_relation halfPlaneOrientation threeMarks R q hT,
    mk_eq_smul_of_isContractibleArcUnion_infty halfPlaneOrientation threeMarks R q h hT⟩

end MarkedCrossing

end Skein.MullerSanity
