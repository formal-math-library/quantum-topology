/-
Tests for classical shadows and puncture invariants of representations of skein algebras.
-/
import Canon.Skein.ClassicalShadow
import Canon.Lemmas.RepresentationTheory.CentralScalar
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureClass
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Skein.AlgebraCharacters
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.ChartCircle
import Canon.Lemmas.Skein.PuncturedPlaneSign
import Canon.Lemmas.Skein.TwicePuncturedPlaneSign
import Canon.Lemmas.Surface.PuncturedPlaneCircle
import Canon.Lemmas.Surface.PuncturedPlaneConnected
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Surface.Punctured.Sanity
import Canon.Surface.PeripheralAround.Sanity
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Skein.TwistedCharacter
import Canon.Lemmas.CharacterVariety.SL2
import Canon.Lemmas.Skein.Centre.CharacterIso
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Manifold.PuncturedTangentConnected
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Torus.SlopeLoop

/-!
# Tests for classical shadows and puncture invariants

The example is the augmentation of the skein algebra at the sixth root of unity
`A = 1/2 + (√3/2) i`: every link class acts as the identity on `ℂ`.  Here `A ^ 2` has order `3`
and `T_3 (1) = -2`, so the trivial character is a classical shadow on every surface, and every
puncture invariant is `1`.  On the punctured plane, the Riemann sphere without the points `0`
and `∞`, a character with value `-2` on the unit circle is not a classical shadow of it, and `2`
is not its puncture invariant at the origin.

On a punctured surface every irreducible representation of finite dimension has exactly one
puncture invariant at each puncture.

For every representation, the class of a curve bounding a coordinate disc acts by the scalar
`-(A² + A⁻²)`.  Hence a classical shadow on a nonzero space forces the order of `A ^ 2` to be
odd, and for odd order the relation holds on such curves for every representation and every
character.

Two sections state the tests of the example without naming it: they hold for every
representation in which all link classes act as the identity, at a parameter whose square has
order `3`, and such a representation is shown to exist, irreducible, at a primitive cube root
of `-1`.

The last two sections are about representations in which a knot does not act as the unit does.
At `A = -1`, where `N = 1`, there is an irreducible representation in which every framed knot
acts by `-2`: the trivial character is its classical shadow and its puncture invariants are
`-2`.  At `A ^ 4 = -1` there is one in which every non-empty framed link acts by zero: its
puncture invariants are `0`.

The final section has a representation that is not constant on knots.  On the punctured plane,
at the same sixth root of unity, the class of a framed link acts by `(-1) ^ k`, where `k` is the
number of its components that wind an odd number of times around the puncture.  Its puncture
invariant at `0` is `-1` while a circle that does not go around the puncture acts by `1`, and
its classical shadow has trace `-2` on the unit circle.  On the Riemann sphere without `0`, `1`
and `∞` the same signs give a representation whose puncture invariants at two punctures differ:
`-1` at `0` and `1` at `1`.

On the torus at `A = 1`, where `A ^ N = 1`, the relation separates the two kinds of shadow: a
character which is a shadow vanishes on one of the two factor circles, and an irreducible
representation which has a twisted character as classical shadow has no character as one.
-/

namespace Skein

namespace ClassicalShadowSanity

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {A : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W] [Module ℂ W]
  {x₀ : S}

/-- The punctured plane is path-connected, as a connected open subset of the plane. -/
local instance : PathConnectedSpace Surface.PuncturedPlane.opens :=
  ChartedSpace.pathConnectedSpace_of_modelWithCorners 𝓘(ℝ, ℂ) _

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### The trace of a character on a closed curve -/

/-- A character takes the same value on conjugate elements. -/
theorem character_apply_of_isConj {G : Type*} [Group G] (r : CharacterVariety.characterSet G)
    {g g' : G} (h : IsConj g g') : r.1 g = r.1 g' := by
  obtain ⟨φ, hφ⟩ := r.2
  obtain ⟨a, ha⟩ := isConj_iff.1 h
  rw [← hφ, ← ha]
  unfold CharacterVariety.character
  rw [map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel,
    map_one, Matrix.SpecialLinearGroup.coe_one, one_mul]

/-- The trace of a character on a closed curve does not depend on the element of the fundamental
group chosen to represent the curve. -/
theorem character_apply_eq_of_representsLoop
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀)) {γ : C(Circle, S)}
    {g g' : FundamentalGroup S x₀} (hg : FundamentalGroup.RepresentsLoop g γ)
    (hg' : FundamentalGroup.RepresentsLoop g' γ) : r.1 g = r.1 g' :=
  character_apply_of_isConj r (hg.isConj hg')

/-- A character takes the value `2` at the neutral element. -/
theorem character_apply_one {G : Type*} [Group G] (r : CharacterVariety.characterSet G) :
    r.1 1 = 2 := by
  obtain ⟨φ, hφ⟩ := r.2
  rw [← hφ]
  unfold CharacterVariety.character
  rw [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-! ### The Chebyshev polynomial of the theorems -/

/-- When `A ^ N = -1` for an odd `N` and no smaller positive power of `A` is `-1`, the square of
`A` has order `N`: the Chebyshev polynomial in the classical shadow is then `T_N`. -/
theorem orderOf_sq_of_pow_eq_neg_one {A : ℂ} {N : ℕ} (hN : Odd N) (hAN : A ^ N = -1)
    (hmin : ∀ n : ℕ, 0 < n → n < N → A ^ n ≠ -1) : orderOf (A ^ 2) = N := by
  have hNpos : 0 < N := hN.pos
  have h1 : (A ^ 2) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hAN]; norm_num
  have hd : orderOf (A ^ 2) ∣ N := orderOf_dvd_of_pow_eq_one h1
  have hpos : 0 < orderOf (A ^ 2) := Nat.pos_of_dvd_of_pos hd hNpos
  by_contra hne
  have hlt : orderOf (A ^ 2) < N := lt_of_le_of_ne (Nat.le_of_dvd hNpos hd) hne
  have h2 : (A ^ orderOf (A ^ 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_orderOf_eq_one _
  rcases sq_eq_one_iff.1 h2 with h | h
  · obtain ⟨k, hk⟩ := hd
    rw [hk, pow_mul, h, one_pow] at hAN
    norm_num at hAN
  · exact hmin _ hpos hlt h

/-- When `A ^ 2` is a primitive `N`-th root of unity, the classical shadow relation is the
relation of the source with the Chebyshev polynomial `T_N`. -/
theorem isClassicalShadow_iff_of_isPrimitiveRoot [T2Space S] [Fact (Module.finrank ℝ E = 2)] [PathConnectedSpace S] {N : ℕ}
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 2) N)
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀)) :
    IsClassicalShadow o A ρ r ↔ ∀ γ : C(Circle, S), Function.Injective γ →
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) →
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
      (∀ z, I.IsInteriorPoint (γ z)) →
      ∀ g : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop g γ →
        Polynomial.aeval (ρ (curveClass o ℂ A (Set.range γ))) (Polynomial.Chebyshev.C ℂ N) =
          -(r.1 g) • (1 : Module.End ℂ V) := by
  unfold IsClassicalShadow
  rw [← hA.eq_orderOf]
  exact ⟨fun h => h.2.2, fun h => ⟨Fact.out, inferInstance, h⟩⟩

/-! ### General properties -/

/-- Only path-connected surfaces have classical shadows: on a disconnected one a character of one
component would leave the curves of the others unconstrained. -/
theorem not_isClassicalShadow_of_not_pathConnectedSpace [T2Space S] (hS : ¬ PathConnectedSpace S)
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀)) : ¬ IsClassicalShadow o A ρ r :=
  fun h => hS h.2.1

/-- Only two-dimensional manifolds have classical shadows. -/
theorem not_isClassicalShadow_of_finrank_ne [T2Space S] (hE : Module.finrank ℝ E ≠ 2)
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀)) : ¬ IsClassicalShadow o A ρ r :=
  fun h => hE h.1

/-- On the zero space every character is a classical shadow: the relation does not ask the
representation to be irreducible, which is a hypothesis of the theorems. -/
theorem isClassicalShadow_of_subsingleton [T2Space S] [Fact (Module.finrank ℝ E = 2)] [PathConnectedSpace S] [Subsingleton V]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀)) : IsClassicalShadow o A ρ r := by
  refine ⟨Fact.out, inferInstance, fun γ _ _ _ _ g _ => ?_⟩
  exact LinearMap.ext fun v => Subsingleton.elim _ _

/-- Two classical shadows of a representation on a nonzero space have the same trace on every
simple closed curve. -/
theorem IsClassicalShadow.apply_eq [T2Space S] [Nontrivial V]
    {ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V}
    {r r' : CharacterVariety.characterSet (FundamentalGroup S x₀)}
    (h : IsClassicalShadow o A ρ r) (h' : IsClassicalShadow o A ρ r') {γ : C(Circle, S)}
    (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) {g g' : FundamentalGroup S x₀}
    (hg : FundamentalGroup.RepresentsLoop g γ) (hg' : FundamentalGroup.RepresentsLoop g' γ) :
    r.1 g = r'.1 g' := by
  have e := (h.2.2 γ hinj hsm hreg hint g hg).symm.trans (h'.2.2 γ hinj hsm hreg hint g' hg')
  have e' : (r'.1 g' - r.1 g) • (1 : Module.End ℂ V) = 0 := by
    rw [sub_smul, sub_eq_zero]
    simpa using e.symm
  rcases smul_eq_zero.1 e' with h0 | h0
  · exact (sub_eq_zero.1 h0).symm
  · exact absurd h0 one_ne_zero

/-- Equivalent representations have the same classical shadows: conjugating a representation by a
linear isomorphism does not change them. -/
theorem isClassicalShadow_conj_iff [T2Space S] (e : V ≃ₗ[ℂ] W)
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀)) :
    IsClassicalShadow o A ((e.conjAlgEquiv ℂ).toAlgHom.comp ρ) r ↔ IsClassicalShadow o A ρ r := by
  have key : ∀ (x : SkeinAlgebra o ℂ A) (p : Polynomial ℂ) (c : ℂ),
      Polynomial.aeval (((e.conjAlgEquiv ℂ).toAlgHom.comp ρ) x) p = c • (1 : Module.End ℂ W) ↔
        Polynomial.aeval (ρ x) p = c • (1 : Module.End ℂ V) := by
    intro x p c
    have h1 : Polynomial.aeval (((e.conjAlgEquiv ℂ).toAlgHom.comp ρ) x) p =
        e.conjAlgEquiv ℂ (Polynomial.aeval (ρ x) p) :=
      Polynomial.aeval_algHom_apply (e.conjAlgEquiv ℂ).toAlgHom (ρ x) p
    have h2 : c • (1 : Module.End ℂ W) = e.conjAlgEquiv ℂ (c • (1 : Module.End ℂ V)) := by
      rw [map_smul, map_one]
    rw [h1, h2]
    exact (e.conjAlgEquiv ℂ).injective.eq_iff
  constructor
  · intro h
    exact ⟨h.1, h.2.1, fun γ hinj hsm hreg hint g hg =>
      (key _ _ _).1 (h.2.2 γ hinj hsm hreg hint g hg)⟩
  · intro h
    exact ⟨h.1, h.2.1, fun γ hinj hsm hreg hint g hg =>
      (key _ _ _).2 (h.2.2 γ hinj hsm hreg hint g hg)⟩

/-- The base point of the fundamental group is immaterial: a character at `x₀` and its transport
to `x₁` along a path are classical shadows of the same representations. -/
theorem isClassicalShadow_basePoint_iff [T2Space S] {x₁ : S} (p : Path x₀ x₁)
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀))
    (r' : CharacterVariety.characterSet (FundamentalGroup S x₁))
    (hr : ∀ g, r'.1 (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) = r.1 g) :
    IsClassicalShadow o A ρ r ↔ IsClassicalShadow o A ρ r' := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, fun γ hinj hsm hreg hint g hg => ?_⟩
    obtain ⟨g₀, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).surjective g
    rw [hr]
    exact h.2.2 γ hinj hsm hreg hint g₀ ((FundamentalGroup.representsLoop_mulEquivOfPath_iff p).1 hg)
  · intro h
    refine ⟨h.1, h.2.1, fun γ hinj hsm hreg hint g hg => ?_⟩
    rw [← hr]
    exact h.2.2 γ hinj hsm hreg hint _ ((FundamentalGroup.representsLoop_mulEquivOfPath_iff p).2 hg)

/-- A representation on a nonzero space has at most one puncture invariant at a puncture around
which some simple closed curve runs. -/
theorem IsPunctureInvariant.eq [T2Space S] [Nontrivial V]
    {ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V}
    {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {v : Sbar} {p p' : ℂ}
    (h : IsPunctureInvariant o A ρ ι v p) (h' : IsPunctureInvariant o A ρ ι v p')
    {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    (hper : Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ)) : p = p' := by
  have e := (h.2.2 γ hinj hsm hreg hint hper).symm.trans (h'.2.2 γ hinj hsm hreg hint hper)
  have e' : (p - p') • (1 : Module.End ℂ V) = 0 := by rw [sub_smul, e, sub_self]
  rcases smul_eq_zero.1 e' with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact absurd h0 one_ne_zero

/-- An irreducible representation of finite dimension has exactly one puncture invariant at each
puncture, whatever the parameter: a small loop around the puncture has a central class, which
therefore acts by a scalar, and any two such loops have the same class. -/
theorem existsUnique_isPunctureInvariant_of_isIrreducible [T2Space S] [FiniteDimensional ℂ V]
    {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g s : ℕ}
    (hS : Surface.IsPuncturedSurface ι g s) {v : Sbar} (hv : v ∉ Set.range ι)
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : Representation.IsIrreducible (ρ : SkeinAlgebra o ℂ A →* Module.End ℂ V)) :
    ∃! p : ℂ, IsPunctureInvariant o A ρ ι v p := by
  have := Representation.IsIrreducible.nontrivial_space _ hρ
  obtain ⟨γ, hinj, hsm, hreg, hint, f, hf, hC, hV, -⟩ :=
    KCF.exists_smooth_isPeripheralLoopAround o ι hS hv (U := Set.univ) Filter.univ_mem
  have hper : Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ) :=
    Surface.isPeripheralLoopAround_iff.2 ⟨fun h => hv (Set.image_subset_range _ _ h), f, hf, hC, hV⟩
  obtain ⟨p, hp⟩ := Representation.exists_eq_smul_one_of_mem_center ρ hρ
    (KCF.curveClass_mem_center_of_isPeripheralLoopAround o A ι hS hv γ hinj hsm hreg hint hper)
  have h : IsPunctureInvariant o A ρ ι v p :=
    ⟨⟨g, s, hS⟩, hv, fun δ hinjδ hsmδ hregδ hintδ hperδ => by
      rw [KCF.curveClass_eq_of_isPeripheralLoopAround o A ι hS hv δ γ hinjδ hsmδ hregδ hintδ
        hperδ hinj hsm hreg hint hper, hp]⟩
  exact ⟨p, h, fun p' h' => IsPunctureInvariant.eq h' h hinj hsm hreg hint hper⟩

/-- A puncture invariant exists only at a puncture of a punctured surface: the map `ι` presents
`S` as a closed surface with finitely many points removed, and `v` is one of these points. -/
theorem IsPunctureInvariant.isPuncturedSurface [T2Space S]
    {ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V}
    {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {v : Sbar} {p : ℂ}
    (h : IsPunctureInvariant o A ρ ι v p) :
    (∃ g s : ℕ, Surface.IsPuncturedSurface ι g s) ∧ v ∈ (Set.range ι)ᶜ :=
  ⟨h.1, h.2.1⟩

/-- At a point of the surface itself, which is not a puncture, no number is a puncture
invariant. -/
theorem not_isPunctureInvariant_of_mem_range [T2Space S]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    {Sbar : Type*} [TopologicalSpace Sbar] (ι : S → Sbar) {v : Sbar} (hv : v ∈ Set.range ι)
    (p : ℂ) : ¬ IsPunctureInvariant o A ρ ι v p :=
  fun h => h.2.1 hv

/-- Inside a space that is not compact, such as the plane, the surface is not presented as a
closed surface with points removed, and no number is a puncture invariant. -/
theorem not_isPunctureInvariant_of_not_compactSpace [T2Space S]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V) {Sbar : Type*} [TopologicalSpace Sbar]
    (hSbar : ¬ CompactSpace Sbar) (ι : S → Sbar) (v : Sbar) (p : ℂ) :
    ¬ IsPunctureInvariant o A ρ ι v p := by
  rintro ⟨⟨g, s, hS⟩, -⟩
  exact hSbar (Surface.IsOfType.compactSpace hS.1)

/-- On the zero space every number is a puncture invariant at every puncture of a punctured
surface. -/
theorem isPunctureInvariant_of_subsingleton [T2Space S] [Subsingleton V]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V) {Sbar : Type*} [TopologicalSpace Sbar]
    {ι : S → Sbar} {g s : ℕ} (hS : Surface.IsPuncturedSurface ι g s) {v : Sbar}
    (hv : v ∉ Set.range ι) (p : ℂ) : IsPunctureInvariant o A ρ ι v p :=
  ⟨⟨g, s, hS⟩, hv, fun _ _ _ _ _ _ => LinearMap.ext fun _ => Subsingleton.elim _ _⟩

/-- A homeomorphism `e` of the closed surface `Sbar` onto `Sbar'` carries a puncture invariant
at the puncture `v` to a puncture invariant at the puncture `e v`. -/
theorem IsPunctureInvariant.homeomorph_comp [T2Space S]
    {ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V}
    {Sbar Sbar' : Type*} [TopologicalSpace Sbar] [TopologicalSpace Sbar'] {ι : S → Sbar}
    {v : Sbar} {p : ℂ} (h : IsPunctureInvariant o A ρ ι v p) (e : Sbar ≃ₜ Sbar') :
    IsPunctureInvariant o A ρ (fun x : S => e (ι x)) (e v) p := by
  have hr : (Set.range fun x : S => e (ι x))ᶜ = e '' (Set.range ι)ᶜ := by
    have h1 : (Set.range fun x : S => e (ι x)) = e '' Set.range ι := by
      rw [← Set.range_comp]
      rfl
    rw [h1, Set.image_compl_eq e.bijective]
  obtain ⟨⟨g, s, hS⟩, hv, h⟩ := h
  refine ⟨⟨g, s, Surface.PuncturedSanity.IsPuncturedSurface.homeomorph_comp hS e⟩, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact hv ⟨x, e.injective hx⟩
  · intro γ h1 h2 h3 h4 h5
    refine h γ h1 h2 h3 h4 ?_
    have h6 := Surface.PeripheralAroundSanity.isPeripheralLoopAround_image_homeomorph e.symm h5
    have h7 : e.symm '' ((fun x : S => e (ι x)) '' Set.range γ) = ι '' Set.range γ := by
      rw [← Set.image_comp]
      congr 1
      ext x
      simp
    have h8 : e.symm '' (e '' (Set.range ι)ᶜ) = (Set.range ι)ᶜ := by
      rw [← Set.image_comp]
      simp
    rwa [hr, h8, e.symm_apply_apply, h7] at h6

/-- The puncture invariants do not depend on the closed surface in which the punctured surface is
presented: a homeomorphism `e` of `Sbar` onto `Sbar'` carries the presentation `ι` to the
presentation `fun x => e (ι x)` and the puncture `v` to the puncture `e v`, and the puncture
invariants at `e v` in the second presentation are those at `v` in the first. -/
theorem isPunctureInvariant_homeomorph_iff [T2Space S] (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    {Sbar Sbar' : Type*} [TopologicalSpace Sbar] [TopologicalSpace Sbar'] (ι : S → Sbar)
    (e : Sbar ≃ₜ Sbar') (v : Sbar) (p : ℂ) :
    IsPunctureInvariant o A ρ (fun x : S => e (ι x)) (e v) p ↔
      IsPunctureInvariant o A ρ ι v p := by
  refine ⟨fun h => ?_, fun h => IsPunctureInvariant.homeomorph_comp h e⟩
  have h1 := IsPunctureInvariant.homeomorph_comp h e.symm
  simpa using h1

/-- Two presentations `ι : S → Sbar` and `ι' : S → Sbar'` of one punctured surface have the same
puncture invariants: the homeomorphism `e` of `Sbar` onto `Sbar'` that carries `ι` to `ι'`
(there is exactly one) carries the punctures of the first presentation onto the punctures of the
second, and the puncture invariants at `e v` in the second are those at `v` in the first. -/
theorem exists_homeomorph_forall_isPunctureInvariant_iff [T2Space S]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V) {Sbar Sbar' : Type*} [TopologicalSpace Sbar]
    [TopologicalSpace Sbar'] {ι : S → Sbar} {ι' : S → Sbar'} {g s g' s' : ℕ}
    (hS : Surface.IsPuncturedSurface ι g s) (hS' : Surface.IsPuncturedSurface ι' g' s') :
    ∃ e : Sbar ≃ₜ Sbar', (∀ x : S, e (ι x) = ι' x) ∧
      (∀ v : Sbar, e v ∈ (Set.range ι')ᶜ ↔ v ∈ (Set.range ι)ᶜ) ∧
      ∀ (v : Sbar) (p : ℂ),
        IsPunctureInvariant o A ρ ι' (e v) p ↔ IsPunctureInvariant o A ρ ι v p := by
  obtain ⟨e, he, -⟩ := Surface.PuncturedSanity.IsPuncturedSurface.existsUnique_homeomorph hS hS'
  have hι : ι' = fun x : S => e (ι x) := funext fun x => (he x).symm
  refine ⟨e, he, fun v => ?_, fun v p => ?_⟩
  · rw [hι]
    simp only [Set.mem_compl_iff, Set.mem_range, not_iff_not]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, e.injective hx⟩, fun ⟨x, hx⟩ => ⟨x, congrArg e hx⟩⟩
  · rw [hι]
    exact isPunctureInvariant_homeomorph_iff ρ ι e v p

/-- On a path-connected surface every closed curve is represented by some element of the
fundamental group, so the classical shadow relation constrains the character on every simple
closed curve. -/
theorem IsClassicalShadow.exists_apply [T2Space S] [PathConnectedSpace S]
    {ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V}
    {r : CharacterVariety.characterSet (FundamentalGroup S x₀)}
    (h : IsClassicalShadow o A ρ r) {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) :
    ∃ g : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop g γ ∧
      Polynomial.aeval (ρ (curveClass o ℂ A (Set.range γ)))
        (Polynomial.Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2))) = -(r.1 g) • (1 : Module.End ℂ V) := by
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x₀ γ
  exact ⟨g, hg, h.2.2 γ hinj hsm hreg hint g hg⟩

/-! ### The relation between the two invariants -/

/-- On a nonzero space, a puncture invariant `p` and a classical shadow `r` of a representation
are related by `T_N (p) = -Tr r (P)` for every small loop `P` around the puncture: both say what
the class of `P` does. -/
theorem IsPunctureInvariant.eval_chebyshev_eq_neg [T2Space S] [Nontrivial V]
    {ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V} {Sbar : Type*} [TopologicalSpace Sbar]
    {ι : S → Sbar} {v : Sbar} {p : ℂ} (hp : IsPunctureInvariant o A ρ ι v p)
    {r : CharacterVariety.characterSet (FundamentalGroup S x₀)}
    (h : IsClassicalShadow o A ρ r) {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    (hper : Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ))
    {g : FundamentalGroup S x₀} (hg : FundamentalGroup.RepresentsLoop g γ) :
    (Polynomial.Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2))).eval p = -(r.1 g) := by
  have e := h.2.2 γ hinj hsm hreg hint g hg
  rw [hp.2.2 γ hinj hsm hreg hint hper, ← Algebra.algebraMap_eq_smul_one,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, Algebra.algebraMap_eq_smul_one] at e
  have e' : ((Polynomial.Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2))).eval p - -(r.1 g)) •
      (1 : Module.End ℂ V) = 0 := by rw [sub_smul, e, sub_self]
  rcases smul_eq_zero.1 e' with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact absurd h0 one_ne_zero

/-- When `A ^ 2` is a root of unity of order `N` and the classical shadow is given, there are at
most `N` possible values for the puncture invariant at a puncture, whatever the representation:
the roots of the polynomial `T_N + Tr r (P)`, of degree `N`. -/
theorem exists_finset_card_le_forall_isPunctureInvariant_mem [T2Space S]
    (o : Manifold.Orientation I S) (hA : 0 < orderOf ((A : ℂ) ^ 2))
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀))
    {Sbar : Type*} [TopologicalSpace Sbar] (ι : S → Sbar) (v : Sbar)
    {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    (hper : Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ))
    {g : FundamentalGroup S x₀} (hg : FundamentalGroup.RepresentsLoop g γ) :
    ∃ s : Finset ℂ, s.card ≤ orderOf ((A : ℂ) ^ 2) ∧
      ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [Nontrivial V]
        (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V) (p : ℂ),
        IsClassicalShadow o A ρ r → IsPunctureInvariant o A ρ ι v p → p ∈ s := by
  set N := orderOf ((A : ℂ) ^ 2) with hN
  set q : Polynomial ℂ := Polynomial.Chebyshev.C ℂ N + Polynomial.C (r.1 g) with hq
  have hdeg : q.natDegree = N := by
    rw [hq, Polynomial.natDegree_add_C, Polynomial.Chebyshev.natDegree_C_natCast]
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  refine ⟨q.roots.toFinset, ?_, ?_⟩
  · calc q.roots.toFinset.card ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ = N := hdeg
  · intro V _ _ _ ρ p h hp
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot, hq,
      Polynomial.eval_add, Polynomial.eval_C,
      IsPunctureInvariant.eval_chebyshev_eq_neg hp h hinj hsm hreg hint hper hg, neg_add_cancel]

/-! ### Curves bounding a coordinate disc -/

/-- **A curve bounding a disc, for every representation.**  Let `ψ` be a coordinate square of the
surface: a smooth map of the plane with invertible differential, injective on the square
`[-3, 3]²`.  Every representation `ρ` sends the class of the image of the circle of radius `3/2`
to the scalar `-(A² + A⁻²)`, so that `T_N (ρ [γ]) = (-1) ^ N · 2`, where `N` is the order of
`A ^ 2`. -/
theorem aeval_curveClass_coordinateCircle [T2Space S] (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    {ψ : EuclideanSpace ℝ (Fin 2) → S} (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (hinj : Set.InjOn ψ {x | ∀ k, |x k| ≤ 3}) :
    Polynomial.aeval
        (ρ (curveClass o ℂ A (ψ '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2))))
        (Polynomial.Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2))) =
      ((-1) ^ orderOf ((A : ℂ) ^ 2) * 2 : ℂ) • (1 : Module.End ℂ V) := by
  have hc : curveClass o ℂ A (ψ '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2)) =
      -((((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ))) •
        (1 : SkeinModule (thickenedOrientation o) ℂ A)) := by
    rw [← range_chartCircle ψ hψ.continuous]
    exact curveClass_range_chartCircle o ℂ A hψ hbij hinj
  have hab : (A : ℂ) * (A : ℂ) * (((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) = 1 := by
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul]
  have ha : ((A : ℂ) * (A : ℂ)) ^ orderOf ((A : ℂ) ^ 2) = 1 := by
    rw [← sq]
    exact pow_orderOf_eq_one _
  have hb : (((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) ^ orderOf ((A : ℂ) ^ 2) = 1 := by
    have h := congrArg (fun z : ℂ => z ^ orderOf ((A : ℂ) ^ 2)) hab
    simp only [mul_pow, one_pow] at h
    rw [← mul_pow, ← mul_pow, ha, one_mul] at h
    exact h
  rw [hc, map_neg, map_smul, map_one, ← neg_smul, ← Algebra.algebraMap_eq_smul_one,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, Algebra.algebraMap_eq_smul_one,
    Polynomial.Chebyshev.C_eval_neg, Polynomial.Chebyshev.eval_C_add_of_mul_eq_one hab, ha, hb,
    one_add_one_eq_two]

/-- **On curves bounding a disc the relation holds for every representation, when `N` is odd.**
If the order `N` of `A ^ 2` is odd, then on the circle of radius `3/2` of a coordinate square,
run by the unit circle, the relation `T_N (ρ [γ]) = -Tr r (γ) Id` holds for every representation
`ρ` and every character `r`: the curve is null-homotopic, the trace of `r` on it is `2`, and
`T_N (-(A² + A⁻²)) = -2`. -/
theorem aeval_curveClass_coordinateCircle_of_odd [T2Space S] (hN : Odd (orderOf ((A : ℂ) ^ 2)))
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀))
    {ψ : EuclideanSpace ℝ (Fin 2) → S} (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (hinj : Set.InjOn ψ {x | ∀ k, |x k| ≤ 3}) (γ : C(Circle, S))
    (hγ : ∀ z : Circle, γ z = ψ !₂[3 / 2 * (z : ℂ).re, 3 / 2 * (z : ℂ).im])
    {g : FundamentalGroup S x₀} (hg : FundamentalGroup.RepresentsLoop g γ) :
    Polynomial.aeval (ρ (curveClass o ℂ A (Set.range γ)))
        (Polynomial.Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2))) = -(r.1 g) • (1 : Module.End ℂ V) := by
  have hγ' : γ = chartCircle ψ hψ.continuous := ContinuousMap.ext hγ
  have hg1 : g = 1 := by
    rw [hg.eq_one_iff_nullhomotopic, hγ']
    exact nullhomotopic_chartCircle ψ hψ.continuous
  have hr : r.1 g = 2 := by rw [hg1, character_apply_one]
  rw [hγ', range_chartCircle, aeval_curveClass_coordinateCircle ρ hψ hbij hinj, hr, hN.neg_one_pow]
  norm_num

/-- **The order must be odd.**  If a representation on a nonzero space of the skein algebra of a
path-connected surface containing a coordinate square has a classical shadow, then the order `N`
of `A ^ 2` is odd; in particular `A ^ 2` is a root of unity.  On the circle of a coordinate square
the relation reads `(-1) ^ N · 2 = -2`. -/
theorem IsClassicalShadow.odd_orderOf [T2Space S] [Nontrivial V] [PathConnectedSpace S]
    {ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V}
    {r : CharacterVariety.characterSet (FundamentalGroup S x₀)} (h : IsClassicalShadow o A ρ r)
    {ψ : EuclideanSpace ℝ (Fin 2) → S} (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (hinj : Set.InjOn ψ {x | ∀ k, |x k| ≤ 3}) (hint : ∀ x, I.IsInteriorPoint (ψ x)) :
    Odd (orderOf ((A : ℂ) ^ 2)) := by
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x₀ (chartCircle ψ hψ.continuous)
  have hg1 : g = 1 := by
    rw [hg.eq_one_iff_nullhomotopic]
    exact nullhomotopic_chartCircle ψ hψ.continuous
  have hr : r.1 g = 2 := by rw [hg1, character_apply_one]
  have e := h.2.2 (chartCircle ψ hψ.continuous) (chartCircle_injective hψ.continuous hinj)
    (contMDiff_chartCircle_exp hψ) (mfderiv_chartCircle_exp_ne_zero hψ hbij)
    (fun z => hint _) g hg
  rw [range_chartCircle, aeval_curveClass_coordinateCircle ρ hψ hbij hinj, hr] at e
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  rw [hodd.neg_one_pow, one_mul] at e
  have e' : ((2 : ℂ) - -2) • (1 : Module.End ℂ V) = 0 := by rw [sub_smul, e, sub_self]
  rcases smul_eq_zero.1 e' with h0 | h0
  · norm_num at h0
  · exact absurd h0 one_ne_zero

/-- **The plane at a parameter of even order.**  On the plane with its standard orientation, when
the order of `A ^ 2` is even, no representation on a nonzero space has a classical shadow.  This
covers `A = i`, where `A ^ 2 = -1` has order `2`, and every `A` with `A ^ 2` not a root of unity,
where the order is `0` by convention and `T_0 = 2`. -/
theorem not_isClassicalShadow_plane_of_even [Nontrivial V] {A : ℂˣ}
    (hA : Even (orderOf ((A : ℂ) ^ 2)))
    (ρ : SkeinAlgebra (Manifold.Orientation.euclidean 2) ℂ A →ₐ[ℂ] Module.End ℂ V)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (r : CharacterVariety.characterSet (FundamentalGroup (EuclideanSpace ℝ (Fin 2)) x₀)) :
    ¬ IsClassicalShadow (Manifold.Orientation.euclidean 2) A ρ r := by
  intro h
  refine Nat.not_odd_iff_even.2 hA (IsClassicalShadow.odd_orderOf h (ψ := id) contMDiff_id
    (fun x => ?_) (Set.injOn_id _) (fun x => BoundarylessManifold.isInteriorPoint))
  rw [mfderiv_id]
  exact Function.bijective_id

/-- A representation at a parameter `A` with `A ^ 2` not a root of unity has no classical shadow
on the plane, on a nonzero space: with `N = 0` the relation would read `2 = -2` on a curve
bounding a disc. -/
theorem not_isClassicalShadow_plane_of_not_isOfFinOrder [Nontrivial V] {A : ℂˣ}
    (hA : ¬ IsOfFinOrder ((A : ℂ) ^ 2))
    (ρ : SkeinAlgebra (Manifold.Orientation.euclidean 2) ℂ A →ₐ[ℂ] Module.End ℂ V)
    {x₀ : EuclideanSpace ℝ (Fin 2)}
    (r : CharacterVariety.characterSet (FundamentalGroup (EuclideanSpace ℝ (Fin 2)) x₀)) :
    ¬ IsClassicalShadow (Manifold.Orientation.euclidean 2) A ρ r :=
  not_isClassicalShadow_plane_of_even (by rw [orderOf_eq_zero hA]; exact Even.zero) ρ r

/-! ### The augmentation at a sixth root of unity -/

/-- The augmentation representation at `A = 1/2 + (√3/2) i` is irreducible, as the theorems
require. -/
theorem isIrreducible_augmentationRep [T2Space S] (o : Manifold.Orientation I S) :
    Representation.IsIrreducible
      (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv :
        SkeinAlgebra o ℂ SixthRoot.unit →* Module.End ℂ ℂ) :=
  SkeinAlgebra.isIrreducible_augmentationRep o SixthRoot.unit SixthRoot.unit_add_inv

/-- In the augmentation representation, the Chebyshev polynomial `T_3` of the class of a curve is
`-2` times the identity. -/
theorem aeval_augmentationRep_curveClass [T2Space S] (o : Manifold.Orientation I S) (C : Set S) :
    Polynomial.aeval
        (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv
          (curveClass o ℂ SixthRoot.unit C))
        (Polynomial.Chebyshev.C ℂ (orderOf ((SixthRoot.unit : ℂ) ^ 2))) =
      (-2 : ℂ) • (1 : Module.End ℂ ℂ) := by
  have h1 : (1 : Module.End ℂ ℂ) = algebraMap ℂ (Module.End ℂ ℂ) 1 := (map_one _).symm
  rw [SkeinAlgebra.augmentationRep_curveClass, SixthRoot.orderOf_sq, Nat.cast_ofNat, h1,
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, SixthRoot.eval_C_three_one,
    Algebra.algebraMap_eq_smul_one, ← h1]

/-- The trivial character, with value `2` everywhere, is a classical shadow of the augmentation
representation at `A = 1/2 + (√3/2) i`, on every surface: `T_3 (1) = -2`. -/
theorem isClassicalShadow_augmentationRep [T2Space S] [Fact (Module.finrank ℝ E = 2)] [PathConnectedSpace S] (o : Manifold.Orientation I S)
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀)) (hr : ∀ g, r.1 g = 2) :
    IsClassicalShadow o SixthRoot.unit
      (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv) r := by
  refine ⟨Fact.out, inferInstance, fun γ _ _ _ _ g _ => ?_⟩
  rw [aeval_augmentationRep_curveClass, hr]

/-- The trivial character is a character: the classical shadow of the example exists. -/
theorem exists_character_eq_two (G : Type*) [Group G] :
    ∃ r : CharacterVariety.characterSet G, ∀ g, r.1 g = 2 := by
  refine ⟨⟨CharacterVariety.character 1, 1, rfl⟩, fun g => ?_⟩
  show Matrix.trace ((1 : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ) g).1 = 2
  simp

/-- A classical shadow of the augmentation representation on the punctured plane has trace `2`
on the unit circle. -/
theorem IsClassicalShadow.apply_unitCircle
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) Surface.PuncturedPlane.opens}
    {x₀ : Surface.PuncturedPlane.opens}
    {r : CharacterVariety.characterSet (FundamentalGroup Surface.PuncturedPlane.opens x₀)}
    (h : IsClassicalShadow o SixthRoot.unit
      (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv) r)
    {g : FundamentalGroup Surface.PuncturedPlane.opens x₀}
    (hg : FundamentalGroup.RepresentsLoop g Surface.PuncturedPlane.unitCircle) : r.1 g = 2 := by
  have e := h.2.2 Surface.PuncturedPlane.unitCircle Surface.PuncturedPlane.unitCircle_injective
    Surface.PuncturedPlane.contMDiff_unitCircle Surface.PuncturedPlane.mfderiv_unitCircle_ne_zero
    (fun z => Surface.PuncturedPlane.isInteriorPoint _) g hg
  rw [aeval_augmentationRep_curveClass] at e
  have e' : ((-2 : ℂ) + r.1 g) • (1 : Module.End ℂ ℂ) = 0 := by
    rw [add_smul, e, neg_smul, neg_add_cancel]
  rcases smul_eq_zero.1 e' with h0 | h0
  · linear_combination h0
  · exact absurd h0 one_ne_zero

/-- On the punctured plane, a character with trace `-2` on the unit circle is not a classical
shadow of the augmentation representation. -/
theorem not_isClassicalShadow_augmentationRep
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) Surface.PuncturedPlane.opens)
    (r : CharacterVariety.characterSet (FundamentalGroup Surface.PuncturedPlane.opens
      (Surface.PuncturedPlane.unitCircle 1)))
    (hr : ∀ g, FundamentalGroup.RepresentsLoop g Surface.PuncturedPlane.unitCircle →
      r.1 g = -2) :
    ¬ IsClassicalShadow o SixthRoot.unit
      (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv) r := by
  intro h
  have hg := FundamentalGroup.representsLoop_circleClass Surface.PuncturedPlane.unitCircle
  have h2 := IsClassicalShadow.apply_unitCircle h hg
  rw [hr _ hg] at h2
  norm_num at h2

/-- Such a character exists: on the punctured plane, some character is not a classical shadow of
the augmentation representation. -/
theorem exists_not_isClassicalShadow
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) Surface.PuncturedPlane.opens) :
    ∃ r : CharacterVariety.characterSet (FundamentalGroup Surface.PuncturedPlane.opens
      (Surface.PuncturedPlane.unitCircle 1)),
      ¬ IsClassicalShadow o SixthRoot.unit
        (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv) r := by
  obtain ⟨r, hr⟩ := Surface.PuncturedPlane.exists_character_eq_neg_two
    (Surface.PuncturedPlane.unitCircle 1)
  exact ⟨r, not_isClassicalShadow_augmentationRep o r hr⟩

/-- Every puncture invariant of the augmentation representation is `1`: the class of every
curve acts as the identity. -/
theorem isPunctureInvariant_augmentationRep [T2Space S] (o : Manifold.Orientation I S)
    {Sbar : Type*}
    [TopologicalSpace Sbar] {ι : S → Sbar} {g s : ℕ} (hS : Surface.IsPuncturedSurface ι g s)
    {v : Sbar} (hv : v ∉ Set.range ι) :
    IsPunctureInvariant o SixthRoot.unit
      (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv) ι v 1 := by
  refine ⟨⟨g, s, hS⟩, hv, fun γ _ _ _ _ _ => ?_⟩
  rw [SkeinAlgebra.augmentationRep_curveClass, one_smul]

/-- At the puncture `0` of the punctured plane, the Riemann sphere without `0` and `∞`, the
puncture invariant of the augmentation representation is `1` and no other number: the unit
circle is a small loop around it. -/
theorem isPunctureInvariant_augmentationRep_zero_iff
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) Surface.PuncturedPlane.opens) (p : ℂ) :
    IsPunctureInvariant o SixthRoot.unit
      (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv)
      (fun z : Surface.PuncturedPlane.opens => ((z : ℂ) : OnePoint ℂ))
      ((0 : ℂ) : OnePoint ℂ) p ↔ p = 1 := by
  have h1 := isPunctureInvariant_augmentationRep o
    Surface.PuncturedPlane.isPuncturedSurface_toSphere
    Surface.PuncturedPlane.coe_zero_notMem_range_toSphere
  constructor
  · intro h
    exact IsPunctureInvariant.eq h h1
      Surface.PuncturedPlane.unitCircle_injective Surface.PuncturedPlane.contMDiff_unitCircle
      Surface.PuncturedPlane.mfderiv_unitCircle_ne_zero
      (fun z => Surface.PuncturedPlane.isInteriorPoint _)
      Surface.PuncturedPlane.isPeripheralLoopAround_unitCircle_toSphere
  · rintro rfl
    exact h1

/-- In the plane, which is not a closed surface, the origin is not a puncture of the punctured
plane in the sense of the definition, and the augmentation representation has no puncture
invariant there. -/
theorem not_isPunctureInvariant_augmentationRep_plane
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) Surface.PuncturedPlane.opens) (p : ℂ) :
    ¬ IsPunctureInvariant o SixthRoot.unit
      (SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv)
      (fun z : Surface.PuncturedPlane.opens => (z : ℂ)) 0 p :=
  not_isPunctureInvariant_of_not_compactSpace _
    (fun h => NormedSpace.noncompactSpace ℝ ℂ |>.noncompact_univ h.isCompact_univ) _ _ _

/-- In the example the puncture invariant `1` and the classical shadow, of trace `2` on the unit
circle, satisfy the relation `T_N (p) = -Tr r (P)` of the theorem, with `N = 3`. -/
theorem eval_chebyshev_punctureInvariant :
    (Polynomial.Chebyshev.C ℂ (orderOf ((SixthRoot.unit : ℂ) ^ 2))).eval 1 = -(2 : ℂ) := by
  rw [SixthRoot.orderOf_sq, Nat.cast_ofNat, SixthRoot.eval_C_three_one]

/-! ### Representations in which every link class acts as the identity

The tests of this section do not name the example: they hold for every representation `ρ` with
`ρ [L] = 1` for all framed links `L`, at a parameter `A` such that `A ^ 2` has order `3`.  The
last test of the section shows that such a representation exists, and is of the kind that the
theorems are about. -/

/-- When every link class acts as the identity and `A ^ 2` has order `3`, the Chebyshev
polynomial `T_3` of the class of a curve acts as `T_3 (1) = -2` times the identity. -/
theorem aeval_curveClass_of_forall_mk_eq_one [T2Space S] (hA : orderOf ((A : ℂ) ^ 2) = 3)
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = 1) (C : Set S) :
    Polynomial.aeval (ρ (curveClass o ℂ A C))
        (Polynomial.Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2))) =
      (-2 : ℂ) • (1 : Module.End ℂ V) := by
  have h1 : (1 : Module.End ℂ V) = algebraMap ℂ (Module.End ℂ V) 1 := (map_one _).symm
  have h2 : ρ (curveClass o ℂ A C) = 1 := hρ _
  rw [h2, hA, Nat.cast_ofNat, h1, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
    SixthRoot.eval_C_three_one, Algebra.algebraMap_eq_smul_one, ← h1]

/-- **Example.**  If every link class acts as the identity and `A ^ 2` has order `3`, the
trivial character, with value `2` everywhere, is a classical shadow: `T_3 (1) = -2`. -/
theorem isClassicalShadow_of_forall_mk_eq_one [T2Space S] [Fact (Module.finrank ℝ E = 2)] [PathConnectedSpace S] (hA : orderOf ((A : ℂ) ^ 2) = 3)
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = 1)
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀)) (hr : ∀ g, r.1 g = 2) :
    IsClassicalShadow o A ρ r := by
  refine ⟨Fact.out, inferInstance, fun γ _ _ _ _ g _ => ?_⟩
  rw [aeval_curveClass_of_forall_mk_eq_one hA ρ hρ, hr]

/-- **Value.**  If every link class acts as the identity on a nonzero space and `A ^ 2` has order
`3`, a classical shadow has trace `2` on every simple closed curve. -/
theorem IsClassicalShadow.apply_eq_two [T2Space S] [Nontrivial V] (hA : orderOf ((A : ℂ) ^ 2) = 3)
    {ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V}
    (hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = 1)
    {r : CharacterVariety.characterSet (FundamentalGroup S x₀)}
    (h : IsClassicalShadow o A ρ r) {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) {g : FundamentalGroup S x₀}
    (hg : FundamentalGroup.RepresentsLoop g γ) : r.1 g = 2 := by
  have e := h.2.2 γ hinj hsm hreg hint g hg
  rw [aeval_curveClass_of_forall_mk_eq_one hA ρ hρ] at e
  have e' : ((-2 : ℂ) + r.1 g) • (1 : Module.End ℂ V) = 0 := by
    rw [add_smul, e, neg_smul, neg_add_cancel]
  rcases smul_eq_zero.1 e' with h0 | h0
  · linear_combination h0
  · exact absurd h0 one_ne_zero

/-- **Example.**  If every link class acts as the identity, the number `1` is a puncture
invariant at every puncture of a punctured surface. -/
theorem isPunctureInvariant_of_forall_mk_eq_one [T2Space S]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = 1)
    {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g s : ℕ}
    (hS : Surface.IsPuncturedSurface ι g s) {v : Sbar} (hv : v ∉ Set.range ι) :
    IsPunctureInvariant o A ρ ι v 1 := by
  refine ⟨⟨g, s, hS⟩, hv, fun γ _ _ _ _ _ => ?_⟩
  have h2 : ρ (curveClass o ℂ A (Set.range γ)) = 1 := hρ _
  rw [h2, one_smul]

/-- **Value.**  If every link class acts as the identity on a nonzero space, the puncture
invariant at a puncture around which some simple closed curve runs is `1`, and no other
number. -/
theorem isPunctureInvariant_iff_of_forall_mk_eq_one [T2Space S] [Nontrivial V]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = 1)
    {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g s : ℕ}
    (hS : Surface.IsPuncturedSurface ι g s) {v : Sbar} (hv : v ∉ Set.range ι)
    {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    (hper : Surface.IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' Set.range γ)) (p : ℂ) :
    IsPunctureInvariant o A ρ ι v p ↔ p = 1 := by
  constructor
  · intro h
    exact IsPunctureInvariant.eq h (isPunctureInvariant_of_forall_mk_eq_one ρ hρ hS hv) hinj hsm
      hreg hint hper
  · rintro rfl
    exact isPunctureInvariant_of_forall_mk_eq_one ρ hρ hS hv

/-- **An example of the kind of the theorems.**  On every oriented surface there are a primitive
cube root `A` of `-1` and an irreducible representation of the skein algebra on `ℂ` in which
every link class acts as the identity; the trivial character is a classical shadow of it and,
when the surface is presented as a punctured surface, `1` is a puncture invariant of it at every
puncture, in accordance with `T_3 (1) = -2`. -/
theorem exists_irreducible_isClassicalShadow_isPunctureInvariant [T2Space S] [Fact (Module.finrank ℝ E = 2)] [PathConnectedSpace S]
    (o : Manifold.Orientation I S)
    (x₀ : S) {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g s : ℕ}
    (hS : Surface.IsPuncturedSurface ι g s) :
    ∃ (A : ℂˣ) (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ ℂ)
      (r : CharacterVariety.characterSet (FundamentalGroup S x₀)),
      (A : ℂ) ^ 3 = -1 ∧ (∀ n : ℕ, 0 < n → n < 3 → (A : ℂ) ^ n ≠ -1) ∧
      Representation.IsIrreducible (ρ : SkeinAlgebra o ℂ A →* Module.End ℂ ℂ) ∧
      (∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
        ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = 1) ∧
      (∀ g, r.1 g = 2) ∧ IsClassicalShadow o A ρ r ∧
      (∀ v ∈ (Set.range ι)ᶜ, IsPunctureInvariant o A ρ ι v 1) ∧
      (Polynomial.Chebyshev.C ℂ 3).eval (1 : ℂ) = -2 := by
  obtain ⟨r, hr⟩ := exists_character_eq_two (FundamentalGroup S x₀)
  have hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv
        (SkeinModule.mk (thickenedOrientation o) ℂ SixthRoot.unit L) = 1 :=
    SkeinAlgebra.augmentationRep_mk o ℂ SixthRoot.unit SixthRoot.unit_add_inv
  exact ⟨SixthRoot.unit, SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv,
    r, SixthRoot.unit_pow_three, fun n h0 h3 => SixthRoot.unit_pow_ne_neg_one h0 h3,
    isIrreducible_augmentationRep o, hρ, hr,
    isClassicalShadow_of_forall_mk_eq_one SixthRoot.orderOf_sq _ hρ r hr,
    fun v hv => isPunctureInvariant_of_forall_mk_eq_one _ hρ hS hv, SixthRoot.eval_C_three_one⟩

/-! ### The punctured plane -/

/-- The punctured plane: the open set of nonzero complex numbers, the Riemann sphere without its
two points `0` and `∞`. -/
def puncturedPlane : TopologicalSpace.Opens ℂ := ⟨{z | z ≠ 0}, isOpen_ne⟩

local instance : PathConnectedSpace puncturedPlane :=
  inferInstanceAs (PathConnectedSpace Surface.PuncturedPlane.opens)

/-- **Non-example.**  On the punctured plane, a representation on a nonzero space in which every
link class acts as the identity, with `A ^ 2` of order `3`, has characters that are not its
classical shadow: those with a trace other than `2` on the unit circle. -/
theorem exists_not_isClassicalShadow_puncturedPlane
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane) [Nontrivial V]
    (hA : orderOf ((A : ℂ) ^ 2) = 3) (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) (puncturedPlane × ℝ),
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = 1) :
    ∃ r : CharacterVariety.characterSet
        (FundamentalGroup puncturedPlane (⟨1, one_ne_zero⟩ : puncturedPlane)),
      ¬ IsClassicalShadow o A ρ r := by
  obtain ⟨r, hr⟩ := Surface.PuncturedPlane.exists_character_eq_neg_two
    (Surface.PuncturedPlane.unitCircle 1)
  refine ⟨r, fun h => ?_⟩
  have hg := FundamentalGroup.representsLoop_circleClass Surface.PuncturedPlane.unitCircle
  have h2 := IsClassicalShadow.apply_eq_two hA hρ h
    Surface.PuncturedPlane.unitCircle_injective Surface.PuncturedPlane.contMDiff_unitCircle
    Surface.PuncturedPlane.mfderiv_unitCircle_ne_zero
    (fun _ => Surface.PuncturedPlane.isInteriorPoint _) hg
  rw [hr _ hg] at h2
  norm_num at h2

/-- **Value.**  On the punctured plane, the Riemann sphere without `0` and `∞`, a representation
on a nonzero space in which every link class acts as the identity has puncture invariant `1`,
and no other, at the puncture `0`: the unit circle is a small loop around it. -/
theorem isPunctureInvariant_puncturedPlane_iff
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane) [Nontrivial V]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) (puncturedPlane × ℝ),
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = 1) (p : ℂ) :
    IsPunctureInvariant o A ρ (fun z : puncturedPlane => ((z : ℂ) : OnePoint ℂ))
      ((0 : ℂ) : OnePoint ℂ) p ↔ p = 1 :=
  isPunctureInvariant_iff_of_forall_mk_eq_one ρ hρ
    Surface.PuncturedPlane.isPuncturedSurface_toSphere
    Surface.PuncturedPlane.coe_zero_notMem_range_toSphere
    Surface.PuncturedPlane.unitCircle_injective Surface.PuncturedPlane.contMDiff_unitCircle
    Surface.PuncturedPlane.mfderiv_unitCircle_ne_zero
    (fun _ => Surface.PuncturedPlane.isInteriorPoint _)
    Surface.PuncturedPlane.isPeripheralLoopAround_unitCircle_toSphere p

/-- **Value.**  The unit circle is also a small loop around the other puncture `∞` of the
punctured plane, and the puncture invariant there is `1` as well. -/
theorem isPunctureInvariant_puncturedPlane_infty_iff
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane) [Nontrivial V]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) (puncturedPlane × ℝ),
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = 1) (p : ℂ) :
    IsPunctureInvariant o A ρ (fun z : puncturedPlane => ((z : ℂ) : OnePoint ℂ))
      (OnePoint.infty : OnePoint ℂ) p ↔ p = 1 :=
  isPunctureInvariant_iff_of_forall_mk_eq_one ρ hρ
    Surface.PuncturedPlane.isPuncturedSurface_toSphere
    Surface.PuncturedPlane.infty_notMem_range_toSphere
    Surface.PuncturedPlane.unitCircle_injective Surface.PuncturedPlane.contMDiff_unitCircle
    Surface.PuncturedPlane.mfderiv_unitCircle_ne_zero
    (fun _ => Surface.PuncturedPlane.isInteriorPoint _)
    Surface.PuncturedPlane.isPeripheralLoopAround_unitCircle_toSphere_infty p

/-- **Non-example.**  A point of the punctured plane itself, such as `1`, is not a puncture, and
no number is a puncture invariant there. -/
theorem not_isPunctureInvariant_puncturedPlane_one
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane)
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V) (p : ℂ) :
    ¬ IsPunctureInvariant o A ρ (fun z : puncturedPlane => ((z : ℂ) : OnePoint ℂ))
      ((1 : ℂ) : OnePoint ℂ) p :=
  not_isPunctureInvariant_of_mem_range ρ _ ⟨⟨1, one_ne_zero⟩, rfl⟩ p

/-- **The example on the punctured plane.**  The punctured plane has an orientation, a primitive
cube root `A` of `-1` and an irreducible representation of its skein algebra on `ℂ` which has a
classical shadow, has characters that are not its classical shadow, and whose puncture invariant
at the puncture `0` of the Riemann sphere is `1` and no other number. -/
theorem exists_irreducible_puncturedPlane :
    ∃ (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane) (A : ℂˣ)
      (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ ℂ),
      (A : ℂ) ^ 3 = -1 ∧ (∀ n : ℕ, 0 < n → n < 3 → (A : ℂ) ^ n ≠ -1) ∧
      Representation.IsIrreducible (ρ : SkeinAlgebra o ℂ A →* Module.End ℂ ℂ) ∧
      (∃ r : CharacterVariety.characterSet
          (FundamentalGroup puncturedPlane (⟨1, one_ne_zero⟩ : puncturedPlane)),
        IsClassicalShadow o A ρ r) ∧
      (∃ r : CharacterVariety.characterSet
          (FundamentalGroup puncturedPlane (⟨1, one_ne_zero⟩ : puncturedPlane)),
        ¬ IsClassicalShadow o A ρ r) ∧
      ∀ p : ℂ, IsPunctureInvariant o A ρ (fun z : puncturedPlane => ((z : ℂ) : OnePoint ℂ))
        ((0 : ℂ) : OnePoint ℂ) p ↔ p = 1 := by
  obtain ⟨o⟩ := Surface.PuncturedPlane.nonempty_orientation
  have hρ : ∀ L : FramedLink ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) (puncturedPlane × ℝ),
      SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv
        (SkeinModule.mk (thickenedOrientation o) ℂ SixthRoot.unit L) = 1 :=
    SkeinAlgebra.augmentationRep_mk o ℂ SixthRoot.unit SixthRoot.unit_add_inv
  obtain ⟨r, hr⟩ := exists_character_eq_two
    (FundamentalGroup puncturedPlane (⟨1, one_ne_zero⟩ : puncturedPlane))
  exact ⟨o, SixthRoot.unit,
    SkeinAlgebra.augmentationRep o ℂ SixthRoot.unit SixthRoot.unit_add_inv,
    SixthRoot.unit_pow_three, fun n h0 h3 => SixthRoot.unit_pow_ne_neg_one h0 h3,
    isIrreducible_augmentationRep o,
    ⟨r, isClassicalShadow_of_forall_mk_eq_one SixthRoot.orderOf_sq _ hρ r hr⟩,
    exists_not_isClassicalShadow_puncturedPlane o SixthRoot.orderOf_sq _ hρ,
    isPunctureInvariant_puncturedPlane_iff o _ hρ⟩

/-! ### Representations in which every framed knot acts by `-2`

At `A = -1` the skein algebra is commutative and its characters are the `SL₂(ℂ)`-characters of
the surface: a knot goes to minus its trace.  The trivial character sends every framed knot to
`-2`.  The tests of this section hold for every representation in which the class of every
connected framed link acts by `-2`, at a parameter with `A ^ 2 = 1`, where `N = 1` and
`T_1 (x) = x`.  Here a knot does not act as the unit does. -/

/-- If every framed knot acts by `-2`, the class of every simple closed curve of the surface acts
by `-2`: the vertical band over the curve is a connected framed link. -/
theorem apply_curveClass_of_forall_isConnected_mk [T2Space S]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), IsConnected (L : Set (S × ℝ)) →
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = (-2 : ℂ) • (1 : Module.End ℂ V))
    {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) :
    ρ (curveClass o ℂ A (Set.range γ)) = (-2 : ℂ) • (1 : Module.End ℂ V) := by
  rw [curveClass_of_forall_isInteriorPoint o ℂ A (by rintro _ ⟨z, rfl⟩; exact hint z)]
  refine hρ _ ?_
  rw [coe_ofSet_range_prod_Icc γ hinj hsm hreg hint (by norm_num : (-1 : ℝ) < 1)]
  exact (isConnected_range γ.continuous).prod (isConnected_Icc (by norm_num))

/-- **Example.**  If every framed knot acts by `-2` and `A ^ 2 = 1`, the trivial character, with
value `2` everywhere, is a classical shadow: `N = 1` and `T_1 (-2) = -2`. -/
theorem isClassicalShadow_of_forall_isConnected_mk [T2Space S] [Fact (Module.finrank ℝ E = 2)] [PathConnectedSpace S] (hA : (A : ℂ) ^ 2 = 1)
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), IsConnected (L : Set (S × ℝ)) →
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = (-2 : ℂ) • (1 : Module.End ℂ V))
    (r : CharacterVariety.characterSet (FundamentalGroup S x₀)) (hr : ∀ g, r.1 g = 2) :
    IsClassicalShadow o A ρ r := by
  refine ⟨Fact.out, inferInstance, fun γ hinj hsm hreg hint g _ => ?_⟩
  rw [apply_curveClass_of_forall_isConnected_mk ρ hρ hinj hsm hreg hint, hA, orderOf_one, hr,
    Nat.cast_one, Polynomial.Chebyshev.C_one, Polynomial.aeval_X]

/-- **Value.**  If every framed knot acts by `-2` on a nonzero space and `A ^ 2 = 1`, a classical
shadow has trace `2` on every simple closed curve. -/
theorem IsClassicalShadow.apply_eq_two_of_forall_isConnected_mk [T2Space S] [Nontrivial V]
    (hA : (A : ℂ) ^ 2 = 1) {ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V}
    (hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), IsConnected (L : Set (S × ℝ)) →
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = (-2 : ℂ) • (1 : Module.End ℂ V))
    {r : CharacterVariety.characterSet (FundamentalGroup S x₀)}
    (h : IsClassicalShadow o A ρ r) {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) {g : FundamentalGroup S x₀}
    (hg : FundamentalGroup.RepresentsLoop g γ) : r.1 g = 2 := by
  have e := h.2.2 γ hinj hsm hreg hint g hg
  rw [apply_curveClass_of_forall_isConnected_mk ρ hρ hinj hsm hreg hint, hA, orderOf_one,
    Nat.cast_one, Polynomial.Chebyshev.C_one, Polynomial.aeval_X] at e
  have e' : ((-2 : ℂ) + r.1 g) • (1 : Module.End ℂ V) = 0 := by
    rw [add_smul, e, neg_smul, neg_add_cancel]
  rcases smul_eq_zero.1 e' with h0 | h0
  · linear_combination h0
  · exact absurd h0 one_ne_zero

/-- **Non-example.**  On the punctured plane, a representation on a nonzero space in which every
framed knot acts by `-2`, with `A ^ 2 = 1`, has characters that are not its classical shadow:
those with a trace other than `2` on the unit circle. -/
theorem exists_not_isClassicalShadow_puncturedPlane_of_forall_isConnected_mk
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane) [Nontrivial V]
    (hA : (A : ℂ) ^ 2 = 1) (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) (puncturedPlane × ℝ),
      IsConnected (L : Set (puncturedPlane × ℝ)) →
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = (-2 : ℂ) • (1 : Module.End ℂ V)) :
    ∃ r : CharacterVariety.characterSet
        (FundamentalGroup puncturedPlane (⟨1, one_ne_zero⟩ : puncturedPlane)),
      ¬ IsClassicalShadow o A ρ r := by
  obtain ⟨r, hr⟩ := Surface.PuncturedPlane.exists_character_eq_neg_two
    (Surface.PuncturedPlane.unitCircle 1)
  refine ⟨r, fun h => ?_⟩
  have hg := FundamentalGroup.representsLoop_circleClass Surface.PuncturedPlane.unitCircle
  have h2 := IsClassicalShadow.apply_eq_two_of_forall_isConnected_mk hA hρ h
    Surface.PuncturedPlane.unitCircle_injective Surface.PuncturedPlane.contMDiff_unitCircle
    Surface.PuncturedPlane.mfderiv_unitCircle_ne_zero
    (fun _ => Surface.PuncturedPlane.isInteriorPoint _) hg
  rw [hr _ hg] at h2
  norm_num at h2

/-- **Example.**  If every framed knot acts by `-2`, the number `-2` is a puncture invariant at
every puncture of a punctured surface. -/
theorem isPunctureInvariant_of_forall_isConnected_mk [T2Space S]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), IsConnected (L : Set (S × ℝ)) →
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = (-2 : ℂ) • (1 : Module.End ℂ V))
    {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g s : ℕ}
    (hS : Surface.IsPuncturedSurface ι g s) {v : Sbar} (hv : v ∉ Set.range ι) :
    IsPunctureInvariant o A ρ ι v (-2) :=
  ⟨⟨g, s, hS⟩, hv, fun _ hinj hsm hreg hint _ =>
    apply_curveClass_of_forall_isConnected_mk ρ hρ hinj hsm hreg hint⟩

/-- **Value.**  On the punctured plane, the Riemann sphere without `0` and `∞`, a representation
on a nonzero space in which every framed knot acts by `-2` has puncture invariant `-2`, and no
other, at the puncture `0`.  With the trivial character as classical shadow and `N = 1` this is
the relation `T_N (p) = -Tr r (P)`, and the invariant differs from the value `1` of the unit. -/
theorem isPunctureInvariant_puncturedPlane_iff_of_forall_isConnected_mk
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane) [Nontrivial V]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) (puncturedPlane × ℝ),
      IsConnected (L : Set (puncturedPlane × ℝ)) →
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = (-2 : ℂ) • (1 : Module.End ℂ V))
    (p : ℂ) :
    IsPunctureInvariant o A ρ (fun z : puncturedPlane => ((z : ℂ) : OnePoint ℂ))
      ((0 : ℂ) : OnePoint ℂ) p ↔ p = -2 := by
  have h2 := isPunctureInvariant_of_forall_isConnected_mk ρ hρ
    Surface.PuncturedPlane.isPuncturedSurface_toSphere
    Surface.PuncturedPlane.coe_zero_notMem_range_toSphere
  constructor
  · intro h
    exact IsPunctureInvariant.eq h h2 Surface.PuncturedPlane.unitCircle_injective
      Surface.PuncturedPlane.contMDiff_unitCircle Surface.PuncturedPlane.mfderiv_unitCircle_ne_zero
      (fun _ => Surface.PuncturedPlane.isInteriorPoint _)
      Surface.PuncturedPlane.isPeripheralLoopAround_unitCircle_toSphere
  · rintro rfl
    exact h2

/-- **An example of the kind of the theorems, at `A = -1`.**  On every oriented Hausdorff
surface, at the parameter `A = -1`, where `N = 1`, there is an irreducible representation of the
skein algebra on `ℂ` in which every framed knot acts by `-2`.  Every character with value `2`
everywhere is a classical shadow of it and, when the surface is presented as a punctured
surface, `-2` is a puncture invariant of it at every puncture. -/
theorem exists_irreducible_forall_isConnected_mk [T2Space S] [Fact (Module.finrank ℝ E = 2)] [PathConnectedSpace S] (o : Manifold.Orientation I S)
    (x₀ : S) {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g s : ℕ}
    (hS : Surface.IsPuncturedSurface ι g s) :
    ∃ ρ : SkeinAlgebra o ℂ (-1) →ₐ[ℂ] Module.End ℂ ℂ,
      Representation.IsIrreducible (ρ : SkeinAlgebra o ℂ (-1) →* Module.End ℂ ℂ) ∧
      (∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), IsConnected (L : Set (S × ℝ)) →
        ρ (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) =
          (-2 : ℂ) • (1 : Module.End ℂ ℂ)) ∧
      (∀ r : CharacterVariety.characterSet (FundamentalGroup S x₀), (∀ g, r.1 g = 2) →
        IsClassicalShadow o (-1) ρ r) ∧
      ∀ v ∈ (Set.range ι)ᶜ, IsPunctureInvariant o (-1) ρ ι v (-2) := by
  have h3 : (((-1 : ℂˣ) : ℂ)) ^ 3 = -1 := by
    rw [Units.val_neg, Units.val_one]
    norm_num
  have h2 : (((-1 : ℂˣ) : ℂ)) ^ 2 = 1 := by
    rw [Units.val_neg, Units.val_one]
    norm_num
  have hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), IsConnected (L : Set (S × ℝ)) →
      ((Algebra.ofId ℂ (Module.End ℂ ℂ)).comp (SkeinAlgebra.componentAugmentation o ℂ (-1) h3))
        (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) =
          (-2 : ℂ) • (1 : Module.End ℂ ℂ) := by
    intro L hL
    have : ConnectedSpace ↥(L : Set (S × ℝ)) := isConnected_iff_connectedSpace.1 hL
    have hk : L.numComponentsB = 1 := Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
    rw [AlgHom.comp_apply, SkeinAlgebra.componentAugmentation_mk, hk, pow_one, inv_neg, inv_one,
      Units.val_neg, Units.val_one, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
    norm_num
  exact ⟨_, Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ), hρ,
    fun r hr => isClassicalShadow_of_forall_isConnected_mk h2 _ hρ r hr,
    fun v hv => isPunctureInvariant_of_forall_isConnected_mk _ hρ hS hv⟩

/-! ### Representations in which every non-empty framed link acts by zero

When `A ^ 4 = -1` the trivial knot has value `-(A² + A⁻²) = 0`, and the coefficient of the empty
link is a character of the skein algebra.  The tests of this section hold for every
representation in which the class of every non-empty framed link acts by zero. -/

/-- If every non-empty framed link acts by zero, the class of every simple closed curve of the
surface acts by zero: the vertical band over the curve is a non-empty framed link. -/
theorem apply_curveClass_of_forall_nonempty_mk [T2Space S]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), (L : Set (S × ℝ)).Nonempty →
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = 0)
    {γ : C(Circle, S)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) :
    ρ (curveClass o ℂ A (Set.range γ)) = 0 := by
  rw [curveClass_of_forall_isInteriorPoint o ℂ A (by rintro _ ⟨z, rfl⟩; exact hint z)]
  refine hρ _ ?_
  rw [coe_ofSet_range_prod_Icc γ hinj hsm hreg hint (by norm_num : (-1 : ℝ) < 1)]
  exact ⟨(γ 1, 0), ⟨1, rfl⟩, by norm_num⟩

/-- **Example.**  If every non-empty framed link acts by zero, the number `0` is a puncture
invariant at every puncture of a punctured surface. -/
theorem isPunctureInvariant_of_forall_nonempty_mk [T2Space S]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), (L : Set (S × ℝ)).Nonempty →
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = 0)
    {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g s : ℕ}
    (hS : Surface.IsPuncturedSurface ι g s) {v : Sbar} (hv : v ∉ Set.range ι) :
    IsPunctureInvariant o A ρ ι v 0 := by
  refine ⟨⟨g, s, hS⟩, hv, fun _ hinj hsm hreg hint _ => ?_⟩
  rw [apply_curveClass_of_forall_nonempty_mk ρ hρ hinj hsm hreg hint, zero_smul]

/-- **Value.**  On the punctured plane, the Riemann sphere without `0` and `∞`, a representation
on a nonzero space in which every non-empty framed link acts by zero has puncture invariant `0`,
and no other, at the puncture `0`: the class of a small loop does not act as the unit does. -/
theorem isPunctureInvariant_puncturedPlane_iff_of_forall_nonempty_mk
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane) [Nontrivial V]
    (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ L : FramedLink ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℝ)) (puncturedPlane × ℝ),
      (L : Set (puncturedPlane × ℝ)).Nonempty →
      ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = 0) (p : ℂ) :
    IsPunctureInvariant o A ρ (fun z : puncturedPlane => ((z : ℂ) : OnePoint ℂ))
      ((0 : ℂ) : OnePoint ℂ) p ↔ p = 0 := by
  have h2 := isPunctureInvariant_of_forall_nonempty_mk ρ hρ
    Surface.PuncturedPlane.isPuncturedSurface_toSphere
    Surface.PuncturedPlane.coe_zero_notMem_range_toSphere
  constructor
  · intro h
    exact IsPunctureInvariant.eq h h2 Surface.PuncturedPlane.unitCircle_injective
      Surface.PuncturedPlane.contMDiff_unitCircle Surface.PuncturedPlane.mfderiv_unitCircle_ne_zero
      (fun _ => Surface.PuncturedPlane.isInteriorPoint _)
      Surface.PuncturedPlane.isPeripheralLoopAround_unitCircle_toSphere
  · rintro rfl
    exact h2

/-- **Such a representation exists.**  On every oriented surface there are a parameter `A` with
`A ^ 4 = -1` and an irreducible representation of the skein algebra on `ℂ` in which every
non-empty framed link acts by zero. -/
theorem exists_irreducible_forall_nonempty_mk [T2Space S] (o : Manifold.Orientation I S) :
    ∃ (A : ℂˣ) (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ ℂ), (A : ℂ) ^ 4 = -1 ∧
      Representation.IsIrreducible (ρ : SkeinAlgebra o ℂ A →* Module.End ℂ ℂ) ∧
      ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), (L : Set (S × ℝ)).Nonempty →
        ρ (SkeinModule.mk (thickenedOrientation o) ℂ A L) = 0 := by
  obtain ⟨A, -, hA⟩ := SkeinAlgebra.exists_unit_complex_pow_four_eq_neg_one
  refine ⟨A, (Algebra.ofId ℂ (Module.End ℂ ℂ)).comp (SkeinAlgebra.emptyCoeff o ℂ A hA), hA,
    Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ), fun L hL => ?_⟩
  rw [AlgHom.comp_apply, SkeinAlgebra.emptyCoeff_mk_of_nonempty o ℂ A hA hL, map_zero]

/-! ### A representation that is not constant on knots: winding signs on the punctured plane

At `A = 1/2 + (√3/2) i` the skein algebra of the punctured plane has an irreducible
representation on `ℂ` in which the class of a framed link acts by `(-1) ^ k`, where `k` is the
number of its components that wind an odd number of times around the puncture.  The small loops
around the puncture act by `-1` and the curves that do not go around it by `1`: the puncture
invariant belongs to the loops around the puncture, not to all curves.  Its classical shadow has
trace `-2` on the unit circle, and `T_3 (-1) = 2`. -/

/-- The winding sign representation is irreducible, as the theorems require. -/
theorem isIrreducible_signRep (o : Manifold.Orientation 𝓘(ℝ, ℂ) Surface.PuncturedPlane.opens) :
    Representation.IsIrreducible (Surface.PuncturedPlane.signRep o :
      SkeinAlgebra o ℂ SixthRoot.unit →* Module.End ℂ ℂ) :=
  Surface.PuncturedPlane.isIrreducible_signRep o

/-- **Value, for a representation that is not constant on knots.**  At the puncture `0` of the
punctured plane, the Riemann sphere without `0` and `∞`, the puncture invariant of the winding
sign representation is `-1` and no other number: every small loop around `0` winds once around
it. -/
theorem isPunctureInvariant_signRep_zero_iff
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) Surface.PuncturedPlane.opens) (p : ℂ) :
    IsPunctureInvariant o SixthRoot.unit (Surface.PuncturedPlane.signRep o)
      (fun z : Surface.PuncturedPlane.opens => ((z : ℂ) : OnePoint ℂ))
      ((0 : ℂ) : OnePoint ℂ) p ↔ p = -1 := by
  have h1 : IsPunctureInvariant o SixthRoot.unit (Surface.PuncturedPlane.signRep o)
      (fun z : Surface.PuncturedPlane.opens => ((z : ℂ) : OnePoint ℂ))
      ((0 : ℂ) : OnePoint ℂ) (-1) :=
    ⟨⟨0, 2, Surface.PuncturedPlane.isPuncturedSurface_toSphere⟩,
      Surface.PuncturedPlane.coe_zero_notMem_range_toSphere, fun γ hinj hsm hreg _ hper =>
        Surface.PuncturedPlane.signRep_curveClass_of_isPeripheralLoopAround o γ hinj hsm hreg
          hper⟩
  constructor
  · intro h
    exact IsPunctureInvariant.eq h h1
      Surface.PuncturedPlane.unitCircle_injective Surface.PuncturedPlane.contMDiff_unitCircle
      Surface.PuncturedPlane.mfderiv_unitCircle_ne_zero
      (fun z => Surface.PuncturedPlane.isInteriorPoint _)
      Surface.PuncturedPlane.isPeripheralLoopAround_unitCircle_toSphere
  · rintro rfl
    exact h1

/-- **Not every curve acts by the puncture invariant.**  The circle of radius `1` around `2` is
a simple closed curve of the punctured plane that does not go around the puncture.  In the
winding sign representation its class acts by `1`, and not by the puncture invariant `-1`. -/
theorem signRep_curveClass_offCircle
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) Surface.PuncturedPlane.opens) :
    Surface.PuncturedPlane.signRep o
        (curveClass o ℂ SixthRoot.unit (Set.range Surface.PuncturedPlane.offCircle)) = 1 ∧
      Surface.PuncturedPlane.signRep o
        (curveClass o ℂ SixthRoot.unit (Set.range Surface.PuncturedPlane.offCircle)) ≠
          (-1 : ℂ) • (1 : Module.End ℂ ℂ) := by
  refine ⟨Surface.PuncturedPlane.signRep_curveClass_offCircle o, fun h => ?_⟩
  rw [Surface.PuncturedPlane.signRep_curveClass_offCircle o] at h
  have e : ((1 : ℂ) - -1) • (1 : Module.End ℂ ℂ) = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  rcases smul_eq_zero.1 e with h0 | h0
  · norm_num at h0
  · exact absurd h0 one_ne_zero

/-- **The classical shadow of the winding sign representation.**  The character with value `2`
on the elements of the fundamental group that wind an even number of times around the puncture
and `-2` on the others is a classical shadow of the winding sign representation: on every simple
closed curve, `T_3 (1) = -2` and `T_3 (-1) = 2`. -/
theorem isClassicalShadow_signRep
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) Surface.PuncturedPlane.opens)
    {x₀ : Surface.PuncturedPlane.opens}
    (r : CharacterVariety.characterSet (FundamentalGroup Surface.PuncturedPlane.opens x₀))
    (hr : ∀ g, r.1 g = 2 * (((FundamentalGroup.windingSign Surface.PuncturedPlane.direction
      x₀ g : ℤˣ) : ℤ) : ℂ)) :
    IsClassicalShadow o SixthRoot.unit (Surface.PuncturedPlane.signRep o) r := by
  refine ⟨Complex.finrank_real_complex, inferInstance, fun γ hinj hsm hreg _ g hg => ?_⟩
  rw [Surface.PuncturedPlane.aeval_signRep_curveClass o γ hinj hsm hreg hg, hr]

/-- A classical shadow of the winding sign representation has trace `-2` on the unit circle: it
is not the trivial character. -/
theorem IsClassicalShadow.apply_unitCircle_signRep
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) Surface.PuncturedPlane.opens}
    {x₀ : Surface.PuncturedPlane.opens}
    {r : CharacterVariety.characterSet (FundamentalGroup Surface.PuncturedPlane.opens x₀)}
    (h : IsClassicalShadow o SixthRoot.unit (Surface.PuncturedPlane.signRep o) r)
    {g : FundamentalGroup Surface.PuncturedPlane.opens x₀}
    (hg : FundamentalGroup.RepresentsLoop g Surface.PuncturedPlane.unitCircle) :
    r.1 g = -2 := by
  have e := h.2.2 Surface.PuncturedPlane.unitCircle Surface.PuncturedPlane.unitCircle_injective
    Surface.PuncturedPlane.contMDiff_unitCircle Surface.PuncturedPlane.mfderiv_unitCircle_ne_zero
    (fun z => Surface.PuncturedPlane.isInteriorPoint _) g hg
  rw [Surface.PuncturedPlane.aeval_signRep_curveClass o _
    Surface.PuncturedPlane.unitCircle_injective Surface.PuncturedPlane.contMDiff_unitCircle
    Surface.PuncturedPlane.mfderiv_unitCircle_ne_zero hg,
    Surface.PuncturedPlane.windingSign_direction hg] at e
  have h2 : -(2 * (((-1 : ℤˣ) : ℤ) : ℂ)) = 2 := by norm_num
  rw [h2] at e
  have e' : ((2 : ℂ) + r.1 g) • (1 : Module.End ℂ ℂ) = 0 := by
    rw [add_smul, e, neg_smul, neg_add_cancel]
  rcases smul_eq_zero.1 e' with h0 | h0
  · linear_combination h0
  · exact absurd h0 one_ne_zero

/-- **The relation between a puncture invariant and the trace, on numbers.**  The Chebyshev
polynomial `T_3` takes the value `2` at `-1`: this is the relation `T_N (p) = -Tr r (P)` of the
theorem for `N = 3`, the puncture invariant `p = -1` and the trace `-2` of the example
`exists_irreducible_puncturedPlane_neg_one`. -/
theorem eval_chebyshev_three_neg_one : (Polynomial.Chebyshev.C ℂ 3).eval (-1) = -(-2) := by
  rw [SixthRoot.eval_C_three_neg_one, neg_neg]

/-- **An example of the kind of the theorems whose classical shadow is not trivial.**  The
punctured plane has an orientation, a primitive cube root `A` of `-1`, an irreducible
representation of its skein algebra on `ℂ` and a character `r` such that: `r` is a classical
shadow of the representation; `r` has trace `-2` on the unit circle; the puncture invariant at
the puncture `0` of the Riemann sphere is `-1` and no other number; some simple closed curve
acts by `1`.  The relation `T_3 (p) = -Tr r (P)` of the theorem holds between the puncture
invariant `p = -1` and the trace `-2` on the unit circle, a small loop `P` around the puncture,
by `eval_chebyshev_three_neg_one`. -/
theorem exists_irreducible_puncturedPlane_neg_one :
    ∃ (o : Manifold.Orientation 𝓘(ℝ, ℂ) puncturedPlane) (A : ℂˣ)
      (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ ℂ)
      (r : CharacterVariety.characterSet
        (FundamentalGroup puncturedPlane (⟨1, one_ne_zero⟩ : puncturedPlane))),
      (A : ℂ) ^ 3 = -1 ∧ (∀ n : ℕ, 0 < n → n < 3 → (A : ℂ) ^ n ≠ -1) ∧
      Representation.IsIrreducible (ρ : SkeinAlgebra o ℂ A →* Module.End ℂ ℂ) ∧
      IsClassicalShadow o A ρ r ∧
      (∀ γ : C(Circle, puncturedPlane), (∀ z : Circle, ((γ z : puncturedPlane) : ℂ) = z) →
        ∀ g, FundamentalGroup.RepresentsLoop g γ → r.1 g = -2) ∧
      (∀ p : ℂ, IsPunctureInvariant o A ρ (fun z : puncturedPlane => ((z : ℂ) : OnePoint ℂ))
        ((0 : ℂ) : OnePoint ℂ) p ↔ p = -1) ∧
      (∃ γ : C(Circle, puncturedPlane), Function.Injective γ ∧
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
        (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
        ρ (curveClass o ℂ A (Set.range γ)) = 1) := by
  obtain ⟨o⟩ := Surface.PuncturedPlane.nonempty_orientation
  obtain ⟨r, hr⟩ := CharacterVariety.exists_character_eq_two_mul_sign
    (FundamentalGroup.windingSign Surface.PuncturedPlane.direction
      (⟨1, one_ne_zero⟩ : Surface.PuncturedPlane.opens))
  have hsh := isClassicalShadow_signRep o r hr
  refine ⟨o, SixthRoot.unit, Surface.PuncturedPlane.signRep o, r, SixthRoot.unit_pow_three,
    fun n h0 h3 => SixthRoot.unit_pow_ne_neg_one h0 h3, isIrreducible_signRep o, hsh,
    fun γ hγ g hg => ?_, isPunctureInvariant_signRep_zero_iff o,
    ⟨Surface.PuncturedPlane.offCircle, Surface.PuncturedPlane.offCircle_injective,
      Surface.PuncturedPlane.contMDiff_offCircle,
      Surface.PuncturedPlane.mfderiv_offCircle_ne_zero,
      Surface.PuncturedPlane.signRep_curveClass_offCircle o⟩⟩
  have e : γ = Surface.PuncturedPlane.unitCircle :=
    ContinuousMap.ext fun z => Subtype.ext (hγ z)
  rw [e] at hg
  exact IsClassicalShadow.apply_unitCircle_signRep hsh hg

/-! ### Different invariants at different punctures

On the Riemann sphere without `0`, `1` and `∞` the winding sign around `0` gives an irreducible
representation on `ℂ` in which small loops around `0` act by `-1` and small loops around `1` by
`1`.  The invariant at a puncture is read on the loops around that puncture alone. -/

/-- **Value at the first puncture.**  At the puncture `0` of the sphere with three punctures the
invariant of the representation by winding signs around `0` is `-1` and no other number. -/
theorem isPunctureInvariant_twicePunctured_zero_iff
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) Surface.TwicePuncturedPlane.opens) (p : ℂ) :
    IsPunctureInvariant o SixthRoot.unit (Surface.TwicePuncturedPlane.signRep o)
      Surface.TwicePuncturedPlane.toSphere ((0 : ℂ) : OnePoint ℂ) p ↔ p = -1 := by
  have h1 : IsPunctureInvariant o SixthRoot.unit (Surface.TwicePuncturedPlane.signRep o)
      Surface.TwicePuncturedPlane.toSphere ((0 : ℂ) : OnePoint ℂ) (-1) :=
    ⟨⟨0, 3, Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere⟩,
      Surface.TwicePuncturedPlane.coe_zero_notMem_range_toSphere, fun γ hinj hsm hreg _ hper =>
        Surface.TwicePuncturedPlane.signRep_curveClass_of_isPeripheralLoopAround_zero o γ hinj
          hsm hreg hper⟩
  constructor
  · intro h
    exact IsPunctureInvariant.eq h h1 (Surface.TwicePuncturedPlane.circleAt_injective (Or.inl rfl))
      (Surface.TwicePuncturedPlane.contMDiff_circleAt _)
      (Surface.TwicePuncturedPlane.mfderiv_circleAt_ne_zero _)
      (fun _ => Surface.TwicePuncturedPlane.isInteriorPoint _)
      (Surface.TwicePuncturedPlane.isPeripheralLoopAround_circleAt _)
  · rintro rfl
    exact h1

/-- **Value at the second puncture.**  At the puncture `1` of the same surface the invariant of
the same representation is `1` and no other number: the invariant depends on the puncture. -/
theorem isPunctureInvariant_twicePunctured_one_iff
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) Surface.TwicePuncturedPlane.opens) (p : ℂ) :
    IsPunctureInvariant o SixthRoot.unit (Surface.TwicePuncturedPlane.signRep o)
      Surface.TwicePuncturedPlane.toSphere ((1 : ℂ) : OnePoint ℂ) p ↔ p = 1 := by
  have h1 : IsPunctureInvariant o SixthRoot.unit (Surface.TwicePuncturedPlane.signRep o)
      Surface.TwicePuncturedPlane.toSphere ((1 : ℂ) : OnePoint ℂ) 1 :=
    ⟨⟨0, 3, Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere⟩,
      Surface.TwicePuncturedPlane.coe_one_notMem_range_toSphere, fun γ hinj hsm hreg _ hper =>
        Surface.TwicePuncturedPlane.signRep_curveClass_of_isPeripheralLoopAround_one o γ hinj
          hsm hreg hper⟩
  constructor
  · intro h
    exact IsPunctureInvariant.eq h h1 (Surface.TwicePuncturedPlane.circleAt_injective (Or.inr rfl))
      (Surface.TwicePuncturedPlane.contMDiff_circleAt _)
      (Surface.TwicePuncturedPlane.mfderiv_circleAt_ne_zero _)
      (fun _ => Surface.TwicePuncturedPlane.isInteriorPoint _)
      (Surface.TwicePuncturedPlane.isPeripheralLoopAround_circleAt _)
  · rintro rfl
    exact h1

/-- **An example of the kind of the theorems with different puncture invariants.**  Some
irreducible representation of the skein algebra of the sphere with three punctures has puncture
invariant `-1` at one puncture and `1` at another, so a small loop around one puncture does not
compute the invariant at another. -/
theorem exists_irreducible_twicePunctured :
    ∃ (o : Manifold.Orientation 𝓘(ℝ, ℂ) Surface.TwicePuncturedPlane.opens) (A : ℂˣ)
      (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ ℂ),
      Surface.IsPuncturedSurface Surface.TwicePuncturedPlane.toSphere 0 3 ∧
      Representation.IsIrreducible (ρ : SkeinAlgebra o ℂ A →* Module.End ℂ ℂ) ∧
      IsPunctureInvariant o A ρ Surface.TwicePuncturedPlane.toSphere ((0 : ℂ) : OnePoint ℂ) (-1) ∧
      IsPunctureInvariant o A ρ Surface.TwicePuncturedPlane.toSphere ((1 : ℂ) : OnePoint ℂ) 1 ∧
      ¬ IsPunctureInvariant o A ρ Surface.TwicePuncturedPlane.toSphere ((1 : ℂ) : OnePoint ℂ)
        (-1) := by
  obtain ⟨o⟩ := Surface.TwicePuncturedPlane.nonempty_orientation
  refine ⟨o, SixthRoot.unit, Surface.TwicePuncturedPlane.signRep o,
    Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere,
    Surface.TwicePuncturedPlane.isIrreducible_signRep o,
    (isPunctureInvariant_twicePunctured_zero_iff o _).2 rfl,
    (isPunctureInvariant_twicePunctured_one_iff o _).2 rfl, fun h => ?_⟩
  have e := (isPunctureInvariant_twicePunctured_one_iff o _).1 h
  norm_num at e

/-! ### The torus at `A = 1`: shadows of the other kind

At `A = 1` we have `N = 1` and `A ^ N = 1`.  The classical shadows of this case are twisted
characters (`Skein.TwistedCharacter.IsClassicalShadow`), and the relation of
`Skein.IsClassicalShadow` is not theirs: the trace of a twisted character on simple curves has
the signs of a spin structure, which do not come from a character. -/

section TorusOne

open Manifold Manifold.PuncturedTangentBundle

/-- The model space of the torus has dimension two. -/
theorem fact_finrank_torusModel :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by simp [Module.finrank_prod]⟩

attribute [local instance] fact_finrank_torusModel

/-- On the torus at `A = 1` a character which is a classical shadow vanishes on one of the two
factor circles.  The product of their classes is the sum of the classes of the two diagonals, so
`r a * r b = -(r (a b) + r (a b⁻¹))`, while a character has `r a * r b = r (a b) + r (a b⁻¹)`. -/
theorem IsClassicalShadow.apply_mul_apply_eq_zero_torus [Nontrivial V] {x₀ : Circle × Circle}
    {ρ : SkeinAlgebra Surface.torusOrientation ℂ 1 →ₐ[ℂ] Module.End ℂ V}
    {r : CharacterVariety.characterSet (FundamentalGroup (Circle × Circle) x₀)}
    (h : IsClassicalShadow Surface.torusOrientation 1 ρ r)
    {g g' : FundamentalGroup (Circle × Circle) x₀}
    (hg : FundamentalGroup.RepresentsLoop g
      ⟨fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)), Torus.continuous_slopeMap 1 0⟩)
    (hg' : FundamentalGroup.RepresentsLoop g'
      ⟨fun z : Circle => (z ^ (0 : ℤ), z ^ (1 : ℤ)), Torus.continuous_slopeMap 0 1⟩) :
    r.1 g * r.1 g' = 0 := by
  have key : ∀ (p q : ℤ), IsCoprime p q → p ≠ 0 ∨ q ≠ 0 →
      ∀ k : FundamentalGroup (Circle × Circle) x₀, FundamentalGroup.RepresentsLoop k
        ⟨fun z : Circle => (z ^ p, z ^ q), Torus.continuous_slopeMap p q⟩ →
      ρ (curveClass Surface.torusOrientation ℂ 1 (torusCurve p q)) =
        -(r.1 k) • (1 : Module.End ℂ V) := by
    intro p q hpq hne k hk
    have e := h.2.2 _ (Torus.slopeMap_injective hpq) (Torus.contMDiff_slopeMap_exp p q)
      (Torus.mfderiv_slopeMap_exp_ne_zero hne) (fun _ => BoundarylessManifold.isInteriorPoint)
      k hk
    rw [show orderOf (((1 : ℂˣ) : ℂ) ^ 2) = 1 by simp, Nat.cast_one,
      Polynomial.Chebyshev.C_one, Polynomial.aeval_X] at e
    exact e
  obtain ⟨hm, hd⟩ := Torus.representsLoop_slopeMap_mul hg hg'
  have e := congrArg ρ (curveClass_torusCurve_mul_of_det_eq_one ℂ (1 : ℂˣ)
    (p := 1) (q := 0) (r := 0) (s := 1) (by norm_num))
  rw [map_mul, map_add, map_smul, map_smul, key 1 0 isCoprime_one_left (Or.inl one_ne_zero) g hg,
    key 0 1 isCoprime_one_right (Or.inr one_ne_zero) g' hg',
    key (1 + 0) (0 + 1) isCoprime_one_left (Or.inl one_ne_zero) _ hm,
    key (1 - 0) (0 - 1) isCoprime_one_left (Or.inl one_ne_zero) _ hd] at e
  obtain ⟨φ, hφ⟩ := r.2
  have htr : r.1 (g * g') + r.1 (g * g'⁻¹) = r.1 g * r.1 g' := by
    rw [← hφ]
    simp only [CharacterVariety.character, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv]
    exact Matrix.trace_mul_add_trace_mul_adjugate _ _
  have e' : (r.1 g * r.1 g' + (r.1 (g * g') + r.1 (g * g'⁻¹))) • (1 : Module.End ℂ V) = 0 := by
    rw [smul_mul_smul_comm, one_mul, inv_one, Units.val_one, one_smul, one_smul, neg_mul_neg,
      ← add_smul, ← sub_eq_zero, ← sub_smul] at e
    rw [← e]
    congr 1
    ring
  rw [htr] at e'
  rcases smul_eq_zero.1 e' with h0 | h0
  · linear_combination (1 / 2 : ℂ) * h0
  · exact absurd h0 one_ne_zero

/-- **The torus at `A = 1`.**  An irreducible representation of the skein algebra of the torus
has a twisted character as classical shadow and no character at any base point satisfies
`Skein.IsClassicalShadow` for it: the source's shadow at `A ^ N = 1` is of the other kind. -/
theorem exists_irreducible_forall_not_isClassicalShadow_one_torus
    (v₀ : PuncturedTangentBundle ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ ρ : SkeinAlgebra Surface.torusOrientation ℂ 1 →ₐ[ℂ] Module.End ℂ ℂ,
      Representation.IsIrreducible
        (ρ : SkeinAlgebra Surface.torusOrientation ℂ 1 →* Module.End ℂ ℂ) ∧
      (∃ τ : TwistedCharacter ((𝓡 1).prod (𝓡 1)) (Circle × Circle) v₀,
        τ.IsClassicalShadow Surface.torusOrientation 1 ρ) ∧
      ∀ (x₀ : Circle × Circle)
        (r : CharacterVariety.characterSet (FundamentalGroup (Circle × Circle) x₀)),
        ¬ IsClassicalShadow Surface.torusOrientation 1 ρ r := by
  obtain ⟨ξ, -⟩ := SkeinAlgebra.exists_spinStructureB_algEquiv_one_neg_one
    Surface.torusOrientation Surface.isOfType_torus v₀ ℂ
  obtain ⟨ψ, hψ⟩ := SkeinAlgebra.exists_algEquiv_characterCoordinateRing_one
    Surface.torusOrientation Surface.isOfType_torus (proj v₀) ξ
  let χ : CharacterVariety.characterSet (FundamentalGroup (Circle × Circle) (proj v₀)) :=
    CharacterVariety.characterMapB 1
  have hχ : ∀ g, χ.1 g = 2 := fun g => by
    show Matrix.trace (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ).1 = 2
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
    simp
  let ev : CharacterVariety.characterCoordinateRing
      (FundamentalGroup (Circle × Circle) (proj v₀)) →ₐ[ℂ] ℂ :=
    (Pi.evalAlgHom ℂ (fun _ : CharacterVariety.characterSet
      (FundamentalGroup (Circle × Circle) (proj v₀)) => ℂ) χ).comp (Subalgebra.val _)
  let ρ : SkeinAlgebra Surface.torusOrientation ℂ 1 →ₐ[ℂ] Module.End ℂ ℂ :=
    (Algebra.ofId ℂ (Module.End ℂ ℂ)).comp (ev.comp ψ.toAlgHom)
  have : PathConnectedSpace (PuncturedTangentBundle ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :=
    pathConnectedSpace_of_one_lt_finrank
      (by rw [fact_finrank_torusModel.out]; norm_num)
  have val : ∀ (γ : C(Circle, Circle × Circle)), Function.Injective γ →
      ∀ (hγ : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (fun t : ℝ => γ (Circle.exp t)))
        (hreg : ∀ t : ℝ,
          mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
        (k : FundamentalGroup (PuncturedTangentBundle ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) v₀),
        FundamentalGroup.RepresentsLoop k (tangentLift γ hγ hreg) →
        ρ (curveClass Surface.torusOrientation ℂ 1 (Set.range γ)) =
          ((((ξ.1 k : ℤˣ) : ℤ) : ℂ) * 2) • (1 : Module.End ℂ ℂ) := by
    intro γ hinj hγ hreg k hk
    show algebraMap ℂ (Module.End ℂ ℂ)
      ((ψ (curveClass Surface.torusOrientation ℂ 1 (Set.range γ)) :
        CharacterVariety.characterSet (FundamentalGroup (Circle × Circle) (proj v₀)) → ℂ) χ) = _
    rw [hψ γ hinj hγ hreg _ k (hk.map proj) hk, Algebra.algebraMap_eq_smul_one]
    simp [CharacterVariety.traceFunction, zsmul_eq_mul, hχ]
  refine ⟨ρ, Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ),
    ⟨TwistedCharacter.mk χ ξ, fun γ hinj hγ hreg _ k hk => ?_⟩, fun x₀ r h => ?_⟩
  · rw [show orderOf (((1 : ℂˣ) : ℂ) ^ 2) = 1 by simp, Nat.cast_one,
      Polynomial.Chebyshev.C_one, Polynomial.aeval_X, val γ hinj hγ hreg k hk]
    show _ = -(-((((ξ.1 k : ℤˣ) : ℤ) : ℂ) * χ.1 (FundamentalGroup.map proj v₀ k))) • _
    rw [neg_neg, hχ]
  · have ne : ∀ (p q : ℤ), IsCoprime p q → p ≠ 0 ∨ q ≠ 0 →
        ∀ g : FundamentalGroup (Circle × Circle) x₀, FundamentalGroup.RepresentsLoop g
          ⟨fun z : Circle => (z ^ p, z ^ q), Torus.continuous_slopeMap p q⟩ → r.1 g ≠ 0 := by
      intro p q hpq hne g hg h0
      have hγ := Torus.contMDiff_slopeMap_exp p q
      have hreg := Torus.mfderiv_slopeMap_exp_ne_zero hne
      obtain ⟨k, hk⟩ := FundamentalGroup.exists_representsLoop v₀ (tangentLift
        (I := (𝓡 1).prod (𝓡 1))
        (⟨fun z : Circle => (z ^ p, z ^ q), Torus.continuous_slopeMap p q⟩ :
          C(Circle, Circle × Circle)) hγ hreg)
      have e := h.2.2 _ (Torus.slopeMap_injective hpq) hγ hreg
        (fun _ => BoundarylessManifold.isInteriorPoint) g hg
      rw [show orderOf (((1 : ℂˣ) : ℂ) ^ 2) = 1 by simp, Nat.cast_one,
        Polynomial.Chebyshev.C_one, Polynomial.aeval_X,
        val _ (Torus.slopeMap_injective hpq) hγ hreg k hk, h0, neg_zero, zero_smul] at e
      rcases smul_eq_zero.1 e with h1 | h1
      · rcases Int.units_eq_one_or (ξ.1 k) with hu | hu <;> rw [hu] at h1 <;> norm_num at h1
      · exact one_ne_zero h1
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x₀
      (⟨fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)), Torus.continuous_slopeMap 1 0⟩ :
        C(Circle, Circle × Circle))
    obtain ⟨g', hg'⟩ := FundamentalGroup.exists_representsLoop x₀
      (⟨fun z : Circle => (z ^ (0 : ℤ), z ^ (1 : ℤ)), Torus.continuous_slopeMap 0 1⟩ :
        C(Circle, Circle × Circle))
    exact mul_ne_zero (ne 1 0 isCoprime_one_left (Or.inl one_ne_zero) g hg)
      (ne 0 1 isCoprime_one_right (Or.inr one_ne_zero) g' hg')
      (IsClassicalShadow.apply_mul_apply_eq_zero_torus h hg hg')

end TorusOne

end ClassicalShadowSanity

end Skein
