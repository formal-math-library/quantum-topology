/-
Tests of the reduced relative Kauffman skein module.
-/
import Canon.Skein.ReducedRelativeKauffman
import Canon.Skein.RelativeKauffman.Sanity

/-!
# Tests of the reduced relative Kauffman skein module

The classes of relative framed links in the reduced relative Kauffman skein module satisfy the
Kauffman skein relation, the framing relation and the relation removing a trivial component;
they span the module, and a function of relative framed links with these three properties is
induced by exactly one linear map: the module is the one given by the three relations.  In a
3-manifold with boundary the links are taken up to ambient isotopy fixing the boundary.

The module is compared with the relative Kauffman skein module, whose quotient it is.  In a convex
region of `ℝ³` nothing is divided out.  So for `ℝ³` without framed points both are free of rank one
on the empty link, the trivial framed knot being `(a + a⁻¹) x⁻¹ - 1` times the empty link and no
other multiple of it, and for the cylinder `D² × I` with `2n` directed framed points on its lateral
surface both are free of rank `(2n - 1)!!`, the value of the theorem of Birman–Wenzl, Murakami and
Morton–Traczyk.  In the complement of a plane of `ℝ³` the two modules differ: a trivial component
beyond the plane is removed in the reduced module only.  Without framed points the reduced module is
the Kauffman skein module of framed links divided by its relations removing a trivial component.

## Main results

* `Skein.ReducedRelKauffmanSkeinModule.mk_quadruple`, `mk_framingTwist`, `mk_trivialUnion`: the
  three relations.
* `Skein.ReducedRelKauffmanSkeinModule.existsUnique_lift`: the universal property, and
  `existsUnique_lift_ambient`, `mk_eq_of_ambient`: the same for ambient isotopy.
* `Skein.ReducedRelKauffmanSkeinModule.exists_linearMap_relKauffmanSkeinModule`: the quotient map.
* `Skein.ReducedRelKauffmanSkeinModule.exists_linearEquiv_relKauffmanSkeinModule_convex`,
  `exists_mk_eq_mk_relKauffmanSkeinModule_mk_ne`: the quotient map is an isomorphism in convex
  regions of `ℝ³` and is not injective in the complement of a plane.
* `Skein.ReducedRelKauffmanSkeinModule.exists_basis_euclidean`,
  `mk_trivialKnot_eq_smul_iff_euclidean`, `nonempty_basis_cylinder`: values.
-/

namespace Skein

open scoped Manifold ContDiff

open Set

namespace ReducedRelKauffmanSkeinModule

section Relations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

variable (o : Manifold.Orientation I W) (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)
  (R : Type*) [CommRing R] (a x : Rˣ) {directed : Prop}

/-- **The quotient map.**  There is a surjective linear map of the relative Kauffman skein
module onto the reduced one which sends the class of each relative framed link to its class.  If a
trivial component is removed from every link of the relative Kauffman skein module at the cost of
the factor `(a + a⁻¹) x⁻¹ - 1`, then it is an isomorphism. -/
theorem exists_linearMap_relKauffmanSkeinModule :
    ∃ π : RelKauffmanSkeinModule o N ξ R a x directed →ₗ[R]
        ReducedRelKauffmanSkeinModule o N ξ R a x directed,
      (∀ L, π (RelKauffmanSkeinModule.mk o N ξ R a x L) = mk o N ξ R a x L) ∧
      Function.Surjective π ∧
      ((∀ L L' : RelLinkOf I N ξ directed, IsRelTrivialUnion o N ξ L.1 L'.1 →
          RelKauffmanSkeinModule.mk o N ξ R a x L' =
            (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
              RelKauffmanSkeinModule.mk o N ξ R a x L) → Function.Bijective π) := by
  refine ⟨Submodule.mkQ _, fun _ => rfl, Submodule.mkQ_surjective _, fun h =>
    ⟨LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ _).trans (Submodule.span_eq_bot.2 ?_)),
      Submodule.mkQ_surjective _⟩⟩
  rintro _ ⟨L, L', hu, rfl⟩
  rw [h L L' hu, sub_self]

/-- Isotopic relative framed links have the same class in the reduced relative Kauffman skein
module. -/
theorem mk_eq_of_relIsotopic {L L' : RelLinkOf I N ξ directed}
    (h : RelIsotopic I N ξ ⟨L.1, L.2.1⟩ ⟨L'.1, L'.2.1⟩) :
    mk o N ξ R a x L = mk o N ξ R a x L' :=
  congrArg Submodule.Quotient.mk (RelKauffmanSkeinModule.mk_eq_of_relIsotopic o N ξ R a x h)

/-- Relative framed links carried to each other by such a motion have the same class. -/
theorem mk_eq_of_ambient {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 3) W]
    [T2Space W] [IsManifold (𝓡∂ 3) ∞ W] (o : Manifold.Orientation (𝓡∂ 3) W) {k : ℕ}
    (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R] (a x : Rˣ)
    {L L' : RelLinkOf (𝓡∂ 3) univ ξ directed} (Φ : ℝ → W ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ W)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun z : ℝ × W => Φ z.1 z.2))
    (h0 : ∀ p, Φ 0 p = p) (hb : ∀ u, ∀ p ∈ (𝓡∂ 3).boundary W, Φ u p = p)
    (h1 : Φ 1 '' L.1 = L'.1) : mk o univ ξ R a x L = mk o univ ξ R a x L' :=
  mk_eq_of_relIsotopic o univ ξ R a x (relIsotopic_iff_ambient.2 ⟨Φ, hΦ, h0, hb, h1⟩)

/-- The Kauffman skein relation: `[L₊] + [L₋] = x ([L₀] + [L∞])` for a Kauffman quadruple of
relative framed links. -/
theorem mk_quadruple {Lp Lm L0 Li : RelLinkOf I N ξ directed}
    (h : IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1) :
    mk o N ξ R a x Lp + mk o N ξ R a x Lm =
      (x : R) • (mk o N ξ R a x L0 + mk o N ξ R a x Li) := by
  obtain ⟨π, hπ, -⟩ := exists_linearMap_relKauffmanSkeinModule o N ξ R a x (directed := directed)
  simpa only [map_add, map_smul, hπ] using
    congrArg π (RelKauffmanSkeinModule.mk_quadruple o N ξ R a x h)

/-- The framing relation: `[L⁽¹⁾] = a [L]` for a positive twist of the framing of relative
framed links. -/
theorem mk_framingTwist {L L' : RelLinkOf I N ξ directed} (h : IsRelFramingTwist o N ξ L.1 L'.1) :
    mk o N ξ R a x L' = (a : R) • mk o N ξ R a x L := by
  obtain ⟨π, hπ, -⟩ := exists_linearMap_relKauffmanSkeinModule o N ξ R a x (directed := directed)
  simpa only [map_smul, hπ] using
    congrArg π (RelKauffmanSkeinModule.mk_framingTwist o N ξ R a x h)

/-- The relation removing a trivial component: `[L ⊔ T₁] = ((a + a⁻¹) x⁻¹ - 1) [L]` for every
relative framed link `L` and every union of `L` with a trivial framed knot. -/
theorem mk_trivialUnion {L L' : RelLinkOf I N ξ directed} (h : IsRelTrivialUnion o N ξ L.1 L'.1) :
    mk o N ξ R a x L' =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o N ξ R a x L :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨L, L', h, rfl⟩)

variable (directed) in
/-- The classes of relative framed links span the reduced relative Kauffman skein module. -/
theorem span_range_mk :
    Submodule.span R (Set.range (mk o N ξ R a x (directed := directed))) = ⊤ := by
  obtain ⟨π, hπ, h, -⟩ := exists_linearMap_relKauffmanSkeinModule o N ξ R a x (directed := directed)
  rw [← LinearMap.range_eq_top.2 h, ← Submodule.map_top,
    ← RelKauffmanSkeinModule.span_range_mk o N ξ R a x directed, Submodule.map_span, ← range_comp]
  exact congrArg _ (congrArg range (funext fun L => (hπ L).symm))

/-- **Universal property of the reduced relative Kauffman skein module.**  A function `f` on
relative framed links with values in an `R`-module which takes the same value on isotopic links
and satisfies `f L₊ + f L₋ = x • (f L₀ + f L∞)` for every Kauffman quadruple,
`f L⁽¹⁾ = a • f L` for every positive twist of the framing and
`f (L ⊔ T₁) = ((a + a⁻¹) x⁻¹ - 1) • f L` for every union with a trivial framed knot, is induced
by exactly one linear map on the reduced relative Kauffman skein module. -/
theorem existsUnique_lift {P : Type*} [AddCommGroup P] [Module R P]
    (f : RelLinkOf I N ξ directed → P)
    (hiso : ∀ L L' : RelLinkOf I N ξ directed,
      RelIsotopic I N ξ ⟨L.1, L.2.1⟩ ⟨L'.1, L'.2.1⟩ → f L = f L')
    (hquad : ∀ Lp Lm L0 Li : RelLinkOf I N ξ directed,
      IsRelKauffmanQuadruple o N ξ Lp.1 Lm.1 L0.1 Li.1 → f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : RelLinkOf I N ξ directed,
      IsRelFramingTwist o N ξ L.1 L'.1 → f L' = (a : R) • f L)
    (htriv : ∀ L L' : RelLinkOf I N ξ directed, IsRelTrivialUnion o N ξ L.1 L'.1 →
      f L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • f L) :
    ∃! Φ : ReducedRelKauffmanSkeinModule o N ξ R a x directed →ₗ[R] P,
      ∀ L, Φ (mk o N ξ R a x L) = f L := by
  obtain ⟨Ψ, hΨ, -⟩ := RelKauffmanSkeinModule.existsUnique_lift o N ξ R a x f hiso hquad htwist
    fun L T _ h => by
      rw [htriv L T h, smul_smul]
      congr 1
      have hx : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := Units.mul_inv x
      linear_combination ((a : R) + ((a⁻¹ : Rˣ) : R)) * hx
  refine ⟨Submodule.liftQ _ Ψ (Submodule.span_le.2 ?_), hΨ, fun Φ hΦ => ?_⟩
  · rintro r ⟨L, L', h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hΨ, hΨ, htriv L L' h, sub_self]
  · refine LinearMap.ext_on_range (span_range_mk o N ξ R a x directed) fun L => ?_
    exact (hΦ L).trans (hΨ L).symm

/-- **Isotopy is ambient isotopy fixing the boundary.**  In a 3-manifold with boundary let a
function of relative framed links take the same value on two links when one is carried to the other
by the end of a smooth family of diffeomorphisms which starts at the identity and fixes every point
of the boundary.  If it satisfies the three relations, then it is induced by exactly one linear map
on the reduced relative Kauffman skein module. -/
theorem existsUnique_lift_ambient {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 3) W] [T2Space W] [IsManifold (𝓡∂ 3) ∞ W]
    (o : Manifold.Orientation (𝓡∂ 3) W) {k : ℕ} (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R]
    (a x : Rˣ) {P : Type*} [AddCommGroup P] [Module R P] (f : RelLinkOf (𝓡∂ 3) univ ξ directed → P)
    (hiso : ∀ (L L' : RelLinkOf (𝓡∂ 3) univ ξ directed) (Φ : ℝ → W ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ W),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun z : ℝ × W => Φ z.1 z.2) →
      (∀ p, Φ 0 p = p) → (∀ u, ∀ p ∈ (𝓡∂ 3).boundary W, Φ u p = p) → Φ 1 '' L.1 = L'.1 →
      f L = f L')
    (hquad : ∀ Lp Lm L0 Li : RelLinkOf (𝓡∂ 3) univ ξ directed,
      IsRelKauffmanQuadruple o univ ξ Lp.1 Lm.1 L0.1 Li.1 → f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : RelLinkOf (𝓡∂ 3) univ ξ directed,
      IsRelFramingTwist o univ ξ L.1 L'.1 → f L' = (a : R) • f L)
    (htriv : ∀ L L' : RelLinkOf (𝓡∂ 3) univ ξ directed, IsRelTrivialUnion o univ ξ L.1 L'.1 →
      f L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • f L) :
    ∃! Ψ : ReducedRelKauffmanSkeinModule o univ ξ R a x directed →ₗ[R] P,
      ∀ L, Ψ (mk o univ ξ R a x L) = f L :=
  existsUnique_lift o univ ξ R a x f
    (fun L L' h => by
      obtain ⟨Φ, hΦ, h0, hb, h1⟩ := relIsotopic_iff_ambient.1 h
      exact hiso L L' Φ hΦ h0 hb h1)
    hquad htwist htriv

/-- **The augmentation at `a = x = 1`.**  For `a = x = 1` there is a linear functional on the
reduced relative Kauffman skein module which takes the value `1` on the class of every relative
framed link. -/
theorem exists_augmentation (directed : Prop) :
    ∃ ε : ReducedRelKauffmanSkeinModule o N ξ R 1 1 directed →ₗ[R] R,
      ∀ L, ε (mk o N ξ R 1 1 L) = 1 := by
  obtain ⟨ε, hε, -⟩ := existsUnique_lift o N ξ R 1 1 (fun _ : RelLinkOf I N ξ directed => (1 : R))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp)
  exact ⟨ε, hε⟩

/-- For `a = x = 1` and a non-trivial ring, no relative framed link has class zero in the reduced
relative Kauffman skein module. -/
theorem mk_ne_zero [Nontrivial R] (L : RelLinkOf I N ξ directed) : mk o N ξ R 1 1 L ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_augmentation o N ξ R directed
  intro h
  have h1 := hε L
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- **Without framed points: framed links.**  With no framed points and the whole manifold as
region, the reduced relative Kauffman skein module is the Kauffman skein module of framed links
divided by its relations removing a trivial component: there is a linear isomorphism which sends
the class of each relative framed link to the class of the same link. -/
theorem exists_linearEquiv_kauffmanSkeinModule (directed : Prop) (ξ : Fin 0 → ℝ → W) :
    ∃ e : ReducedRelKauffmanSkeinModule o univ ξ R a x directed ≃ₗ[R]
        (KauffmanSkeinModule o R a x ⧸ KauffmanSkeinModule.trivialComponentRelations o R a x),
      ∀ L : RelLinkOf I univ ξ directed, e (mk o univ ξ R a x L) =
        Submodule.Quotient.mk (kauffmanSkeinModule.toReduced o R a x L.toFramedLink) := by
  obtain ⟨e, he⟩ :=
    RelKauffmanSkeinModule.exists_linearEquiv_kauffmanSkeinModule o R a x directed ξ
  refine ⟨Submodule.Quotient.equiv _ _ e ?_, fun L => congrArg Submodule.Quotient.mk (he L)⟩
  rw [KauffmanSkeinModule.trivialComponentRelations, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨r, ⟨L, L', h, rfl⟩, rfl⟩
    refine ⟨L.toFramedLink, L'.toFramedLink, (isRelTrivialUnion_fin_zero_iff o _ _).1 h, ?_⟩
    simp only [LinearEquiv.coe_coe, map_sub, map_smul, he]
  · rintro ⟨L, L', h, rfl⟩
    have hd (L : FramedLink I W) : IsDirectedRelLink I univ ξ (L : Set W) :=
      isDirectedRelLink_fin_zero_iff.2 (isRelLink_fin_zero_iff.2 ⟨L, rfl⟩)
    refine ⟨_, ⟨⟨L, (hd L).1, fun _ => hd L⟩, ⟨L', (hd L').1, fun _ => hd L'⟩,
      (isRelTrivialUnion_fin_zero_iff o _ _).2 h, rfl⟩, ?_⟩
    simp only [LinearEquiv.coe_coe, map_sub, map_smul, he]
    rfl

end Relations

section Regions

/-- **In a region in two pieces the reduced module is a proper quotient.**  In the complement
of the plane `x = 4` of `ℝ³`, without framed points, at `a = x = 1`, there are two relative framed
links, one of them the union of the other with a trivial framed knot, which have the same class in
the reduced relative Kauffman skein module and different classes in the relative Kauffman skein
module. -/
theorem exists_mk_eq_mk_relKauffmanSkeinModule_mk_ne (R : Type*) [CommRing R] [Nontrivial R]
    (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) (directed : Prop) :
    ∃ L L' : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) {p : EuclideanSpace ℝ (Fin 3) | p 0 ≠ 4} ξ
        directed,
      mk (Manifold.Orientation.euclidean 3) _ ξ R 1 1 L' =
        mk (Manifold.Orientation.euclidean 3) _ ξ R 1 1 L ∧
      RelKauffmanSkeinModule.mk (Manifold.Orientation.euclidean 3) _ ξ R 1 1 L' ≠
        RelKauffmanSkeinModule.mk (Manifold.Orientation.euclidean 3) _ ξ R 1 1 L := by
  obtain ⟨L, L', h, hne⟩ := RelKauffmanSkeinModule.exists_mk_trivialUnion_ne_split R ξ directed
  exact ⟨L, L', by simp [mk_trivialUnion _ _ ξ R 1 1 h], hne⟩

/-- **In a convex region nothing is divided out.**  For any framed points on the boundary of a
convex region of `ℝ³`, as all of `ℝ³` or the cylinder `D² × I`, the relative Kauffman skein module
is carried isomorphically onto the reduced one, each class to the class of the same link: there the
relation for a trivial component follows from the skein and framing relations and the value of the
trivial knot beside the empty link. -/
theorem exists_linearEquiv_relKauffmanSkeinModule_convex {N : Set (EuclideanSpace ℝ (Fin 3))}
    (hN : Convex ℝ N)
    (o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    {k : ℕ} (ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3))
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ) (R : Type*) [CommRing R] (a x : Rˣ)
    (directed : Prop) :
    ∃ e : RelKauffmanSkeinModule o N ξ R a x directed ≃ₗ[R]
        ReducedRelKauffmanSkeinModule o N ξ R a x directed,
      ∀ L, e (RelKauffmanSkeinModule.mk o N ξ R a x L) = mk o N ξ R a x L := by
  obtain ⟨π, hπ, -, h⟩ := exists_linearMap_relKauffmanSkeinModule o N ξ R a x (directed := directed)
  exact ⟨.ofBijective π (h fun _ _ hu =>
    RelKauffmanSkeinModule.mk_trivialUnion_convex hN o hξ R a x hu), hπ⟩

/-- **The reduced relative Kauffman skein module of `ℝ³` is free of rank one.**  Without framed
points and with all of `ℝ³` as region, the module is free of rank one on the class of the empty
link, for every commutative ring and all units `a`, `x`: the value `S_{3,∞}(S³) = R` of the
source. -/
theorem exists_basis_euclidean (R : Type*) [CommRing R] (a x : Rˣ)
    (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) (directed : Prop) :
    ∃ (E : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) univ ξ directed)
      (b : Module.Basis (Fin 1) R
        (ReducedRelKauffmanSkeinModule (Manifold.Orientation.euclidean 3) univ ξ R a x directed)),
      E.1 = ∅ ∧ b 0 = mk (Manifold.Orientation.euclidean 3) univ ξ R a x E := by
  obtain ⟨e, he⟩ := exists_linearEquiv_relKauffmanSkeinModule_convex convex_univ
    (Manifold.Orientation.euclidean 3) ξ ⟨nofun, nofun, nofun, nofun⟩ R a x directed
  obtain ⟨E, b, hE, hb⟩ := RelKauffmanSkeinModule.exists_basis_euclidean R a x directed ξ
  exact ⟨E, b.map e, hE, by rw [Module.Basis.map_apply, hb, he]⟩

/-- **The value of the trivial framed knot is forced.**  Without framed points and with all of
`ℝ³` as region, the class of a trivial framed knot is `c` times the class of the empty link
only for `c = (a + a⁻¹) x⁻¹ - 1`: `T₁ = ((a + a⁻¹ - x) / x) ∅`, as in the source, and no other
multiple. -/
theorem mk_trivialKnot_eq_smul_iff_euclidean (R : Type*) [CommRing R] (a x : Rˣ)
    (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) {directed : Prop}
    {L T : RelLinkOf 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) univ ξ directed} (hL : L.1 = ∅)
    (h : IsRelTrivialUnion (Manifold.Orientation.euclidean 3) univ ξ L.1 T.1) (c : R) :
    mk (Manifold.Orientation.euclidean 3) univ ξ R a x T =
        c • mk (Manifold.Orientation.euclidean 3) univ ξ R a x L ↔
      c = ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_relKauffmanSkeinModule_convex convex_univ
    (Manifold.Orientation.euclidean 3) ξ ⟨nofun, nofun, nofun, nofun⟩ R a x directed
  rw [← he, ← he, ← map_smul, e.injective.eq_iff]
  exact RelKauffmanSkeinModule.mk_trivialKnot_eq_smul_iff_euclidean R a x directed ξ hL h c

/-- **The rank for the cylinder.**  Over the Laurent polynomials in `x` with coefficients the
Laurent polynomials in `a` over the integers, the reduced relative Kauffman skein module of the
cylinder `x² + y² ≤ 1`, `0 ≤ z ≤ 1` of `ℝ³` with `2n` directed framed points on its lateral surface
has a basis with `(2n - 1)!!` elements: one element without framed points, one for two framed
points, three for four. -/
theorem nonempty_basis_cylinder
    (o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (a x : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) =
      LaurentPolynomial.C (LaurentPolynomial.T 1))
    (hx : (x : LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.T 1)
    (n : ℕ) (ξ : Fin (2 * n) → ℝ → EuclideanSpace ℝ (Fin 3))
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) :
    Nonempty (Module.Basis (Fin (Nat.doubleFactorial (2 * n - 1)))
      (LaurentPolynomial (LaurentPolynomial ℤ))
      (ReducedRelKauffmanSkeinModule o
        {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ
        (LaurentPolynomial (LaurentPolynomial ℤ)) a x True)) := by
  obtain ⟨e, -⟩ := exists_linearEquiv_relKauffmanSkeinModule_convex RelKauffmanCylinder.convex_cyl
    o ξ hξ (LaurentPolynomial (LaurentPolynomial ℤ)) a x True
  exact (RelKauffmanSkeinModule.nonempty_basis_cylinder o a x ha hx n ξ hξ hside).map fun B =>
    B.map e

end Regions

end ReducedRelKauffmanSkeinModule

end Skein
