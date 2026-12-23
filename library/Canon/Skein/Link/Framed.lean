import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Contractible

noncomputable section

open Set unitInterval
open scoped Manifold

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

/-- `-1 < 1`, so that the thickening interval `[-1,1]` is a manifold with boundary.
See more: przytycki-sikora-skein-algebras-surfaces, §1.5, unnumbered.
Catalogue: qt-def-link-diagram-on-a-surface. -/
instance fact_neg_one_lt_one_real : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩

namespace FramedLink

variable {F : Type*} [TopologicalSpace F]

/-- The projection to `F` of the core of the component `k` of a link in `F × [-1, 1]`. -/
def coreProjection (L : FramedLink (F × Icc (-1 : ℝ) 1)) (k : L.ι) : C(Circle, F) :=
  ⟨fun θ => (L.toFun k (θ, ½, ½)).1, by fun_prop⟩

/-- Each framing segment of a link in `F × [-1, 1]` lies over a single point of `F`, the
projection of the core. -/
def HasVerticalBand (L : FramedLink (F × Icc (-1 : ℝ) 1)) : Prop :=
  ∀ k θ s, (L.toFun k (θ, band s, ½)).1 = L.coreProjection k θ

end FramedLink

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A special framed arc in `M` relative to the arcs `γ₀ γ₁ : [0,1] → ∂M`: the band
`ı(s, t) = T(band s, t, ½)` of an injective thickening `T : [0,1]³ → M`, with `ı(s,0) = γ₀ s`,
`ı(s,1) = γ₁ s` on `∂M` and `ı(s,t)` in the interior of `M` for `0 < t < 1`.
The data differ from the source's definition (p. 16) and are more general. The source's arc is
an embedding of the square; here the datum is an injective map `T` of the cube `[0,1]³`, of
which the source's `ı` is the sub-band `T(band s, t, ½)`: the source does not give the
thickening `T`. `M` is any charted space with a model with corners: neither dimension `3` nor
an orientation is required.
See more: Przytycki–Sikora, p. 16, unnumbered.
Catalogue: qt-def-special-framed-arc-in-a-3-manifold-with-boundary. -/
structure SpecialFramedArc (γ₀ γ₁ : I → M) where
  /-- The thickening of the band. -/
  toFun : C(I × I × I, M)
  /-- The thickening is injective (an embedding, `[0,1]³` being compact). -/
  injective : Function.Injective toFun
  /-- The start arc `γ₀` lies on `∂M`. -/
  start_mem : ∀ s, γ₀ s ∈ 𝓜.boundary M
  /-- The end arc `γ₁` lies on `∂M`. -/
  finish_mem : ∀ s, γ₁ s ∈ 𝓜.boundary M
  /-- The band starts on `γ₀`: `ı(s, 0) = γ₀ s`. -/
  toFun_zero : ∀ s, toFun (FramedLink.band s, 0, ½) = γ₀ s
  /-- The band ends on `γ₁`: `ı(s, 1) = γ₁ s`. -/
  toFun_one : ∀ s, toFun (FramedLink.band s, 1, ½) = γ₁ s
  /-- Away from its ends the band lies in the interior of `M`. -/
  mem_interior : ∀ s (t : I), 0 < t → t < 1 → toFun (FramedLink.band s, t, ½) ∈ 𝓜.interior M

/-- The band `{ı(s,t)}` of a special framed arc.
See more: przytycki-sikora, p.16, prose, unnumbered.
Catalogue: qt-def-special-framed-arc-in-a-3-manifold-with-boundary. -/
def SpecialFramedArc.band {γ₀ γ₁ : I → M} (K : SpecialFramedArc 𝓜 γ₀ γ₁) : Set M :=
  {x | ∃ s t, K.toFun (FramedLink.band s, t, ½) = x}

/-- A relative framed link: a special framed arc together with a framed link in the interior of
`M`, with disjoint thickenings (the link may be empty).
See more: przytycki-sikora, p.16, prose, unnumbered.
Catalogue: qt-def-relative-framed-link. -/
structure RelativeFramedLink (γ₀ γ₁ : I → M) where
  /-- The special framed arc from `γ₀` to `γ₁`. -/
  arc : SpecialFramedArc 𝓜 γ₀ γ₁
  /-- The closed components, a framed link (possibly empty). -/
  link : FramedLink M
  /-- The thickening of the link lies in the interior of `M`. -/
  link_mem : ∀ k x, link.toFun k x ∈ 𝓜.interior M
  /-- The thickenings of the link and of the arc are disjoint. -/
  disjoint : ∀ k x y, link.toFun k x ≠ arc.toFun y

namespace RelativeFramedLink

variable {𝓜} {γ₀ γ₁ : I → M}

/-- The ribbon of a relative framed link: the band of its arc and the ribbon of its link.
See more: przytycki-sikora, p.16, prose, unnumbered.
Catalogue: qt-def-relative-framed-link. -/
def ribbon (L : RelativeFramedLink 𝓜 γ₀ γ₁) : Set M := L.arc.band ∪ L.link.ribbon

/-- Ambient isotopy fixed on `∂M`: a homotopy from the identity through homeomorphisms of `M`
fixing `∂M` pointwise, ending at a map carrying the ribbon of `L` onto that of `L'`.
See more: przytycki-sikora, p.16, prose, unnumbered.
Catalogue: qt-def-relative-framed-link. -/
def Isotopic (L L' : RelativeFramedLink 𝓜 γ₀ γ₁) : Prop :=
  ∃ φ : C(M, M), (ContinuousMap.id M).HomotopicWith φ
    (fun f => (∃ e : M ≃ₜ M, ⇑e = ⇑f) ∧ ∀ x ∈ 𝓜.boundary M, f x = x) ∧ φ '' L.ribbon = L'.ribbon

end RelativeFramedLink

/-- `L^{rel}_{fr}(M)`: relative framed links up to ambient isotopy fixed on `∂M`.
See more: przytycki-sikora, p.16, prose, unnumbered.
Catalogue: qt-def-relative-framed-link. -/
abbrev RelativeFramedLinkClass (γ₀ γ₁ : I → M) : Type _ :=
  Quot (RelativeFramedLink.Isotopic (𝓜 := 𝓜) (γ₀ := γ₀) (γ₁ := γ₁))

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  (𝓝 : ModelWithCorners ℝ E' H') (F : Type*) [TopologicalSpace F] [ChartedSpace H' F]

/-- A disc `D ⊂ F` meeting `∂F` in an arc: an injective square `δ : [0,1]² → F` with
`δ(s,0) ∈ ∂F` and `δ(s,u)` in the interior of `F` for `u > 0`.
These data are narrower than in the source (p. 23). The source has a disc as a subset and any
arc in it; here the disc is a parametrised injective square `δ` with one edge on `∂F`, and the
arc is the one arc `δ(band s, ½)` of that square (`arc`).
See more: Przytycki–Sikora, pp. 23-24, unnumbered.
Catalogue: qt-def-trivial-special-framed-arc-k0-and-the-disjoint-union-with-k0. -/
structure BoundaryDisc where
  /-- The square `δ` parametrising the disc. -/
  toFun : C(I × I, F)
  /-- The square is injective (an embedding, `[0,1]²` being compact). -/
  injective : Function.Injective toFun
  /-- The edge `δ(·, 0)` lies on `∂F`. -/
  boundary_mem : ∀ s, toFun (s, 0) ∈ 𝓝.boundary F
  /-- The rest of the square lies in the interior of `F`. -/
  interior_mem : ∀ s (u : I), 0 < u → toFun (s, u) ∈ 𝓝.interior F

namespace BoundaryDisc

variable {𝓝 F}

/-- The arc `γ(s) = δ(band s, ½)` of `D`, in the interior of `F`.
See more: przytycki-sikora, p.23-24, prose, unnumbered.
Catalogue: qt-def-trivial-special-framed-arc-k0-and-the-disjoint-union-with-k0. -/
def arc (D : BoundaryDisc 𝓝 F) (s : I) : F := D.toFun (FramedLink.band s, ½)

/-- The trivial special framed arc `K₀(s,t) = (γ(s), 1 - 2t)` in `F × [-1,1]` over the arc `γ` of
`D`, thickened by `D`; it runs from the top `F × {1}` to the bottom `F × {-1}`.
The source (p. 23) uses the thickened surface `F × I` with `I = [0, 1]` (p. 12), with height
coordinate `1 − t`. Here the thickened surface is `F × [-1,1]`, and `1 - 2t` is the printed
`1 − t` carried along `u ↦ 2u − 1` from `[0, 1]` to `[-1, 1]`. This only re-parametrises the
interval.
See more: przytycki-sikora, p.23-24, prose, unnumbered.
Catalogue: qt-def-trivial-special-framed-arc-k0-and-the-disjoint-union-with-k0. -/
def trivialArc (D : BoundaryDisc 𝓝 F) : SpecialFramedArc (𝓝.prod (𝓡∂ 1))
    (fun s => (D.arc s, (⟨1, by norm_num, le_rfl⟩ : Icc (-1 : ℝ) 1)))
    (fun s => (D.arc s, (⟨-1, le_rfl, by norm_num⟩ : Icc (-1 : ℝ) 1))) where
  toFun := ⟨fun x => (D.toFun (x.1, x.2.2), ⟨1 - 2 * (x.2.1 : ℝ), by
    constructor <;> linarith [x.2.1.2.1, x.2.1.2.2]⟩), by have := D.toFun.continuous; fun_prop⟩
  injective := by
    rintro ⟨s, t, u⟩ ⟨s', t', u'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (D.injective h₁)
    obtain rfl : t = t' :=
      Subtype.ext (by have := congrArg Subtype.val h₂; dsimp only at this; linarith)
    rfl
  start_mem s := by
    rw [ModelWithCorners.boundary_prod, boundary_Icc]; exact Or.inl ⟨trivial, Or.inr rfl⟩
  finish_mem s := by
    rw [ModelWithCorners.boundary_prod, boundary_Icc]; exact Or.inl ⟨trivial, Or.inl rfl⟩
  toFun_zero s := Prod.ext rfl (Subtype.ext (by
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, mul_zero, sub_zero]))
  toFun_one s := Prod.ext rfl (Subtype.ext (by norm_num))
  mem_interior s t h0 h1 := by
    rw [ModelWithCorners.interior_prod]
    refine ⟨D.interior_mem _ _ (by change (0 : ℝ) < 1 / 2; norm_num), ?_⟩
    have h0 : (0 : ℝ) < t := h0
    have h1 : (t : ℝ) < 1 := h1
    exact Icc_isInteriorPoint_interior ⟨show (-1 : ℝ) < 1 - 2 * t by linarith,
      show 1 - 2 * (t : ℝ) < 1 by linarith⟩

/-- `L ∪ K₀`: a framed link in the interior of `F × [-1,1]`, pushed off `D × [-1,1]`, together
with the trivial arc `K₀`, as a relative framed link.
This is narrower than the source (pp. 23–24). There the operation applies to any framed link,
after it has been pushed into the interior and off `D × [-1,1]`. Here it is defined only for a
framed link that already lies in the interior and off `D × [-1,1]` (the hypotheses `hL`, `hD`).
The pushing, and its uniqueness up to isotopy, are not formalised.
See more: przytycki-sikora, p.23-24, prose, unnumbered.
Catalogue: qt-def-trivial-special-framed-arc-k0-and-the-disjoint-union-with-k0. -/
def unionTrivialArc (D : BoundaryDisc 𝓝 F) (L : FramedLink (F × Icc (-1 : ℝ) 1))
    (hL : ∀ k x, L.toFun k x ∈ (𝓝.prod (𝓡∂ 1)).interior (F × Icc (-1 : ℝ) 1))
    (hD : ∀ k x, (L.toFun k x).1 ∉ range D.toFun) : RelativeFramedLink (𝓝.prod (𝓡∂ 1))
      (fun s => (D.arc s, (⟨1, by norm_num, le_rfl⟩ : Icc (-1 : ℝ) 1)))
      (fun s => (D.arc s, (⟨-1, le_rfl, by norm_num⟩ : Icc (-1 : ℝ) 1))) where
  arc := D.trivialArc
  link := L
  link_mem := hL
  disjoint k x y h := hD k x ⟨(y.1, y.2.2), (congrArg Prod.fst h).symm⟩

end BoundaryDisc

/-- A link in a surface `F`: finitely many disjoint simple closed curves in the interior of `F`.
See more: przytycki-sikora, p.15, prose, unnumbered.
Catalogue: qt-not-links-without-boundary-parallel-components-b-f. -/
structure SurfaceLink where
  /-- The components. -/
  ι : Type
  /-- There are finitely many components. -/
  [fintype : Fintype ι]
  /-- The closed curve of each component. -/
  toFun : ι → C(Circle, F)
  /-- The curves are simple and pairwise disjoint. -/
  injective : Function.Injective fun p : ι × Circle => toFun p.1 p.2
  /-- The curves lie in the interior of `F`. -/
  mem_interior : ∀ k θ, toFun k θ ∈ 𝓝.interior F

namespace SurfaceLink

variable {𝓝 F}

/-- Ambient isotopy of links in `F`: a homotopy from the identity through homeomorphisms of `F`,
ending at a map carrying the curves of `L` onto those of `L'`.
See more: przytycki-sikora, p.15, prose, unnumbered.
Catalogue: qt-not-links-without-boundary-parallel-components-b-f. -/
def Isotopic (L L' : SurfaceLink 𝓝 F) : Prop :=
  ∃ φ : C(F, F), (ContinuousMap.id F).HomotopicWith φ (fun f => ∃ e : F ≃ₜ F, ⇑e = ⇑f) ∧
    φ '' (⋃ k, range (L.toFun k)) = ⋃ k, range (L'.toFun k)

/-- The component `k` of `L` is parallel to the boundary: it cobounds an embedded annulus
`A : S¹ × [0,1] → F` with a boundary circle, `A(θ,0) ∈ ∂F` and `A(θ,1) = L_k(θ)`.
See more: przytycki-sikora-skein-algebras-surfaces, §1.1, unnumbered.
See more: przytycki-sikora, p.15, prose, unnumbered.
Catalogue: qt-def-boundary-parallel-knot, qt-not-links-without-boundary-parallel-components-b-f. -/
def IsBoundaryParallel (L : SurfaceLink 𝓝 F) (k : L.ι) : Prop :=
  ∃ A : C(Circle × I, F), Function.Injective A ∧ (∀ θ, A (θ, 0) ∈ 𝓝.boundary F) ∧
    ∀ θ, A (θ, 1) = L.toFun k θ

end SurfaceLink

/-- `B'(F)`: isotopy classes of links in `F` with no homotopically trivial component and no
component parallel to the boundary (the empty link included).
The carrier differs from the source (pp. 13, 15). There ℬ′(F) is a set of links, one chosen in
each isotopy class. This declaration is instead the set of the classes themselves
(`Quot SurfaceLink.Isotopic`) that have a representative with no homotopically trivial and no
boundary-parallel component. `SurfaceLink` requires the curves to lie in the interior of `F`,
which the source does not state. Also, `F` is any charted space here, whereas p. 13 makes its
own assumptions on `F`.
See more: przytycki-sikora, p.15, prose, unnumbered.
Catalogue: qt-not-links-without-boundary-parallel-components-b-f. -/
def nonBoundaryParallelLinks : Set (Quot (SurfaceLink.Isotopic (𝓝 := 𝓝) (F := F))) :=
  {c | ∃ L, Quot.mk _ L = c ∧ ∀ k, ¬(L.toFun k).Nullhomotopic ∧ ¬L.IsBoundaryParallel k}

/-- A relative (unframed) link in `F` from `p₀ ∈ ∂F` to `p₁ ∈ ∂F`: a link `L₀` in the interior
of `F` and a disjoint arc `K` with `K(0) = p₀`, `K(1) = p₁`, `K(t)` interior for `0 < t < 1`.
This is wider than the source (p. 17). There `p₀` and `p₁` come with disjoint arcs `γ₀`, `γ₁`
in a common component of `∂F`. Here `p₀`, `p₁` are any two points of `∂F`. The arcs `γ₀`,
`γ₁`, their disjointness and the common component of `∂F` are not required; they enter only
in `IsThickening`.
See more: przytycki-sikora, p.17, prose, unnumbered.
Catalogue: qt-def-relative-unframed-link-in-a-surface-f-and-b-rel-f. -/
structure RelativeSurfaceLink (p₀ p₁ : F) extends SurfaceLink 𝓝 F where
  /-- The arc `K` from `p₀` to `p₁`. -/
  arc : C(I, F)
  /-- The arc is injective (an embedded arc). -/
  arc_injective : Function.Injective arc
  /-- The arc is disjoint from the closed curves `L₀`. -/
  disjoint : ∀ k θ t, toFun k θ ≠ arc t
  /-- The start point `p₀` lies on `∂F`. -/
  start_mem : p₀ ∈ 𝓝.boundary F
  /-- The end point `p₁` lies on `∂F`. -/
  finish_mem : p₁ ∈ 𝓝.boundary F
  /-- The arc starts at `p₀`. -/
  arc_zero : arc 0 = p₀
  /-- The arc ends at `p₁`. -/
  arc_one : arc 1 = p₁
  /-- Away from its ends the arc lies in the interior of `F`. -/
  arc_mem : ∀ t : I, 0 < t → t < 1 → arc t ∈ 𝓝.interior F

namespace RelativeSurfaceLink

variable {𝓝 F} {p₀ p₁ : F}

/-- Ambient isotopy of relative links, fixed on `∂F`.
The source (p. 17) states no condition on `∂F` and defines no isotopy of relative links in
`F`. The condition used here is the one the same paper gives for relative framed links in `M`
(p. 16), imposed here for `F`.
The following informal remark, which is not proved in this library, explains why the condition
is needed. An isotopy of `F` that turns the boundary circle through `p₀`, `p₁` once carries an
arc to its image under the twist along that circle. On a one-holed torus the thickenings of
these two arcs are not isotopic as relative framed links. So without the condition, the
identification of ℬ^rel(F) with framed relative links (p. 17), as we formalise it, would fail.
See more: przytycki-sikora, p.17, prose, unnumbered.
Catalogue: qt-def-relative-unframed-link-in-a-surface-f-and-b-rel-f. -/
def Isotopic (L L' : RelativeSurfaceLink 𝓝 F p₀ p₁) : Prop :=
  ∃ φ : C(F, F), (ContinuousMap.id F).HomotopicWith φ
    (fun f => (∃ e : F ≃ₜ F, ⇑e = ⇑f) ∧ ∀ x ∈ 𝓝.boundary F, f x = x) ∧
    φ '' (range L.arc ∪ ⋃ k, range (L.toFun k)) = range L'.arc ∪ ⋃ k, range (L'.toFun k)

/-- `L^{rel}(F)`: the relative links with no homotopically trivial closed component.
See more: przytycki-sikora, p.17, prose, unnumbered.
Catalogue: qt-def-relative-unframed-link-in-a-surface-f-and-b-rel-f. -/
def IsEssential (L : RelativeSurfaceLink 𝓝 F p₀ p₁) : Prop := ∀ k, ¬(L.toFun k).Nullhomotopic

/-- `B^{rel}(F)`: one relative link (the chosen representative) from each isotopy class in
`L^{rel}(F)`.
The source (p. 17) allows any such set of representatives. Here it is the particular set of
representatives chosen by `Quot.out`.
See more: przytycki-sikora, p.17, prose, unnumbered.
Catalogue: qt-def-relative-unframed-link-in-a-surface-f-and-b-rel-f. -/
def basis : Set (RelativeSurfaceLink 𝓝 F p₀ p₁) :=
  {L | L.IsEssential ∧ (Quot.mk Isotopic L).out = L}

/-- The relative framed link `R` in `F × [-1,1]` is a thickening of `L = L₀ ∪ K` in `F × {0}` (a
regular neighbourhood of `L` in `F`). This means:
* `R` runs from `γ₀ × {0}` to `γ₁ × {0}`, where `γ₀`, `γ₁` are disjoint arcs in the component
  of `∂F` through `p₀`, with `γ₀(½) = p₀` and `γ₁(½) = p₁`;
* the core of the arc of `R` is `K × {0}`;
* the components of the link of `R` correspond to those of `L₀`, each with core `L₀ₖ × {0}`;
* the ribbon of `R` lies in `F × {0}` (framing parallel to `F`).
The source (p. 17) describes this thickening in prose. Here the surface sits at height `0` of
`F × [-1,1]`, the middle of the interval, as `1/2` is the middle of `I = [0, 1]`. The
description becomes a predicate on a pair `(L, R)`. No regular neighbourhood is constructed,
and this module does not show that every `L` has a thickening `R`.
See more: przytycki-sikora, p.17, prose, unnumbered.
Catalogue: qt-def-relative-unframed-link-in-a-surface-f-and-b-rel-f. -/
def IsThickening {γ₀ γ₁ : I → F} (L : RelativeSurfaceLink 𝓝 F p₀ p₁)
    (R : RelativeFramedLink (𝓝.prod (𝓡∂ 1))
      (fun s => (γ₀ s, (⟨0, by norm_num, by norm_num⟩ : Icc (-1 : ℝ) 1)))
      (fun s => (γ₁ s, (⟨0, by norm_num, by norm_num⟩ : Icc (-1 : ℝ) 1)))) : Prop :=
  γ₀ ½ = p₀ ∧ γ₁ ½ = p₁ ∧ Disjoint (range γ₀) (range γ₁) ∧
    range γ₀ ∪ range γ₁ ⊆ connectedComponentIn (𝓝.boundary F) p₀ ∧
    (∀ t, R.arc.toFun (½, t, ½) = (L.arc t, ⟨0, by norm_num, by norm_num⟩)) ∧
    (∃ e : R.link.ι ≃ L.ι, ∀ k θ,
      R.link.toFun k (θ, ½, ½) = (L.toFun (e k) θ, ⟨0, by norm_num, by norm_num⟩)) ∧
    R.ribbon ⊆ {x | (x.2 : ℝ) = 0}

end RelativeSurfaceLink

/-- A collar of a boundary circle `γ` of `F`: an embedded annulus `C : S¹ × [0,1] → F` with
`C(θ,0) ∈ ∂F`; its end `C(·,0)` traces the boundary component `γ`.
See more: przytycki-sikora-skein-algebras-surfaces, §1.1, unnumbered.
Catalogue: qt-def-boundary-parallel-knot. -/
structure BoundaryCollar where
  /-- The annulus `C` parametrising the collar. -/
  toFun : C(Circle × I, F)
  /-- The annulus is injective (an embedding, `S¹ × [0,1]` being compact). -/
  injective : Function.Injective toFun
  /-- The end `C(·, 0)` lies on `∂F`. -/
  boundary_mem : ∀ θ, toFun (θ, 0) ∈ 𝓝.boundary F

namespace BoundaryCollar

variable {𝓝 F}

/-- The boundary component `γ = C(S¹ × {0})` of a collar.
See more: przytycki-sikora-skein-algebras-surfaces, §1.1, unnumbered.
Catalogue: qt-def-boundary-parallel-knot. -/
def component (C : BoundaryCollar 𝓝 F) : Set F := range fun θ => C.toFun (θ, 0)

/-- The boundary component of `C` is marked by `B ⊆ ∂F` when it contains a point of `B`.
See more: przytycki-sikora-skein-algebras-surfaces, §1.1, unnumbered.
Catalogue: qt-def-boundary-parallel-knot. -/
def IsMarked (C : BoundaryCollar 𝓝 F) (B : Set F) : Prop := (C.component ∩ B).Nonempty

/-- The boundary knot `K_γ` in `F × [-1,1]`: the sub-annulus `C(S¹ × [¼,¾])` at height `0`,
parallel to `γ` with framing parallel to `F`, thickened vertically.
The datum differs from the source (§1.1, p. 3). There one starts from a boundary component `γ`
and takes a knot parallel to it, without choosing one. Here the datum is a collar `C`, of which
`γ` is `C.component`. `knot` is one definite framed knot: the sub-annulus `C(S¹ × [¼,¾])` at
height `0` of `F × [-1,1]`, where the source uses `F × I`. This module does not show that
another collar of the same component gives an isotopic knot.
See more: przytycki-sikora-skein-algebras-surfaces, §1.1, unnumbered.
Catalogue: qt-def-boundary-parallel-knot. -/
def knot (C : BoundaryCollar 𝓝 F) : FramedLink (F × Icc (-1 : ℝ) 1) where
  ι := Unit
  toFun _ := ⟨fun x => (C.toFun (x.1, FramedLink.band x.2.1), ⟨(x.2.2 : ℝ) - 1 / 2, by
    constructor <;> linarith [x.2.2.2.1, x.2.2.2.2]⟩), by
      have : Continuous FramedLink.band := Continuous.subtype_mk (by fun_prop) _
      have := C.toFun.continuous; fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨rfl, h₁⟩ := Prod.mk.inj (C.injective h₁)
    obtain rfl : s = s' := Subtype.ext (by
      have := congrArg Subtype.val h₁; (try simp only [FramedLink.band] at this); linarith)
    obtain rfl : u = u' := Subtype.ext (by
      have := congrArg Subtype.val h₂; simp only [sub_left_inj] at this; exact this)
    rfl

end BoundaryCollar
