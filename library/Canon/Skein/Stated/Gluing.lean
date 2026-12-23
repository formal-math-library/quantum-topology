import Canon.Skein.Algebra.Stacking
import Canon.Skein.SolidTorus.Smooth
import Canon.Skein.Stated.Basic
import Canon.Skein.Stated.Splitting
import Canon.Skein.Stated.Reduced
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section

open Set unitInterval
open scoped Manifold

/-- The closed planar annulus `A` of inner radius `1` and outer radius `2` centred at the origin,
as a subset of `ℂ` (that is, `ℝ²` with the Euclidean norm).
See more: le-roots-of-unity, §1.4, unnumbered.
Catalogue: qt-con-the-standard-annulus-and-its-core-curve. -/
def closedAnnulus : Set ℂ := {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2}

/-- The parametrisation `(θ, r) ↦ ((3 + r)/2) θ i` of `A` by `S¹ × [-1,1]`. The inner circle is at
`r = -1`, the core `|x| = 3/2` at `r = 0`, and `θ = 1` gives the ray that passes through `(0,1)`
and `(0,2)`.
See more: le-roots-of-unity, §1.4, unnumbered.
Catalogue: qt-con-the-standard-annulus-and-its-core-curve. -/
def annulusPolar (p : Circle × ℝ) : ℂ :=
  (((3 + p.2) / 2 : ℝ) : ℂ) * ((p.1 : ℂ) * Complex.I)

/-- The vertically framed core circle `{|x| = 3/2}` of `A`, as a framed link in
`S¹ × (-1,1) × (-1,1)`. Its thickening is `(θ, s, u) ↦ ((θ, (u - ½)/2), (s - ½)/2)`, so the band
coordinate `s` is the one that moves in the vertical direction.
See more: le-roots-of-unity, §1.4, unnumbered.
Catalogue: qt-con-the-standard-annulus-and-its-core-curve. -/
def FramedLink.closedAnnulusCore :
    FramedLink ((Circle × Ioo (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1) where
  ι := Unit
  toFun _ :=
    ⟨fun q =>
      ((q.1, ⟨((q.2.2 : ℝ) - 1 / 2) / 2,
          ⟨by linarith [q.2.2.2.1], by linarith [q.2.2.2.2]⟩⟩),
        ⟨((q.2.1 : ℝ) - 1 / 2) / 2,
          ⟨by linarith [q.2.1.2.1], by linarith [q.2.1.2.2]⟩⟩), by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, z, a, b⟩ ⟨⟨⟩, w, c, d⟩ heq
    obtain ⟨hplane, hvert⟩ := Prod.mk.inj heq
    obtain ⟨rfl, hrad⟩ := Prod.mk.inj hplane
    have hac := congrArg Subtype.val hvert
    have hbd := congrArg Subtype.val hrad
    dsimp at hac hbd
    have eac : a = c := Subtype.ext (by linarith)
    have ebd : b = d := Subtype.ext (by linarith)
    subst eac
    subst ebd
    rfl

/-- The two marked points of `A_io`, each thickened to the vertical segment `s ↦ (P, band s - ½)`.
By default `P` is `P₁ = (1, -1)` on the inner circle, i.e. `(0,1)` in `A`; when `far` is true it
is `P₂ = (1, 1)` on the outer circle, i.e. `(0,2)`.
See more: le-roots-of-unity, §2.1, unnumbered.
See more: muller-skein-cluster-marked-surfaces, §12.2, unnumbered.
Catalogue: qt-con-the-marked-annulus-a-io-and-its-basic-arcs. -/
def annulusIOEnd (far : Bool) (x : I) : (Circle × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 :=
  ((1, ⟨cond far 1 (-1), by cases far <;> norm_num⟩),
    ⟨(FramedLink.band x : ℝ) - 1 / 2,
      ⟨by linarith [(FramedLink.band x).2.1], by linarith [(FramedLink.band x).2.2]⟩⟩)

/-- The vertically framed arc in `A_io` that runs from `P₁` to `P₂` and winds `n` times clockwise,
with no closed component beside it. The thickening is
`(s, t, u) ↦ ((exp ((u - ½)/4 - 2πnt), 2t - 1), s - ½)`. The values `n = 0, 1, -1` are the arcs
called `e`, `u`, `u⁻¹` by Lê.
See more: le-roots-of-unity, §2.1, unnumbered.
See more: muller-skein-cluster-marked-surfaces, §12.2, unnumbered.
Catalogue: qt-con-the-marked-annulus-a-io-and-its-basic-arcs. -/
def annulusIOArc (n : ℤ) :
    RelativeFramedLink (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 1) (𝓡∂ 1)) (𝓡∂ 1))
      (annulusIOEnd false) (annulusIOEnd true) where
  arc :=
    { toFun := ⟨fun q =>
          ((Circle.exp (((q.2.2 : ℝ) - 1 / 2) / 4 - 2 * Real.pi * n * q.2.1),
            ⟨2 * q.2.1 - 1, by constructor <;> linarith [q.2.1.2.1, q.2.1.2.2]⟩),
          ⟨(q.1 : ℝ) - 1 / 2, by constructor <;> linarith [q.1.2.1, q.1.2.2]⟩), by fun_prop⟩
      injective := by
        rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ hq
        simp only [Prod.ext_iff, ContinuousMap.coe_mk] at hq
        obtain ⟨⟨hangle, hradius⟩, hheight⟩ := hq
        have hy := congrArg Subtype.val hradius
        have hx := congrArg Subtype.val hheight
        dsimp at hy hx
        obtain rfl : y = y' := Subtype.ext (by linarith)
        obtain rfl : x = x' := Subtype.ext (by linarith)
        -- For fixed `y` the angle stays in an interval much shorter than a full turn.
        have hz := Circle.exp_injOn_Icc
          (a := -1 / 8 - 2 * Real.pi * n * y) (b := 1 / 8 - 2 * Real.pi * n * y)
          (by linarith [Real.two_le_pi])
          ⟨by linarith [z.2.1], by linarith [z.2.2]⟩
          ⟨by linarith [z'.2.1], by linarith [z'.2.2]⟩ hangle
        have hlast : z = z' := Subtype.ext (by linarith)
        subst hlast
        rfl
      start_mem := by
        intro s
        rw [ModelWithCorners.boundary_prod]
        rw [boundary_product]
        exact Set.mem_union_right _ ⟨⟨trivial, Or.inl rfl⟩, trivial⟩
      finish_mem := by
        intro s
        rw [ModelWithCorners.boundary_prod]
        rw [boundary_product]
        exact Set.mem_union_right _ ⟨⟨trivial, Or.inr rfl⟩, trivial⟩
      toFun_zero := by
        intro s
        refine Prod.ext (Prod.ext ?angle (Subtype.ext ?radius)) rfl
        case angle =>
          change Circle.exp (((1 / 2 : ℝ) - 1 / 2) / 4 - 2 * Real.pi * n * 0) = 1
          simp
        case radius =>
          change 2 * (0 : ℝ) - 1 = -1
          norm_num
      toFun_one := by
        intro s
        refine Prod.ext (Prod.ext ?angle (Subtype.ext ?radius)) rfl
        case angle =>
          change Circle.exp (((1 / 2 : ℝ) - 1 / 2) / 4 - 2 * Real.pi * n * 1) = 1
          have hturn := Circle.exp_int_mul_two_pi (-n)
          convert hturn using 2
          push_cast
          ring
        case radius =>
          change 2 * (1 : ℝ) - 1 = 1
          norm_num
      mem_interior := by
        intro s t h0 h1
        have hpos : (0 : ℝ) < t := h0
        have hlt : (t : ℝ) < 1 := h1
        have hband := (FramedLink.band s).2
        rw [ModelWithCorners.interior_prod]
        rw [ModelWithCorners.interior_prod]
        refine ⟨⟨?circle, ?radial⟩, ?vertical⟩
        case circle =>
          rw [ModelWithCorners.interior_eq_univ]
          trivial
        case radial =>
          refine Icc_isInteriorPoint_interior ⟨?_, ?_⟩ <;> dsimp <;>
            linarith [hband.1, hband.2]
        case vertical =>
          refine Icc_isInteriorPoint_interior ⟨?_, ?_⟩ <;> dsimp <;>
            linarith [hband.1, hband.2] }
  link := ⟨Empty, fun j => j.elim, fun q => q.1.elim⟩
  link_mem j := j.elim
  disjoint j := j.elim

/-- Compression of `𝔸 × [-1,1]` in the radial direction onto one of its two halves, which meet
along `r = 0`. With `inner` true the image is the inner half `r ∈ [-1,0]`, by `r ↦ (r - 1)/2`
(this is Lê's `½A_io`); otherwise it is the outer half, by `r ↦ (r + 1)/2`.
See more: le-roots-of-unity, §2.1, unnumbered.
Catalogue: qt-con-algebra-structure-on-the-relative-skein-module-of-the-marked. -/
def annulusIONest (inner : Bool)
    (x : (Circle × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1) : (Circle × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1 :=
  ((x.1.1,
    ⟨((x.1.2 : ℝ) + if inner then -1 else 1) / 2, by
      have hr := x.1.2.2
      constructor <;> split_ifs <;> linarith [hr.1, hr.2]⟩), x.2)

namespace Kauffman

variable
  (ornOpen : ManifoldOrientation
    (OpenAnnulus.model.prod 𝓘(ℝ, ℝ)) ((Circle × Ioo (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1))
  (orn : ManifoldOrientation
    (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 1) (𝓡∂ 1)) (𝓡∂ 1))
    ((Circle × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1))
variable (k : Type*) [CommRing k] (a : kˣ)

/-- The element `z` of `S(A)` represented by the core link `FramedLink.closedAnnulusCore`.
See more: le-roots-of-unity, §1.4, unnumbered.
Catalogue: qt-con-the-standard-annulus-and-its-core-curve. -/
def closedAnnulusCore :
    SkeinAlgebra (Circle × Ioo (-1 : ℝ) 1) ornOpen k a :=
  SkeinAlgebra.of _ ornOpen k a FramedLink.closedAnnulusCore

/-- The module `S(A_io)`: relative Kauffman bracket skeins in `𝔸 × [-1,1]` whose arc has its
endpoints above `P₁` and `P₂`.
See more: le-roots-of-unity, §2.1, unnumbered.
See more: muller-skein-cluster-marked-surfaces, §12.2, unnumbered.
Catalogue: qt-con-the-marked-annulus-a-io-and-its-basic-arcs. -/
abbrev annulusIOSkeinModule : Type _ := relativeSkeinModule
  ((Circle × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1) orn k a (annulusIOEnd false) (annulusIOEnd true)

/-- The skein in `S(A_io)` represented by `annulusIOArc m`. Taking `m = 0, 1, -1` gives `e`, `u`
and `u⁻¹`.
See more: le-roots-of-unity, §2.1, unnumbered.
See more: muller-skein-cluster-marked-surfaces, §12.2, unnumbered.
Catalogue: qt-con-the-marked-annulus-a-io-and-its-basic-arcs. -/
def annulusIOArcClass (m : ℤ) : annulusIOSkeinModule orn k a :=
  Submodule.Quotient.mk <| .single (Quot.mk _ (annulusIOArc m)) 1

/-- The defining relations of the algebra with nesting product. There are three kinds:
`[L₁][L₂] = [L]` whenever `L` is `L₁` compressed to the inner half together with `L₂` compressed
to the outer half; `[e] = 1`; and every relative Kauffman relation.
See more: le-roots-of-unity, §2.1, unnumbered.
Catalogue: qt-con-algebra-structure-on-the-relative-skein-module-of-the-marked. -/
def annulusIONestRel (v w : FreeAlgebra k
    (RelativeFramedLinkClass
      (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 1) (𝓡∂ 1)) (𝓡∂ 1))
      (annulusIOEnd false) (annulusIOEnd true))) : Prop :=
  (∃ K₁ K₂ K : RelativeFramedLink
      (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 1) (𝓡∂ 1)) (𝓡∂ 1))
      (annulusIOEnd false) (annulusIOEnd true),
    K.ribbon = annulusIONest true '' K₁.ribbon ∪ annulusIONest false '' K₂.ribbon ∧
    v = FreeAlgebra.ι k (Quot.mk _ K₁) * FreeAlgebra.ι k (Quot.mk _ K₂) ∧
    w = FreeAlgebra.ι k (Quot.mk _ K)) ∨
  (v = FreeAlgebra.ι k (Quot.mk _ (annulusIOArc 0)) ∧ w = 1) ∨
  ∃ r ∈ Submodule.span k (relativeSkeinRelations _ orn k a _ _),
    v = Finsupp.linearCombination k (FreeAlgebra.ι k) r ∧ w = 0

/-- The algebra structure on `S(A_io)` in which `L₁ L₂ = (½L₁) ∪ L₂`, the first factor being
nested inside the second, and in which `e` is the unit.
See more: le-roots-of-unity, §2.1, unnumbered.
Catalogue: qt-con-algebra-structure-on-the-relative-skein-module-of-the-marked. -/
abbrev AnnulusIOSkeinAlgebra : Type _ :=
  RingQuot (annulusIONestRel orn k a)

/-- The element `[L]` that a relative framed link `L` represents in the nesting algebra `S(A_io)`.
See more: le-roots-of-unity, §2.1, unnumbered.
Catalogue: qt-con-algebra-structure-on-the-relative-skein-module-of-the-marked. -/
def AnnulusIOSkeinAlgebra.of
    (L : RelativeFramedLink
      (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 1) (𝓡∂ 1)) (𝓡∂ 1))
      (annulusIOEnd false) (annulusIOEnd true)) :
    AnnulusIOSkeinAlgebra orn k a :=
  RingQuot.mkAlgHom k _ <| FreeAlgebra.ι k <| Quot.mk _ L

/-- The comparison map from the skein module `S(A_io)` to `AnnulusIOSkeinAlgebra`, linear and
sending `[L]` to `[L]`. That it is a bijection is a separate statement.
See more: le-roots-of-unity, §2.1, unnumbered.
Catalogue: qt-con-algebra-structure-on-the-relative-skein-module-of-the-marked. -/
def AnnulusIOSkeinAlgebra.mkL :
    annulusIOSkeinModule orn k a →ₗ[k] AnnulusIOSkeinAlgebra orn k a :=
  Submodule.liftQ (τ₁₂ := RingHom.id k) (M₂ := AnnulusIOSkeinAlgebra orn k a) _
    ((RingQuot.mkAlgHom k (annulusIONestRel orn k a)).toLinearMap
      ∘ₗ Finsupp.linearCombination k (FreeAlgebra.ι k))
    (by
      rw [Submodule.span_le]
      intro r hr
      change RingQuot.mkAlgHom k _ (Finsupp.linearCombination k (FreeAlgebra.ι k) r) = 0
      have hkill := RingQuot.mkAlgHom_rel k (s := annulusIONestRel orn k a)
        (Or.inr (Or.inr ⟨r, Submodule.subset_span hr, rfl, rfl⟩))
      exact hkill.trans (map_zero _))

end Kauffman

variable {E : Type*} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
variable {E' : Type*} {H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {𝓝' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] {ι : Type*}

namespace ArcMarkedSurface

open SkeinCube

variable {S : ArcMarkedSurface 𝓝 F}
  {S' : ArcMarkedSurface 𝓝' F'}
variable [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation
    (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))
variable [FiniteDimensional ℝ E'] [IsManifold 𝓝' ((⊤ : ℕ∞) : WithTop ℕ∞) F']
  [SecondCountableTopology F'] [Fact (Module.finrank ℝ E' = 2)]
  (o' : ManifoldOrientation
    (𝓝'.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1))

/-- `K'` arises from `K` by a positive move along the edge `a`. This means that some edge chart `T`
at `a` contains two ends `v₁ <_{o+} v₂` of `K`, the lower in state `+` and the higher in state `-`,
with no further end of `K` over `a` between them; inside `T` the tangle `K'` is the straight strand
got by joining these ends and pushing the result off `a`, and outside `T` the two tangles agree.
Reading the relation from `K'` to `K` gives the negative moves, and using another edge `b` in place
of `a` gives the moves along `b`.
See more: korinman-unicity-reduced-stated, p. 18, prose (proof of Lemma 5.9).
Catalogue: qt-def-positive-and-negative-move-along-a-boundary-arc. -/
def StatedTangle.IsPositiveMove (a : S.Edge) (K K' : S.StatedTangle) : Prop :=
  ∃ φ, S.IsEdgeChart o a φ ∧ K'.AgreeOff K (range φ) ∧
    (∀ x ∈ K.ends, x ∉ range φ → x.1 ∈ range (S.edge a) → 1 / 4 < |(x.2 : ℝ)|) ∧
    φ ⁻¹' K.ribbon = edgeRibbon (fun z => z.1 / 2) cutPath ∧
    φ ⁻¹' K'.ribbon = edgeRibbon (fun z => z.1 / 2) {z | z.2 = 0} ∧
    K.HasState (φ (edgeEnd false)) 1 ∧ K.HasState (φ (edgeEnd true)) (-1)

/-- `st` is the canonical lifted state on `T`, a cut of `K` along the glued edges `pr`. The
requirements are as follows.
* `T` is a cut of `K`, its ends over glued edges being matched, and it is in minimal position: no
  such cut of a tangle isotopic to `K` has fewer arcs.
* `st` is a cut state, which covers conditions (1) and (2).
* `st` has no bad arc, which is condition (3): no arc has as core a corner path
  `IsCornerCurve o b a` with state `-` at `v_a` and `+` at `v_b`, as in
  `StatedTangle.IsReducedBasic`.
* `st` is the greatest state with these properties, for the pointwise order with `- < +`.

Nothing here forces `f` to be the gluing map: statements assume `S.IsGluing` themselves, and
`IsTriangularReindex` includes it.
See more: korinman-unicity-reduced-stated, p. 17-18, prose.
Catalogue: qt-con-canonical-lifted-state-on-a-diagram-cut-along-a-glued-edge. -/
def Tangle.IsLiftedState (pr : ι → S.Edge × S.Edge) (f : C(F, F'))
    (T : S.Tangle) (K : S'.StatedTangle) (st : T.κ → Bool → ℤˣ) : Prop :=
  let core : T.κ → C(I, F) := fun j =>
    ⟨fun t => (T.arc j ((⟨1 / 2, by norm_num, by norm_num⟩ : I), t,
      (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1, by fun_prop⟩
  let NoBad : (T.κ → Bool → ℤˣ) → Prop := fun w => ∀ j (b a : S.Edge),
    (IsCornerCurve o b a (core j) → ¬(w j false = -1 ∧ w j true = 1)) ∧
      (IsCornerCurve o b a ((core j).comp ⟨σ, continuous_symm⟩) →
        ¬(w j true = -1 ∧ w j false = 1))
  f.prodMap (.id _) '' T.ribbon = K.ribbon ∧ T.IsMatchedCut pr f ∧
  (∀ (K₁ : S'.StatedTangle) (T₁ : S.Tangle),
    K.Isotopic K₁ → f.prodMap (.id _) '' T₁.ribbon = K₁.ribbon →
    T₁.IsMatchedCut pr f → Nat.card T.κ ≤ Nat.card T₁.κ) ∧
  T.IsCutState pr f K st ∧ NoBad st ∧
  ∀ w, T.IsCutState pr f K w → NoBad w → ∀ j e, (w j e : ℤ) ≤ st j e

/-- The relation `θ(A) = B` for the gluing `pr`; when `pr` is a single pair `(a, b)` it is
`θ_{a#b}`.

Lifting: the lifted cut `⟨T, st⟩` is Korinman's `(D', s')`, read in positive order on both glued
edges. In the literal cut the heights over `aᵢ` and over `bᵢ` coincide, so an order that is positive
on `aᵢ` is negative on `bᵢ`. For this reason `⟨T, st⟩` is first carried to `C` by a homeomorphism
that fixes each point of `F` and is increasing on each fibre, which leaves diagram and crossings
unchanged; `C` is positively ordered along the glued edges and keeps the old height order over all
other edges.

Moves: positive moves along the glued edges lead from `C` to `B`, and before each of them the
current tangle may be replaced by an isotopic one. No tangle isotopic to `B` admits a further
positive move along a glued edge; in isotopy invariant terms, states increase with height along the
glued edges.

Scope: `q` is not required to be the gluing map. The minimal cut of `IsLiftedState` is a cut of `A`
itself, so the relation can hold only if `A` is in minimal position with respect to the glued
curves. On isotopy classes any minimal representative computes `θ`: `θ([A]) = [B]` iff
`∃ A₁, A.Isotopic A₁ ∧ A₁.IsGluingReindex o pr q B`, which is Korinman's isotopy of `D` to a
diagram meeting `c` transversally and minimally.
See more: korinman-unicity-reduced-stated, Lemma 5.9.
Catalogue: qt-con-the-basis-reindexing-map-a-b-under-gluing-of-two-boundary-ar. -/
def StatedTangle.IsGluingReindex
    (pr : ι → S.Edge × S.Edge) (q : C(F, F'))
    (A : S'.StatedTangle) (B : S.StatedTangle) : Prop :=
  ∃ (T : S.Tangle) (st : T.κ → Bool → ℤˣ), T.IsLiftedState o pr q A st ∧
    ∃ (C : S.StatedTangle) (h : F × Icc (-1 : ℝ) 1 ≃ₜ F × Icc (-1 : ℝ) 1),
      (∀ x, (h x).1 = x.1) ∧
      (∀ x y, x.1 = y.1 → (x.2 : ℝ) < y.2 → ((h x).2 : ℝ) < (h y).2) ∧
      h '' T.ribbon = C.ribbon ∧
      (∀ x s, StatedTangle.HasState ⟨T, st⟩ x s ↔ C.HasState (h x) s) ∧
      (∀ x ∈ T.ends, ∀ y ∈ T.ends,
        (∃ c, (∀ i, c ≠ (pr i).1 ∧ c ≠ (pr i).2) ∧
          x.1 ∈ range (S.edge c) ∧ y.1 ∈ range (S.edge c)) →
        (x.2 : ℝ) < y.2 → ((h x).2 : ℝ) < (h y).2) ∧
      (∀ i (c : S.Edge) k u k' u', (c = (pr i).1 ∨ c = (pr i).2) →
        S.IsConsecutiveEndpoints o
          (fun l => ⟨fun t => (C.arc l ((⟨1 / 2, by norm_num, by norm_num⟩ : I), t,
            (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1, by fun_prop⟩)
          c k u k' u' →
        ((C.arc k ((⟨1 / 2, by norm_num, by norm_num⟩ : I), cond u 1 0,
            (⟨1 / 2, by norm_num, by norm_num⟩ : I))).2 : ℝ) <
          (C.arc k' ((⟨1 / 2, by norm_num, by norm_num⟩ : I), cond u' 1 0,
            (⟨1 / 2, by norm_num, by norm_num⟩ : I))).2) ∧
      Relation.ReflTransGen (fun X Y => ∃ X₁, X.Isotopic X₁ ∧
        ∃ i, X₁.IsPositiveMove o (pr i).1 Y ∨ X₁.IsPositiveMove o (pr i).2 Y) C B ∧
      ∀ i (X Y : S.StatedTangle), B.Isotopic X →
        ¬ X.IsPositiveMove o (pr i).1 Y ∧ ¬ X.IsPositiveMove o (pr i).2 Y

/-- The relation `θ_Δ(A) = B`. In it `S` is the disjoint union `⊔_f T_f` of the faces, with the
middle third of the side `e_{j+1}` of `T_f` as its edge `(f, j)`, and `q` glues `Σ'` from these
faces along the inner edges `pr`. The tangle `B` is the reindexing of `A` along all inner edges at
once, where an element of `∏_f D_{T_f}` is regarded as one of `D` of `⊔_f T_f`.

The minimal cut of `IsLiftedState` is a cut of `A` here too, as for `IsGluingReindex`, so the
relation can hold only if `A` itself is in minimal position with respect to the inner edges. On
isotopy classes any minimal representative computes `θ_Δ`: `θ_Δ([A]) = [B]` iff
`∃ A₁, A.Isotopic A₁ ∧ A₁.IsTriangularReindex o o' Face pr q B`, which is Korinman's isotopy of `D`
to a diagram meeting the inner edges transversally and minimally.
See more: korinman-unicity-reduced-stated, p. 19, prose.
Catalogue: qt-con-the-diagram-embedding-into-the-product-over-faces. -/
def StatedTangle.IsTriangularReindex
    (Face : Type) (pr : ι → S.Edge × S.Edge) (q : C(F, F'))
    (A : S'.StatedTangle) (B : S.StatedTangle) : Prop :=
  (∃ (h : F ≃ₜ Σ _ : Face, stdSimplex ℝ (Fin 3)) (sd : Face × Fin 3 ≃ S.Edge),
    ∀ f i t,
      h (S.edge (sd (f, i)) t) = ⟨f, CombinatorialTriangulation.sideMiddleThird i t⟩) ∧
  S.IsGluing pr S' o o' q ∧
  A.IsGluingReindex o pr q B

end ArcMarkedSurface
