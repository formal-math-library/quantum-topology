import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Canon.Topology.Knot.Polynomial.Jones

noncomputable section

open Set LaurentPolynomial unitInterval Real
open scoped Manifold

namespace FramedLink

/-- The framing annuli of the framed link `L ⊂ ℝ³` are the blackboard bands of the plane diagram
`D`: there is a bijection `e` of the components of `L` with those of `D` such that, for every
parameter `t`,
* the core of the component `k` at angle `2πt` is the point `D.toFun (e k) t` of the link of `D`
  (`((x, y), z)` read as `(x, y, z)`, the height `z` as the third coordinate of `ℝ³`, seen from
  `z = +∞` as in the pictures of `Kauffman.crossingRibbon`);
* every point of the fibre of the framing annulus of `k` at angle `2πt` lies on the horizontal
  line through that point in the direction `(-v₂, v₁)` normal to the velocity `v` of the
  projected component (`Khovanov.PlaneDiagram.velocity`, never zero), at the same height.
The fibre is an arc through the core point inside that line, so the band projects to a band in
the plane of the diagram about the projected component: the blackboard framing. Its width is not
fixed: a band that lies in the plane about the projection contains a thin one and has its
framing.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: none. -/
def IsBlackboardRibbon (L : FramedLink (ℝ × ℝ × ℝ)) (D : Khovanov.PlaneDiagram) : Prop :=
  ∃ e : L.ι ≃ Fin D.n, ∀ (k : L.ι) (t : ℝ),
    L.core k (Circle.exp (2 * π * t)) =
        ((D.toFun (e k) t).1.1, (D.toFun (e k) t).1.2, (D.toFun (e k) t).2) ∧
      ∀ s : I, ∃ μ : ℝ, L.ribbonMap (k, Circle.exp (2 * π * t), s) =
        ((D.toFun (e k) t).1.1 - μ * (D.velocity (e k) t).2,
          (D.toFun (e k) t).1.2 + μ * (D.velocity (e k) t).1, (D.toFun (e k) t).2)

/-- `D` is a diagram of the framed link `L` with the blackboard framing: `L` is isotopic
(`FramedLink.Isotopic`, an ambient isotopy of `ℝ³` carrying ribbons onto ribbons) to a framed link
whose framing annuli are the blackboard bands of `D` (`FramedLink.IsBlackboardRibbon`).
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
Catalogue: none. -/
def IsBlackboardLinkOf (L : FramedLink (ℝ × ℝ × ℝ)) (D : Khovanov.PlaneDiagram) : Prop :=
  ∃ L' : FramedLink (ℝ × ℝ × ℝ), L.Isotopic L' ∧ L'.IsBlackboardRibbon D

/-- `c` is a bracket value of the framed link `L ⊂ ℝ³`: some diagram `D` of `L` with the blackboard
framing (`FramedLink.IsBlackboardLinkOf`) has Kauffman bracket `⟨D⟩ = c`, the state sum of the
printed recursive relations (`Khovanov.PlaneDiagram.kauffmanBracket`, `⟨∅⟩ = 1`,
`⟨○⟩ = -A² - A⁻²`).
The circle count of a state in that sum (`Khovanov.PlaneDiagram.numCircles`) is the number of
components of a resolution of the state chosen by `Classical.epsilon` (junk where the state has
no resolution).
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
Catalogue: none. -/
def IsBracketValue (L : FramedLink (ℝ × ℝ × ℝ)) (c : ℤ[T;T⁻¹]) : Prop :=
  ∃ D : Khovanov.PlaneDiagram, L.IsBlackboardLinkOf D ∧ D.kauffmanBracket = c

end FramedLink

namespace Kauffman

/-- Expected true: a framing annulus lies in the interior of
its thickening, hence is locally flat and tame (Bing, Moise), hence isotopic to a smooth band with
a generic projection, which is a blackboard band after an isotopy. Not proved in this library and
used nowhere as a hypothesis of a definition.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
Catalogue: none. -/
def BracketValueExists : Prop :=
  ∀ L : FramedLink (ℝ × ℝ × ℝ), ∃ c : ℤ[T;T⁻¹], L.IsBracketValue c

/-- This is Kauffman's theorem: two blackboard diagrams of isotopic framed links differ by moves II,
III and pairs of opposite curls, under which `⟨·⟩` is unchanged. Not proved in this library and
used nowhere as a hypothesis of a definition.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
Catalogue: none. -/
def BracketValueUnique : Prop :=
  ∀ (L : FramedLink (ℝ × ℝ × ℝ)) (c c' : ℤ[T;T⁻¹]),
    L.IsBracketValue c → L.IsBracketValue c' → c = c'

/-- Through the skein relations of
`Kauffman.skeinRelations` read on blackboard diagrams; which smoothing of the crossing of the
pictures carries `A` on both sides is not proved here: were the two conventions
mirror images, the statement would be false. No orientation `o` with that chart is built in
this file. Proved at the empty link
(`Kauffman.bracket_eq_of_isBracketValue_empty`); not proved in general.
See more: Detcherry, Kalfagianni, Sikora, Kauffman bracket skein modules of small 3-manifolds,
p. 9, pdf p. 9 (the bracket of a framed link in S³; the statement here is in `ℝ³`).
Catalogue: none. -/
def BracketValueAgrees : Prop :=
  ∀ o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ),
    euclideanChart ∈ SkeinCube.orientedCharts o →
    Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ)))) →
    ∀ (L : FramedLink (ℝ × ℝ × ℝ)) (c : ℤ[T;T⁻¹]), L.IsBracketValue c →
      bracket o (skeinClass _ o L) = c

/-- When `c ↦ c · [∅]` is bijective, the skein-module bracket of the empty link is `1`: the
normalisation `⟨∅⟩ = 1` of the print, on the side of `Kauffman.bracket`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
Catalogue: qt-def-kauffman-bracket-polynomial. -/
theorem bracket_skeinClass_empty (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ))))) :
    bracket o (skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ))) = 1 := by
  have h1 : LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ))) 1 =
      skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ)) := by
    simp only [LinearMap.toSpanSingleton_apply, one_smul]
  have h2 := (LinearEquiv.ofBijective _ h).symm_apply_apply 1
  rw [LinearEquiv.ofBijective_apply, h1] at h2
  rw [bracket, dif_pos h]
  exact h2

end Kauffman

namespace Khovanov.PlaneDiagram

/-- A diagram with no component has no crossing, its only resolution is empty, and its Kauffman
bracket is `1`: the clause `⟨the empty diagram ∅⟩ = 1` of the print, for every such diagram.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
Catalogue: qt-def-kauffman-bracket-polynomial. -/
theorem kauffmanBracket_of_isEmpty (D : PlaneDiagram) (hD : IsEmpty (Fin D.n)) :
    D.kauffmanBracket = 1 := by
  have hcr : D.crossings = ∅ :=
    eq_empty_iff_forall_notMem.2 fun _ ⟨i, _⟩ => isEmptyElim i
  have him : D.image = ∅ :=
    eq_empty_iff_forall_notMem.2 fun _ hx => by
      obtain ⟨i, -⟩ := mem_iUnion.1 hx
      exact isEmptyElim i
  have hF : D.crossingFinset = ∅ :=
    Finset.eq_empty_of_forall_notMem fun x hx => by
      have hx' : x ∈ D.crossings := (Set.Finite.mem_toFinset (s := D.crossings) D.finite).1 hx
      rw [hcr] at hx'
      exact hx'
  have hres : ∀ C, D.IsResolution ∅ C → C = ∅ := by
    rintro C ⟨-, K, -, hC, -⟩
    simpa only [hcr, mem_empty_iff_false, iUnion_of_empty, iUnion_empty, sdiff_empty, him]
      using hC
  have hex : D.IsResolution ∅ ∅ :=
    ⟨by simp only [Finset.coe_empty, empty_subset], fun _ => ∅,
      by rw [hcr]; exact pairwiseDisjoint_empty,
      by rw [him],
      fun x hx => by rw [hcr] at hx; exact hx.elim⟩
  have hn : D.numCircles ∅ = 0 := by
    rw [numCircles, hres _ (Classical.epsilon_spec (p := D.IsResolution ∅) ⟨∅, hex⟩)]
    have : IsEmpty (ConnectedComponents (∅ : Set (ℝ × ℝ))) :=
      ⟨fun c => by
        obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c
        exact x.2⟩
    simp only [CurveDiagram.ncomp, Nat.card_of_isEmpty]
  rw [kauffmanBracket, hF]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Nat.cast_zero,
    mul_zero, sub_zero, T_zero, hn, pow_zero, mul_one]

end Khovanov.PlaneDiagram

namespace FramedLink

/-- The empty framed link has exactly one bracket value, `1`: its diagrams are the diagrams with
no component (an isotopy carries the empty ribbon to the empty ribbon), each with bracket `1`.
Existence and uniqueness of the bracket value, proved at the empty link.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
Catalogue: qt-def-kauffman-bracket-polynomial. -/
theorem isBracketValue_empty_iff (c : ℤ[T;T⁻¹]) :
    (FramedLink.empty (ℝ × ℝ × ℝ)).IsBracketValue c ↔ c = 1 := by
  constructor
  · rintro ⟨D, ⟨L', ⟨φ, -, hφ⟩, e, -⟩, rfl⟩
    have h0 : (FramedLink.empty (ℝ × ℝ × ℝ)).ribbon = ∅ :=
      eq_empty_iff_forall_notMem.2 fun _ ⟨k, _⟩ => Empty.elim k
    rw [h0, image_empty] at hφ
    have hL' : IsEmpty L'.ι :=
      ⟨fun k => (eq_empty_iff_forall_notMem.1 hφ.symm) (L'.ribbonMap (k, 1, 0)) ⟨k, 1, 0, rfl⟩⟩
    exact D.kauffmanBracket_of_isEmpty e.symm.isEmpty
  · rintro rfl
    let D₀ : Khovanov.PlaneDiagram :=
      { n := 0
        toFun := fun i => i.elim0
        smooth := fun i => i.elim0
        periodic := fun i => i.elim0
        eq := fun i => i.elim0
        deriv_ne_zero := fun i => i.elim0
        no_triple := fun i => i.elim0
        transverse := fun i => i.elim0
        finite := Set.finite_empty.subset fun _ ⟨i, _⟩ => i.elim0 }
    refine ⟨D₀, ⟨FramedLink.empty _, ⟨ContinuousMap.id _,
      ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩, image_id _⟩,
      ⟨{ toFun := fun k => Empty.elim k
         invFun := fun i => i.elim0
         left_inv := fun k => Empty.elim k
         right_inv := fun i => i.elim0 }, fun k => Empty.elim k⟩⟩,
      D₀.kauffmanBracket_of_isEmpty (inferInstanceAs (IsEmpty (Fin 0)))⟩

end FramedLink

namespace Kauffman

/-- The bridge at the empty link: when `c ↦ c · [∅]` is bijective, every bracket value of the
empty link is the skein-module bracket `Kauffman.bracket o [∅]`; both are `1`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
Catalogue: qt-def-kauffman-bracket-polynomial. -/
theorem bracket_eq_of_isBracketValue_empty
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ)))))
    {c : ℤ[T;T⁻¹]} (hc : (FramedLink.empty (ℝ × ℝ × ℝ)).IsBracketValue c) :
    bracket o (skeinClass _ o (FramedLink.empty (ℝ × ℝ × ℝ))) = c := by
  rw [bracket_skeinClass_empty o h, (FramedLink.isBracketValue_empty_iff c).1 hc]

end Kauffman
