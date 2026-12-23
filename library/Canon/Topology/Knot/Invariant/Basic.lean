import Canon.Topology.Knot.Diagram.Basic
import Canon.Topology.Knot.Polynomial.Jones
import Canon.Topology.Knot.Tangle.Basic
import Canon.Topology.Knot.Invariant.Basic.BridgeNumber
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Data.ZMod.Basic

open Set Filter Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- A knot invariant with values in `S`: a function of parametrized knots taking equal values on
knots of the same knot type, i.e. a map `𝒦 → S` (`KnotInvariant.lift`).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1 (unnumbered).
Catalogue: qt-def-knot-invariant. -/
def KnotInvariant (S : Type*) : Type _ :=
  {f : ParametrizedKnot → S // ∀ k k', KnotType.mk k = KnotType.mk k' → f k = f k'}




/-- A link type: an isotopy class of links with `n` components, up to `ParametrizedLink.Isotopic`
(see there), an equivalence relation; classes agree exactly
when the links are isotopic (`LinkType.mk_eq_mk_iff_isotopic`, Widening/Agreement.lean).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1 (unnumbered).
Catalogue: qt-def-knot-invariant. -/
def LinkType (n : ℕ) : Type := Quot (ParametrizedLink.Isotopic (n := n))

/-- The link type of a parametrized link.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1 (unnumbered).
Catalogue: qt-def-knot-invariant. -/
def LinkType.mk (L : ParametrizedLink n) : LinkType n := Quot.mk _ L




/-- The link with every component reversed, `(i, z) ↦ L (i, z⁻¹)`.
See more: Lee, An endomorphism of the Khovanov invariant, §1 (unnumbered convention).
Catalogue: qt-def-relative-orientation-convention. -/
noncomputable def ParametrizedLink.reverse (L : ParametrizedLink n) : ParametrizedLink n where
  toFun p := L.toFun (p.1, p.2⁻¹)
  injective' p q h := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (L.injective' h)
    exact Prod.ext h₁ (inv_injective h₂)
  contDiff' i := by
    simp only [← Circle.exp_neg]
    exact (L.contDiff' i).comp contDiff_neg
  deriv_ne_zero' i t := by
    simp only [← Circle.exp_neg, deriv_comp_neg (f := fun t => L.toFun (i, Circle.exp t))]
    exact neg_ne_zero.2 (L.deriv_ne_zero' i _)

/-- A relatively oriented link: a link up to isotopy and simultaneous reversal of all components.
See more: Lee, An endomorphism of the Khovanov invariant, §1 (unnumbered convention).
Catalogue: qt-def-relative-orientation-convention. -/
def RelativelyOrientedLink (n : ℕ) : Type :=
  Quot fun L L' : ParametrizedLink n => L.Isotopic L' ∨ L' = L.reverse

/-- The relatively oriented link of a parametrized link.
See more: Lee, An endomorphism of the Khovanov invariant, §1 (unnumbered convention).
Catalogue: qt-def-relative-orientation-convention. -/
def RelativelyOrientedLink.mk (L : ParametrizedLink n) : RelativelyOrientedLink n := Quot.mk _ L

/-- The components of `L` in `S` lie in the open ball `B(c, r)`, the others outside its closure.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Exercises, Problem 4.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.5 (unnumbered).
Catalogue: qt-def-split-link. -/
def ParametrizedLink.IsSeparated (L : ParametrizedLink n) (S : Set (Fin n)) (c : ℝ³) (r : ℝ) :
    Prop :=
  (∀ i ∈ S, ∀ z, L.toFun (i, z) ∈ Metric.ball c r) ∧
    ∀ i ∉ S, ∀ z, L.toFun (i, z) ∉ Metric.closedBall c r




















/-- The skeleton of an `n`-component link: `n` circles, no arcs, no boundary points.
The printed notion of an `n`-component link as a tangle is the carrier
`Tangle (TangleSkeleton.ofLink n)`; this declaration is only its skeleton.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.3 (unnumbered).
Catalogue: qt-def-a-link-as-a-special-case-of-a-tangle. -/
def TangleSkeleton.ofLink (n : ℕ) : TangleSkeleton where
  circles := n
  arcs := 0
  top := 0
  bottom := 0
  ends := Equiv.equivOfIsEmpty _ _

/-- The link of a tangle with skeleton `n` circles, the box disregarded.
Only links lying in the tangle's box arise. Not proved here: every link type is LinkType.mk
of some T.toParametrizedLink; equivalent tangles give isotopic links.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.3 (unnumbered).
Catalogue: qt-def-a-link-as-a-special-case-of-a-tangle. -/
def Tangle.toParametrizedLink (T : Tangle (TangleSkeleton.ofLink n)) : ParametrizedLink n where
  toFun p := T.circ p.1 p.2
  injective' p q h := Sum.inl_injective (@T.injective (.inl p) (.inl q) h)
  contDiff' := T.circ_contDiff
  deriv_ne_zero' := T.circ_deriv_ne_zero

/-- A rational (2-bridge) knot: a knot of bridge number `2`; the unknot is not rational.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Exercises, Problem 1.
Catalogue: qt-def-rational-knot. -/
def KnotType.IsRational (K : KnotType) : Prop := K.bridgeNumber = 2

/-- `D` has Gauss code `w` with the crossings labelled in `neg` negative: the double point
parameters are `e^{i t_k}`, `0 ≤ t_0 < ⋯ < 2π`; `t_k`, `t_l` have one image iff their labels
agree; `e^{i t_k}` is over iff `(w k).2`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §6.1 (unnumbered), Figure 2.
Catalogue: qt-def-twist-knot. -/
def KnotDiagram.HasGaussCode (D : KnotDiagram) (w : List (ℕ × Bool)) (neg : Set ℕ) : Prop :=
  ∃ t : Fin w.length → ℝ, StrictMono t ∧ (∀ k, t k ∈ Ico 0 (2 * Real.pi)) ∧
    (∀ z, D.IsDoublePoint z ↔ ∃ k, Circle.exp (t k) = z) ∧
    (∀ k l, D.toFun (Circle.exp (t k)) = D.toFun (Circle.exp (t l)) ↔
      (w.get k).1 = (w.get l).1) ∧ (∀ k, Circle.exp (t k) ∈ D.over ↔ (w.get k).2 = true) ∧
    ∀ k, (w.get k).2 = true → (w.get k).1 ∈ neg → D.HasCrossingSign (Circle.exp (t k)) (-1)

/-- The Gauss code of `K_p`: a twisted band, its long edges through the twist crossings
`1, …, 2|p|` in opposite orders, its ends clasped at `0`, `2|p| + 1`; for `p < 0` it alternates.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §6.1 (unnumbered), Figure 2.
Catalogue: qt-def-twist-knot. -/
def twistKnotGaussCode (p : ℤ) : List (ℕ × Bool) :=
  let m := 2 * p.natAbs
  let a : ℕ → Bool := fun i => decide (p < 0) == (i % 2 == 1)
  (List.range' 1 m).map (fun i => (i, a i)) ++ [(0, true), (m + 1, false)] ++
    ((List.range' 1 m).reverse.map fun i => (i, !a i)) ++ [(m + 1, true), (0, false)]

/-- The logarithmic Mahler measure of a Laurent polynomial `f`: that of `T^N f ∈ ℂ[X]`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1.2 (unnumbered).
Catalogue: qt-def-mahler-measure. -/
noncomputable def LaurentPolynomial.logMahlerMeasure (f : LaurentPolynomial ℂ) : ℝ :=
  (Classical.choose (Classical.choose_spec f.exists_T_pow)).logMahlerMeasure
