import Canon.Topology.Knot.Isotopy

namespace ParametrizedLink

variable {n : ℕ}

/-- The renumbering of the components of `L` by a permutation `σ` of `Fin n`: the `i`-th
component of `L.permute σ` is the `σ i`-th component of `L`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, p. 21, after 1.2.5.
Catalogue: qt-def-equivalence-of-links-numbered-or-unnumbered-general. -/
def permute (L : ParametrizedLink n) (σ : Equiv.Perm (Fin n)) : ParametrizedLink n where
  toFun p := L.toFun (σ p.1, p.2)
  injective' p q h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (L.injective' h)
    exact Prod.ext (σ.injective h1) h2
  contDiff' i := L.contDiff' (σ i)
  deriv_ne_zero' i := L.deriv_ne_zero' (σ i)

/-- Isotopy of links with unnumbered components: `L` is isotopic (`ParametrizedLink.Isotopic`,
components numbered) to some renumbering `L'.permute σ` of `L'`. Not claimed: that it is an
equivalence relation.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, p. 21, after 1.2.5.
Catalogue: qt-def-equivalence-of-links-numbered-or-unnumbered-general. -/
def IsotopicUnnumbered (L L' : ParametrizedLink n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), L.Isotopic (L'.permute σ)

/-- `L'` is the componentwise reparametrization of `L` by diffeomorphisms `φ i` of the circle of
degrees `d i`: `L' (i, z) = L (i, φ i z)`. Each component keeps its number.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, p. 21, after 1.2.5;
§1.1, p. 18 (a paragraph without a number), printed for knots only; carried to links
componentwise by this module, not printed.
Catalogue: qt-def-equivalence-of-links-numbered-or-unnumbered-general. -/
def Reparam (d : Fin n → ℤˣ) (L L' : ParametrizedLink n) : Prop :=
  ∃ φ : Fin n → Circle → Circle, (∀ i, Circle.IsDiffeoOfDegree (d i) (φ i)) ∧
    ∀ i z, L'.toFun (i, z) = L.toFun (i, φ i z)

end ParametrizedLink

/-- An oriented link with `n` components: a class of parametrized links under
orientation-preserving reparametrization of each component; the class of `L` is `Quot.mk _ L`.
Components stay numbered. The source prints these classes for knots only (§1.1); the
componentwise extension to links is ours.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, p. 21, after 1.2.5;
§1.1, p. 18 (a paragraph without a number), printed for knots only; carried to links
componentwise by this module, not printed.
Catalogue: qt-def-equivalence-of-links-numbered-or-unnumbered-general. -/
def OrientedLink (n : ℕ) : Type := Quot (ParametrizedLink.Reparam (n := n) 1)

/-- An unoriented link with `n` components: a class of parametrized links under all
reparametrizations of each component, each of its own degree `±1`; the class of `L` is
`Quot.mk _ L`. Components stay numbered. The source prints these classes for knots only (§1.1);
the componentwise extension to links is ours.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, p. 21, after 1.2.5;
§1.1, p. 18 (a paragraph without a number), printed for knots only; carried to links
componentwise by this module, not printed.
Catalogue: qt-def-equivalence-of-links-numbered-or-unnumbered-general. -/
def UnorientedLink (n : ℕ) : Type :=
  Quot fun L L' : ParametrizedLink n => ∃ d, ParametrizedLink.Reparam d L L'

/-- Oriented links are isotopic if they are the classes of isotopic parametrized links, with
numbered components (`ParametrizedLink.Isotopic`). Not claimed: that it is an equivalence
relation; the unnumbered relation on classes is `OrientedLink.IsotopicUnnumbered`, below.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, p. 21, after 1.2.5;
Definition 1.2.2.
Catalogue: qt-def-equivalence-of-links-numbered-or-unnumbered-general. -/
def OrientedLink.Isotopic {n : ℕ} (K K' : OrientedLink n) : Prop :=
  ∃ L L', Quot.mk _ L = K ∧ Quot.mk _ L' = K' ∧ ParametrizedLink.Isotopic L L'

/-- Unoriented links are isotopic if they are the classes of isotopic parametrized links, with
numbered components (`ParametrizedLink.Isotopic`). Not claimed: that it is an equivalence
relation; the unnumbered relation on classes is `UnorientedLink.IsotopicUnnumbered`, below.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, p. 21, after 1.2.5;
Definition 1.2.2.
Catalogue: qt-def-equivalence-of-links-numbered-or-unnumbered-general. -/
def UnorientedLink.Isotopic {n : ℕ} (K K' : UnorientedLink n) : Prop :=
  ∃ L L', Quot.mk _ L = K ∧ Quot.mk _ L' = K' ∧ ParametrizedLink.Isotopic L L'

/-- Oriented links are isotopic with unnumbered components if they are the classes of parametrized
links isotopic with unnumbered components (`ParametrizedLink.IsotopicUnnumbered`: isotopic to some
renumbering `L'.permute σ`). Not claimed: that it is an equivalence relation.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, p. 21, after 1.2.5;
Definition 1.2.2.
Catalogue: qt-def-equivalence-of-links-numbered-or-unnumbered-general. -/
def OrientedLink.IsotopicUnnumbered {n : ℕ} (K K' : OrientedLink n) : Prop :=
  ∃ L L', Quot.mk _ L = K ∧ Quot.mk _ L' = K' ∧ ParametrizedLink.IsotopicUnnumbered L L'

/-- Unoriented links are isotopic with unnumbered components if they are the classes of
parametrized links isotopic with unnumbered components (`ParametrizedLink.IsotopicUnnumbered`:
isotopic to some renumbering `L'.permute σ`). Not claimed: that it is an equivalence relation.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, p. 21, after 1.2.5;
Definition 1.2.2.
Catalogue: qt-def-equivalence-of-links-numbered-or-unnumbered-general. -/
def UnorientedLink.IsotopicUnnumbered {n : ℕ} (K K' : UnorientedLink n) : Prop :=
  ∃ L L', Quot.mk _ L = K ∧ Quot.mk _ L' = K' ∧ ParametrizedLink.IsotopicUnnumbered L L'
