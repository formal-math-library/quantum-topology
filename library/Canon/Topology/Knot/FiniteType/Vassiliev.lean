import Canon.Topology.Knot.Diagram.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.BilinearForm.Properties

open Set
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A linear (long) chord diagram of degree `n`: `pair i` is the other endpoint of the chord at the
endpoint `i < 2n` (endpoints numbered along the line); `pair` fixes exactly the points `≥ 2n`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.7, unnumbered.
Catalogue: qt-def-chord-diagram-on-a-line-long-chord-diagram. -/
@[ext]
structure LinearChordDiagram where
  /-- The number of chords. -/
  degree : ℕ
  /-- The partner of each endpoint. -/
  pair : ℕ → ℕ
  pair_pair : ∀ i, pair (pair i) = i
  pair_eq_self : ∀ i, pair i = i ↔ 2 * degree ≤ i

namespace LinearChordDiagram

/-- The empty linear chord diagram (no chords).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.7, unnumbered.
Catalogue: qt-def-chord-diagram-on-a-line-long-chord-diagram. -/
def empty : LinearChordDiagram :=
  ⟨0, id, fun _ => rfl, fun i => by simp only [id_eq, mul_zero, zero_le]⟩

/-- Concatenation `D · E` of linear chord diagrams: the endpoints of `D` come first, then those of
`E`, shifted past them, along the orientation of the line. The two orders give different linear
chord diagrams in general; modulo 4T their classes agree over every commutative ring.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.7, unnumbered.
Catalogue: qt-def-chord-diagram-on-a-line-long-chord-diagram. -/
def concat (D E : LinearChordDiagram) : LinearChordDiagram where
  degree := D.degree + E.degree
  pair i := if i < 2 * D.degree then D.pair i else E.pair (i - 2 * D.degree) + 2 * D.degree
  pair_pair i := by
    have hD : ∀ j < 2 * D.degree, D.pair j < 2 * D.degree := fun j hj => by
      by_contra h
      have h1 := (D.pair_eq_self (D.pair j)).2 (by omega)
      rw [D.pair_pair] at h1
      exact absurd ((D.pair_eq_self j).1 h1.symm) (by omega)
    by_cases h : i < 2 * D.degree
    · simp only [h, ↓reduceIte, hD i h, D.pair_pair]
    · simp only [h, ↓reduceIte, add_lt_iff_neg_right, not_lt_zero, add_tsub_cancel_right,
        E.pair_pair]
      omega
  pair_eq_self i := by
    have := E.pair_eq_self (i - 2 * D.degree)
    by_cases h : i < 2 * D.degree
    · simp only [h, ↓reduceIte, D.pair_eq_self]; omega
    · simp only [h, ↓reduceIte]; omega

/-- The partner of an endpoint below `2n` lies below `2n`. -/
private theorem pair_lt_of_lt (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at h1
  exact absurd ((D.pair_eq_self i).1 h1.symm) (by omega)

/-- The linear chord diagrams form a monoid: the product is concatenation and the unit is the
diagram without chords. -/
instance : Monoid LinearChordDiagram where
  mul := concat
  one := empty
  mul_assoc D E F := by
    show (D.concat E).concat F = D.concat (E.concat F)
    ext i
    · exact Nat.add_assoc _ _ _
    · have hd := @pair_lt_of_lt D i
      have he := @pair_lt_of_lt E (i - 2 * D.degree)
      simp only [concat, ← Nat.sub_sub, Nat.mul_add]
      split_ifs <;> omega
  one_mul D := by
    show empty.concat D = D
    ext i <;> simp [concat, empty]
  mul_one D := by
    show D.concat empty = D
    ext i
    · simp [concat, empty]
    · simp only [concat]
      split_ifs with h
      · rfl
      · rw [(D.pair_eq_self i).2 (by omega)]
        simp only [empty, id]
        omega

/-- The product of linear chord diagrams is concatenation. -/
theorem mul_def (D E : LinearChordDiagram) : D * E = D.concat E := rfl

/-- The unit of the monoid of linear chord diagrams is the empty diagram. -/
theorem one_def : (1 : LinearChordDiagram) = empty := rfl

/-- `E` is `D` cut one endpoint later: endpoint `i` of `E` is endpoint `i + 1 mod 2n` of `D`. The
classes under this relation form the library's `ChordDiagram`. Two linear diagrams
lie in one class exactly when they have the same degree and one is the other renumbered by a
cyclic shift `i ↦ i + k mod 2n` (`VassilievRealizationAgreement.mk_eq_mk_iff`). The place in
Bar-Natan is Definition 1.5, p. 4.
See more: Bar-Natan, On the Vassiliev knot invariants, §2.2, unnumbered.
Catalogue: qt-def-realization-of-a-chord-diagram-by-a-singular-knot. -/
def IsCutShift (D E : LinearChordDiagram) : Prop :=
  E.degree = D.degree ∧ ∀ i < 2 * D.degree,
    E.pair i = (D.pair ((i + 1) % (2 * D.degree)) + (2 * D.degree - 1)) % (2 * D.degree)

/-- `D` has an isolated chord: a chord `{i, pair i}` crossed by no other chord.
See more: Bar-Natan, On the Vassiliev knot invariants, §4.3, equation (14).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Definition 4.4.2.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §6.
Catalogue: qt-def-space-of-chord-diagrams-modulo-one-and-four-term-relations. -/
def HasIsolatedChord (D : LinearChordDiagram) : Prop :=
  ∃ i, i < D.pair i ∧ ∀ k, i < k → k < D.pair i → i < D.pair k ∧ D.pair k < D.pair i

/-- A four-term quadruple: `D₁, D₂, D₃, D₄` have a chord `{a, b}`, `a < b`, and an endpoint `e`
just before `a`, just after `a`, just before `b`, just after `b`, and agree otherwise (`D₃` is `D₁`
with `e` moved from `a - 1` to `b - 1`). The relation is `D₂ - D₁ + D₄ - D₃ = 0`.
See more: Bar-Natan–Le–Thurston, Two applications of elementary knot theory, §2.2, unnumbered.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Definition 5.4.1.
See more: Bar-Natan, On the Vassiliev knot invariants, Definition 1.7.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.3, Definition.
See more: Chmutov–Duzhin, The Kontsevich integral, §2.1, unnumbered.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §1.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §3.3, p. 425.
Catalogue: qt-def-algebra-of-chord-diagrams-modulo-the-4t-relation. -/
def IsFourTerm (D₁ D₂ D₃ D₄ : LinearChordDiagram) : Prop :=
  D₂.degree = D₁.degree ∧ D₃.degree = D₁.degree ∧ D₄.degree = D₁.degree ∧
    ∃ a b, 0 < a ∧ a < b ∧ D₁.pair a = b ∧
      (∀ i, D₂.pair i = Equiv.swap (a - 1) a (D₁.pair (Equiv.swap (a - 1) a i))) ∧
      (∀ i, D₃.pair i = (fun j => if j = a - 1 then b - 1 else if a ≤ j ∧ j < b then j - 1 else j)
        (D₁.pair (if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i))) ∧
      ∀ i, D₄.pair i = Equiv.swap (b - 1) b (D₃.pair (Equiv.swap (b - 1) b i))

/-- The four-term relations among linear chord diagrams, in the monoid algebra of linear chord
diagrams, that is, the free module on them with concatenation as product: `D₂ + D₄ = D₁ + D₃` for
every four-term quadruple `(D₁, D₂, D₃, D₄)`. It has no other instances.

See more: cdm-vassiliev-book p.106
See more: bar-natan-vassiliev-invariants p.6
Convention: 4T is D₂ + D₄ = D₁ + D₃, the moved end before a, after a, before b, after b, on diagrams cut open at a point; no other relation: product and unit are the monoid's (concatenation, empty diagram); moving the cut and 1T are not imposed here but in the circle and reduced algebras. -/
inductive Rel (R : Type*) [CommSemiring R] :
    MonoidAlgebra R LinearChordDiagram → MonoidAlgebra R LinearChordDiagram → Prop
  /-- The four-term relation. -/
  | fourTerm {D₁ D₂ D₃ D₄ : LinearChordDiagram} : IsFourTerm D₁ D₂ D₃ D₄ →
      Rel R (.of R _ D₂ + .of R _ D₄) (.of R _ D₁ + .of R _ D₃)

/-- What is divided out on the circle: the four-term relations, and a linear diagram is identified
with the same diagram cut one endpoint later. -/
def circleRel (R : Type*) [CommSemiring R] (x y : MonoidAlgebra R LinearChordDiagram) : Prop :=
  Rel R x y ∨ ∃ D E, IsCutShift D E ∧ x = .of R _ D ∧ y = .of R _ E

/-- What is divided out in the reduced algebra: as on the circle, and a diagram with an isolated
chord is `0`. -/
def reducedRel (R : Type*) [CommSemiring R] (x y : MonoidAlgebra R LinearChordDiagram) : Prop :=
  circleRel R x y ∨ ∃ D, HasIsolatedChord D ∧ x = .of R _ D ∧ y = 0

namespace circleRel

variable {R : Type*} [CommSemiring R]

/-- The four-term relations hold on the circle. -/
theorem fourTerm {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄) :
    circleRel R (.of R _ D₂ + .of R _ D₄) (.of R _ D₁ + .of R _ D₃) :=
  .inl (.fourTerm h)

/-- Two cuts of one circle, one endpoint apart, are identified. -/
theorem rotate {D E : LinearChordDiagram} (h : IsCutShift D E) :
    circleRel R (.of R _ D) (.of R _ E) :=
  .inr ⟨D, E, h, rfl, rfl⟩

end circleRel

namespace reducedRel

variable {R : Type*} [CommSemiring R]

/-- The four-term relations hold in the reduced algebra. -/
theorem fourTerm {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄) :
    reducedRel R (.of R _ D₂ + .of R _ D₄) (.of R _ D₁ + .of R _ D₃) :=
  .inl (.fourTerm h)

/-- Two cuts of one circle are identified in the reduced algebra. -/
theorem rotate {D E : LinearChordDiagram} (h : IsCutShift D E) :
    reducedRel R (.of R _ D) (.of R _ E) :=
  .inl (.rotate h)

/-- A diagram with an isolated chord is zero in the reduced algebra. -/
theorem isolated {D : LinearChordDiagram} (h : D.HasIsolatedChord) :
    reducedRel R (.of R _ D) 0 :=
  .inr ⟨D, h, rfl, rfl⟩

end reducedRel

/-- In the monoid algebra the product of two diagrams is their concatenation. -/
theorem of_concat (R : Type*) [CommSemiring R] (D E : LinearChordDiagram) :
    MonoidAlgebra.of R _ (D.concat E) =
      MonoidAlgebra.of R _ D * MonoidAlgebra.of R LinearChordDiagram E :=
  map_mul (MonoidAlgebra.of R LinearChordDiagram) D E

/-- In the monoid algebra the empty diagram is the unit. -/
theorem of_empty (R : Type*) [CommSemiring R] :
    MonoidAlgebra.of R LinearChordDiagram empty = 1 :=
  map_one _

section Lift

variable (R : Type*) [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]

/-- The algebra map on the monoid algebra given by a function `w` on diagrams that takes the empty
diagram to `1` and concatenation to product. -/
noncomputable def liftMul (w : LinearChordDiagram → A) (he : w empty = 1)
    (hc : ∀ D E, w (D.concat E) = w D * w E) : MonoidAlgebra R LinearChordDiagram →ₐ[R] A :=
  MonoidAlgebra.lift R A LinearChordDiagram { toFun := w, map_one' := he, map_mul' := hc }

/-- `liftMul R w` takes the value `w D` on a diagram `D`. -/
@[simp]
theorem liftMul_of (w : LinearChordDiagram → A) (he : w empty = 1)
    (hc : ∀ D E, w (D.concat E) = w D * w E) (D : LinearChordDiagram) :
    liftMul R w he hc (MonoidAlgebra.of R _ D) = w D :=
  MonoidAlgebra.lift_of _ _

variable {R} (f : MonoidAlgebra R LinearChordDiagram →ₐ[R] A)
  {x y : MonoidAlgebra R LinearChordDiagram}

/-- An algebra map respects the four-term relations if it does so on every quadruple. -/
theorem Rel.map_eq (h4 : ∀ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ →
      f (.of R _ D₂) + f (.of R _ D₄) = f (.of R _ D₁) + f (.of R _ D₃))
    (h : Rel R x y) : f x = f y := by
  obtain ⟨h⟩ := h
  rw [map_add, map_add, h4 _ _ _ _ h]

/-- An algebra map respects the relations of the circle if it respects the four-term relations and
does not change when the cut is moved. -/
theorem circleRel.map_eq (h4 : ∀ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ →
      f (.of R _ D₂) + f (.of R _ D₄) = f (.of R _ D₁) + f (.of R _ D₃))
    (hr : ∀ D E, IsCutShift D E → f (.of R _ D) = f (.of R _ E))
    (h : circleRel R x y) : f x = f y := by
  rcases h with h | ⟨D, E, h, rfl, rfl⟩
  exacts [h.map_eq f h4, hr D E h]

/-- An algebra map respects the relations of the reduced algebra if moreover it kills the diagrams
with an isolated chord. -/
theorem reducedRel.map_eq (h4 : ∀ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ →
      f (.of R _ D₂) + f (.of R _ D₄) = f (.of R _ D₁) + f (.of R _ D₃))
    (hr : ∀ D E, IsCutShift D E → f (.of R _ D) = f (.of R _ E))
    (h1 : ∀ D, HasIsolatedChord D → f (.of R _ D) = 0)
    (h : reducedRel R x y) : f x = f y := by
  rcases h with h | ⟨D, h, rfl, rfl⟩
  exacts [h.map_eq f h4 hr, (h1 D h).trans (map_zero f).symm]

end Lift

end LinearChordDiagram

/-- A chord diagram on the oriented circle: a linear chord diagram up to where the circle is cut.
The place in Bar-Natan is Definition 1.5, p. 4.
Two cuts give the same class exactly when one is the other renumbered by a cyclic shift of
the endpoints (`VassilievRealizationAgreement.mk_eq_mk_iff`).
See more: Chmutov–Duzhin–Mostovoy, §3.4, Definition, p. 80.
Catalogue: qt-def-chord-diagram. -/
def ChordDiagram : Type := Quot LinearChordDiagram.IsCutShift

/-- The chord diagram obtained by closing a linear one; every chord diagram is so obtained.
The place is Chmutov–Duzhin §2.1, p. 2.
See more: Chmutov–Duzhin–Mostovoy, §3.4, Definition, p. 80.
Catalogue: qt-def-chord-diagram. -/
def ChordDiagram.mk (D : LinearChordDiagram) : ChordDiagram := Quot.mk _ D

/-- The degree (number of chords) of a chord diagram; it gives the grading of chord diagrams by
the number of chords in Bar-Natan's Definition 1.5, p. 4.
It renders the printed order n (or degree n) of CDM p. 80;
See more: Chmutov–Duzhin–Mostovoy, §3.4, Definition, p. 80.
Catalogue: qt-def-chord-diagram. -/
def ChordDiagram.degree : ChordDiagram → ℕ := Quot.lift (·.degree) fun _ _ h => h.1.symm

/-- `K : S¹ → ℝ³` realizes `C` (is an embedding `K_C`): a smooth immersion identifying exactly the
two endpoints of each chord, for some cut `D` of `C` with endpoints `e^{iθ_0}, …` in
counterclockwise order, the branches at each double point transversal.
The identification clause is symmetric in `z` and `w`, since `pair` is an involution that maps
endpoints below `2n` to endpoints below `2n`.
See more: Bar-Natan, On the Vassiliev knot invariants, §2.2, unnumbered.
Catalogue: qt-def-realization-of-a-chord-diagram-by-a-singular-knot. -/
def ChordDiagram.IsRealizedBy (C : ChordDiagram) (K : Circle → ℝ³) : Prop :=
  ContDiff ℝ ∞ (fun t => K (Circle.exp t)) ∧ (∀ t, deriv (fun t => K (Circle.exp t)) t ≠ 0) ∧
    ∃ (D : LinearChordDiagram) (θ : ℕ → ℝ), ChordDiagram.mk D = C ∧
      StrictMonoOn θ (Iio (2 * D.degree)) ∧ (∀ i < 2 * D.degree, θ i < θ 0 + 2 * Real.pi) ∧
      (∀ z w, K z = K w ↔ z = w ∨
        ∃ i < 2 * D.degree, z = Circle.exp (θ i) ∧ w = Circle.exp (θ (D.pair i))) ∧
      ∀ i < 2 * D.degree, LinearIndependent ℝ ![deriv (fun t => K (Circle.exp t)) (θ i),
        deriv (fun t => K (Circle.exp t)) (θ (D.pair i))]

/-- The algebra `A(○)` of chord diagrams on the circle modulo the four-term relations, over a
commutative ring, with connected sum as product. It is the quotient of the free module on linear
diagrams by the four-term relations and by the identification of the cuts of one circle; the
product is concatenation. Its underlying module is the free module on the chord diagrams on the
circle modulo the four-term combinations alone (`exists_linearEquiv_circle`).
See more: Bar-Natan, On the Vassiliev knot invariants, Definition 1.7.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.3, Definition.
Catalogue: qt-def-algebra-of-chord-diagrams-modulo-the-4t-relation.

See more: cdm-vassiliev-book p.106
See more: bar-natan-vassiliev-invariants p.6
Convention: the sum over all numbers of chords of the spaces modulo 4T, with the connected sum of §4.4.3 as product, presented on diagrams cut open, two cuts of one circle identified; over any commutative ring; the underlying space is that modulo 4T alone (exists_linearEquiv_circle). -/
abbrev ChordDiagramAlgebra (R : Type*) [CommRing R] : Type _ :=
  RingQuot (LinearChordDiagram.circleRel R)

/-- The algebra `A(↑)` of linear chord diagrams modulo 4T, the product being concatenation: the
monoid algebra of linear chord diagrams modulo the four-term relations. Chmutov–Duzhin–Mostovoy
(§4.7, p. 116) name the spaces of each degree; here these are
`LinearChordDiagramAlgebra.degreePart`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.7, unnumbered.
Catalogue: qt-def-chord-diagram-on-a-line-long-chord-diagram.

See more: cdm-vassiliev-book p.116
See more: cdm-vassiliev-book p.115
See more: cdm-vassiliev-book p.116
Convention: all degrees together, with concatenation as product, over any commutative semiring; D₁, D₂, D₃, D₄ have the moved end before a, after a, before b, after b, so D₂ + D₄ = D₁ + D₃ is D1 − D2 = D3 − D4 of the entry, whose D3 is after b and D4 before b. -/
abbrev LinearChordDiagramAlgebra (R : Type*) [CommSemiring R] : Type _ :=
  RingQuot (LinearChordDiagram.Rel R)

/-- The degree-`n` piece `(𝒜^fr_n)^long` of `A(↑)`: the `R`-span of the classes of the linear chord
diagrams with `n` chords.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.7, p. 116.
Catalogue: qt-def-chord-diagram-on-a-line-long-chord-diagram. -/
noncomputable def LinearChordDiagramAlgebra.degreePart (R : Type*) [CommSemiring R] (n : ℕ) :
    Submodule R (LinearChordDiagramAlgebra R) :=
  Submodule.span R {x | ∃ D : LinearChordDiagram, D.degree = n ∧
    x = RingQuot.mkAlgHom R (LinearChordDiagram.Rel R) (.of R _ D)}

/-- The reduced algebra `Aʳ` over a commutative ring `R`: chord diagrams on the circle modulo the
1T and 4T relations, that is, the algebra of chord diagrams in which every diagram with an
isolated chord is `0`. It is presented from linear chord diagrams cut from the circle, with the
connected sum as product; it is not completed for the degree.
See more: Bar-Natan, On the Vassiliev knot invariants, §4.3, equation (14).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Definition 4.4.2.
See more: Le–Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links, §6.
Catalogue: qt-def-space-of-chord-diagrams-modulo-one-and-four-term-relations. -/
abbrev ReducedChordDiagramAlgebra (R : Type*) [CommRing R] : Type _ :=
  RingQuot (LinearChordDiagram.reducedRel R)

/-- The `F`-valued weight systems of degree `m`: functions on chord diagrams supported in degree
`m`, vanishing on diagrams with an isolated chord (1T) and satisfying 4T.
Another carrier than the first source (Bar-Natan, Definition 1.6), where the function is
defined on the chord diagrams with `m` chords only;
here it is a function on all chord diagrams that vanishes off degree `m`, and `F` is any
commutative ring. The 4T clause is
`W (mk D₂) + W (mk D₄) = W (mk D₁) + W (mk D₃)` for `IsFourTerm D₁ D₂ D₃ D₄`.
This is CDM's 4T relation (p. 98) on the four positions of a moving endpoint.
With S = D₂, E = D₁, W = D₄, N = D₃ for Bar-Natan's S, E, W, N, the clause reads
`W(S) - W(E) = -W(W) + W(N)` (`VassilievFourTermDictionary.fourTerm_iff_printed`); the letters
are matched by this sign pattern, not against the picture of figure 1.
This is the unframed weight system (1T is imposed), as in CDM. Restriction to degree `m` and
extension by zero identify it with functions on the degree-`m` chord diagrams satisfying 1T and
4T (`VassilievAgreement.weightSystemEquivPrinted`).
See more: Bar-Natan, On the Vassiliev knot invariants, Definition 1.6.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Definition 4.1.3.
Catalogue: qt-def-weight-system. -/
def weightSystem (F : Type*) [CommRing F] (m : ℕ) : Submodule F (ChordDiagram → F) where
  carrier := {W | (∀ C, C.degree ≠ m → W C = 0) ∧
    (∀ D : LinearChordDiagram, D.HasIsolatedChord → W (.mk D) = 0) ∧
    ∀ D₁ D₂ D₃ D₄, LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄ →
      W (.mk D₂) + W (.mk D₄) = W (.mk D₁) + W (.mk D₃)}
  add_mem' {W V} hW hV := ⟨fun C hC => by simp only [Pi.add_apply, hW.1 C hC, hV.1 C hC, add_zero],
    fun D hD => by simp only [Pi.add_apply, hW.2.1 D hD, hV.2.1 D hD, add_zero],
    fun _ _ _ _ h => by
      simp only [Pi.add_apply]; linear_combination hW.2.2 _ _ _ _ h + hV.2.2 _ _ _ _ h⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ _ => by simp only [Pi.zero_apply, add_zero]⟩
  smul_mem' c W hW := ⟨fun C hC => by simp only [Pi.smul_apply, hW.1 C hC, smul_eq_mul, mul_zero],
    fun D hD => by simp only [Pi.smul_apply, hW.2.1 D hD, smul_eq_mul, mul_zero],
    fun _ _ _ _ h => by
      simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hW.2.2 _ _ _ _ h⟩

/-- The weight `φ_𝔤(D) ∈ U(𝔤)` of a chord diagram with a base point, for a metrized Lie algebra
`𝔤`: a Lie algebra with a symmetric, invariant, nondegenerate form `B` and a finite basis `b`.
The base point cuts the circle into a line, so `D` is a linear chord diagram. Each chord gets an
index `i`; its earlier endpoint carries `b i` and its later endpoint the `B`-dual basis vector
`bⁱ`; the `2n` letters are multiplied in `U(𝔤)` in the order of the line, and the products are
summed over all assignments of indices to the chords.
Wider than the source in the ground field only: any field, where the source has `ℝ` or `ℂ`.
Finite dimension is carried by the finite basis; symmetry and invariance of `B` are carried as
hypotheses.
See more: Chmutov–Duzhin–Mostovoy §6.1.1, pp. 169–170; the source is over ℝ or ℂ.
Catalogue: qt-con-weight-system. -/
noncomputable def LinearChordDiagram.lieWeight {K L ι : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [Fintype ι] [DecidableEq ι] (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (_hBs : B.IsSymm) (_hBi : B.lieInvariant L) (b : Module.Basis ι K L)
    (D : LinearChordDiagram) : UniversalEnvelopingAlgebra K L :=
  ∑ f ∈ Finset.univ.filter fun f : Fin (2 * D.degree) → ι =>
      ∀ p q : Fin (2 * D.degree), (q : ℕ) = D.pair p → f q = f p,
    (List.ofFn fun p : Fin (2 * D.degree) => UniversalEnvelopingAlgebra.ι K
      (if (p : ℕ) < D.pair p then b (f p) else B.dualBasis hB b (f p))).prod

