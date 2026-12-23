/-
Tests for knot types, the connected sum of knot types, prime knots and the algebra of knots.
-/
import Canon.Topology.Knot.ConnectedSum
import Canon.Knot.ConnectedSum.Sanity
import Canon.Knot.Seifert.Sanity
import Canon.Topology.Knot.Concordance.Basic.Sanity
import Canon.Lemmas.Knot.CircleMapAmbient
import Canon.Lemmas.Knot.IsotopyClassMember
import Canon.Lemmas.Knot.KnotMonoid
import Canon.Lemmas.Knot.KnotTypeSum
import Canon.Lemmas.Knot.PlaneDiagramKnotType
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.TrefoilChiral
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for knot types, connected sums, prime knots and the algebra of knots

* Knot types: two parametrized knots have the same type exactly when they are isotopic, or
  ambient isotopic; reparametrizations of degree one do not change the type; the types are also
  the isotopy classes of the knots given as periodic curves; the trefoil is not trivial and is
  not of the type of its mirror image; the knots of a type, read off the class, are those that
  have the type.
* Knot types and the classes of knot diagrams `Khovanov.KnotClass`, the library's other carrier of
  knots up to isotopy: plane diagrams with one component whose knots have the same knot type have
  the same class, and the trivial knot type goes to the class of the round circle.
* Connected sum: the relation agrees with `Knot.IsConnectedSum` on representatives; any two knot
  types have exactly one connected sum; the sum is commutative and associative and the trivial
  knot type is its unit; the trefoil is not a sum of two trivial knots, and no sum of two
  trefoils is trivial or a trefoil.
* Prime knots: a knot type is prime exactly when its representatives are knotted and prime in
  the sense of `Knot.IsPrime`; the trefoils are prime, the trivial knot and the sums of two
  trefoils are not.
* The monoid and the algebra of knots: the elements of the monoid are the knot types, its
  product is the connected sum, it is commutative and no element but the unit is invertible; the
  knot types are a basis of the algebra of knots, whose product on them is the connected sum.
-/

namespace KnotType

namespace Sanity

open scoped Manifold

variable {K₁ K₂ K₃ K K' A : KnotType}

/-! ### Knot types -/

/-- Two parametrized knots have the same knot type exactly when they are isotopic: the chains of
reparametrizations and isotopies that the quotient allows come down to one isotopy. -/
theorem mk_eq_mk_iff_isotopic {f g : ParametrizedKnot} : mk f = mk g ↔ f.Isotopic g :=
  mk_eq_mk_iff

/-- Two parametrized knots have the same knot type exactly when they are ambient isotopic: a
smooth family of diffeomorphisms of `ℝ³`, starting at the identity, carries one to the other. -/
theorem mk_eq_mk_iff_ambientIsotopic {f g : ParametrizedKnot} :
    mk f = mk g ↔ f.AmbientIsotopic g :=
  mk_eq_mk_iff.trans ParametrizedKnot.ambientIsotopic_iff_isotopic.symm

/-- A reparametrization by a diffeomorphism of the circle of degree one does not change the knot
type. -/
theorem mk_eq_of_reparam {f g : ParametrizedKnot} (h : ParametrizedKnot.Reparam 1 f g) :
    mk f = mk g :=
  mk_eq_mk_iff.2 h.isotopic

/-- Two parametrized knots have the same knot type exactly when one is ambient isotopic to a
reparametrization of degree one of the other. -/
theorem mk_eq_mk_iff_exists_reparam {f g : ParametrizedKnot} :
    mk f = mk g ↔ ∃ h : ParametrizedKnot, f.AmbientIsotopic h ∧ ParametrizedKnot.Reparam 1 g h := by
  constructor
  · intro e
    exact ⟨g, mk_eq_mk_iff_ambientIsotopic.1 e, fun z => z, ⟨fun t => t, contDiff_id,
      fun t => by simp, fun t => by simp, fun t => rfl⟩, rfl⟩
  · rintro ⟨h, h₁, h₂⟩
    exact (mk_eq_mk_iff_ambientIsotopic.2 h₁).trans (mk_eq_of_reparam h₂).symm

/-- Every knot type is the type of a parametrized knot. -/
theorem mk_surjective' : Function.Surjective mk :=
  mk_surjective

/-- Two knots given as periodic curves have the same knot type exactly when they are isotopic
through periodic curves: the knot types are also the isotopy classes of these knots. -/
theorem knotType_eq_iff_isotopic
    {k k' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    k.knotType = k'.knotType ↔ k.IsotopicB k' :=
  Knot.Link.knotType_eq_iff

/-- Every knot type is the type of a knot given as a periodic curve. -/
theorem knotType_surjective' :
    Function.Surjective (Knot.Link.knotType :
      Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → KnotType) :=
  Knot.Link.knotType_surjective

/-- Knots of the same type are isotopic in the 3-sphere, into which `ℝ³` is put by the inverse
of the stereographic projection. -/
theorem isotopic_toSphere_of_knotType_eq
    {k k' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : k.knotType = k'.knotType) : k.toSphere.IsotopicB k'.toSphere :=
  (Knot.Link.knotType_eq_iff.1 h).toSphere

/-- The trivial knot type is the type of the round circle `t ↦ (cos t, sin t, 0)`. -/
theorem knotType_unknot_eq : Knot.unknot.knotType = unknot :=
  Knot.knotType_unknot

/-- The type of the left trefoil, given as a periodic curve, is the type of the trefoil given as
a map of the circle. -/
theorem knotType_leftTrefoil_eq : Knot.leftTrefoil.knotType = mk ParametrizedKnot.trefoil :=
  Knot.knotType_leftTrefoil

/-- The trefoil is knotted: its type is not the trivial knot type.  So there are at least two
knot types. -/
theorem mk_trefoil_ne_unknot : mk ParametrizedKnot.trefoil ≠ unknot := by
  rw [← Knot.knotType_leftTrefoil, Ne, Knot.knotType_eq_unknot_iff]
  exact Knot.not_isotopic_leftTrefoil_unknot

/-- The right trefoil is knotted as well. -/
theorem knotType_rightTrefoil_ne_unknot : Knot.rightTrefoil.knotType ≠ unknot := by
  rw [Ne, Knot.knotType_eq_unknot_iff]
  exact Knot.not_isotopic_rightTrefoil_unknot

/-- The trefoil is chiral: the left trefoil and its mirror image, the right trefoil, have
different knot types.  So there are at least three knot types. -/
theorem knotType_leftTrefoil_ne_knotType_rightTrefoil :
    Knot.leftTrefoil.knotType ≠ Knot.rightTrefoil.knotType := fun h =>
  Knot.not_isotopic_leftTrefoil_rightTrefoil (Knot.Link.knotType_eq_iff.1 h)

/-- The knots of a knot type, read off the isotopy class itself: a map of the circle is a knot of
the class `K` exactly when its knot type is `K`. -/
theorem memIsotopyClass_iff_mk_eq {k : ParametrizedKnot} : k.MemIsotopyClass K ↔ mk k = K :=
  ParametrizedKnot.memIsotopyClass_iff_quot_mk_eq

/-- The left trefoil, as a map of the circle, is not a knot of the type of the right trefoil: the
type of a knot is the class of the knot itself, not of its mirror image. -/
theorem not_memIsotopyClass_trefoil_knotType_rightTrefoil :
    ¬ParametrizedKnot.trefoil.MemIsotopyClass Knot.rightTrefoil.knotType := fun h =>
  Knot.not_isotopic_leftTrefoil_rightTrefoil
    (Knot.Link.knotType_eq_iff.1 ((Knot.knotType_leftTrefoil.trans
      (memIsotopyClass_iff_mk_eq.1 h))))

/-! ### Knot types and the classes of knot diagrams -/

/-- The `i`-th component of a plane diagram, as a knot in `ℝ³`: its point at the parameter `t` is
the point `((x, y), z)` of the component at the parameter `t / 2π`, read as `(x, y, z)`. -/
noncomputable def diagramKnot (D : Khovanov.PlaneDiagram) (i : Fin D.n) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff
    (fun _ t => !₂[(D.toFun i (t / (2 * Real.pi))).1.1, (D.toFun i (t / (2 * Real.pi))).1.2,
      (D.toFun i (t / (2 * Real.pi))).2])
    (fun _ => D.contDiff_spaceCurve i) (fun _ => D.periodic_spaceCurve i)
    (fun _ t => D.deriv_spaceCurve_ne_zero i t)
    (fun _ _ s t h => ⟨Subsingleton.elim _ _, D.spaceCurve_injective i s t h⟩)

/-- The class in `Khovanov.KnotClass` of a plane diagram with one component. -/
def diagramClass (D : Khovanov.PlaneDiagram) (h : D.n = 1) : Khovanov.KnotClass :=
  ⟨Quot.mk _ D, D, rfl, h⟩

/-- The knot types are linked to the classes of knot diagrams of `Khovanov.KnotClass`, the other
carrier of knots up to isotopy: two plane diagrams with one component whose knots have the same
knot type have the same class.  A smooth isotopy of knots extends to an isotopy of `ℝ³`, and it
carries the first diagram to the second. -/
theorem diagramClass_eq_of_knotType_eq {D D' : Khovanov.PlaneDiagram} (h : D.n = 1)
    (h' : D'.n = 1) (i : Fin D.n) (j : Fin D'.n)
    (e : (diagramKnot D i).knotType = (diagramKnot D' j).knotType) :
    diagramClass D h = diagramClass D' h' :=
  Subtype.ext (Quot.sound (Khovanov.PlaneDiagram.isotopicIn_univ_of_knotType_eq h h' i j
    (D.spaceCurve_two_pi_mul i) (D'.spaceCurve_two_pi_mul j) e))

/-- The knot of the diagram of the round circle has the trivial knot type. -/
theorem knotType_diagramKnot_roundUnknot :
    (diagramKnot Khovanov.ConcordanceSanity.roundUnknot (0 : Fin 1)).knotType = unknot := by
  have e : diagramKnot Khovanov.ConcordanceSanity.roundUnknot (0 : Fin 1) = Knot.unknot := by
    refine Knot.Link.ext fun i t => ?_
    show !₂[Real.cos (2 * Real.pi * (t / (2 * Real.pi))),
      Real.sin (2 * Real.pi * (t / (2 * Real.pi))), (0 : ℝ)] = !₂[Real.cos t, Real.sin t, 0]
    rw [mul_div_cancel₀ _ (by positivity)]
  rw [e, Knot.knotType_unknot]

/-- The trivial knot type goes to the class of the round circle in `Khovanov.KnotClass`: a plane
diagram with one component whose knot has the trivial knot type is in the class of the diagram of
the round circle. -/
theorem diagramClass_eq_unknotClass_of_knotType_eq_unknot {D : Khovanov.PlaneDiagram}
    (h : D.n = 1) (i : Fin D.n) (e : (diagramKnot D i).knotType = unknot) :
    diagramClass D h = Khovanov.ConcordanceSanity.unknotClass :=
  diagramClass_eq_of_knotType_eq h rfl i (0 : Fin 1)
    (e.trans knotType_diagramKnot_roundUnknot.symm)

/-! ### Connected sum -/

/-- The connected sum of knot types is the connected sum of knots: the type of `k` is a connected
sum of the types of `k₁` and `k₂` exactly when `k` is a connected sum of `k₁` and `k₂`. -/
theorem isConnectedSum_knotType_iff_isConnectedSum
    {k₁ k₂ k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsConnectedSum k₁.knotType k₂.knotType k.knotType ↔ Knot.IsConnectedSum k₁ k₂ k :=
  isConnectedSum_knotType_iff

/-- Three knots in sum position give a connected sum of knot types: there the first knot
contains the right half of the unit circle, the second one its left half, and the third one is
made of what is left of the two. -/
theorem isConnectedSum_of_isSumPosition
    {k₁ k₂ k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Knot.IsSumPosition (k₁ 0) (k₂ 0) (k 0)) :
    IsConnectedSum k₁.knotType k₂.knotType k.knotType :=
  isConnectedSum_knotType_iff.2 (Knot.IsConnectedSum.of_isSumPosition h)

/-- Any two knot types have a connected sum. -/
theorem exists_sum (K₁ K₂ : KnotType) : ∃ K, IsConnectedSum K₁ K₂ K :=
  exists_isConnectedSum K₁ K₂

/-- The connected sum of two knot types does not depend on the choices made in forming it. -/
theorem eq_of_isConnectedSum (h : IsConnectedSum K₁ K₂ K) (h' : IsConnectedSum K₁ K₂ K') :
    K = K' :=
  h.unique h'

/-- The connected sum is commutative. -/
theorem isConnectedSum_comm_iff : IsConnectedSum K₁ K₂ K ↔ IsConnectedSum K₂ K₁ K :=
  isConnectedSum_comm

/-- The connected sum is associative: a sum of `A` and `K₃`, where `A` is a sum of `K₁` and
`K₂`, is a sum of `K₁` and of the sum of `K₂` and `K₃`. -/
theorem exists_isConnectedSum_assoc (h₁ : IsConnectedSum K₁ K₂ A) (h₂ : IsConnectedSum A K₃ K) :
    ∃ B, IsConnectedSum K₂ K₃ B ∧ IsConnectedSum K₁ B K :=
  h₁.assoc h₂

/-- The trivial knot type is the unit of the connected sum: the sums of `K` and the trivial knot
type, in either order, are `K` alone. -/
theorem isConnectedSum_unknot_iff :
    (IsConnectedSum K unknot K' ↔ K = K') ∧ (IsConnectedSum unknot K K' ↔ K = K') :=
  ⟨isConnectedSum_unknot_right_iff, isConnectedSum_unknot_left_iff⟩

/-- The trivial knot is the sum of two trivial knots. -/
theorem isConnectedSum_unknot_unknot_unknot : IsConnectedSum unknot unknot unknot :=
  isConnectedSum_unknot_right unknot

/-- The trefoil is the sum of itself and the trivial knot. -/
theorem isConnectedSum_trefoil_unknot_trefoil :
    IsConnectedSum (mk ParametrizedKnot.trefoil) unknot (mk ParametrizedKnot.trefoil) :=
  isConnectedSum_unknot_right _

/-- The trefoil is not the sum of two trivial knots. -/
theorem not_isConnectedSum_unknot_unknot_trefoil :
    ¬IsConnectedSum unknot unknot (mk ParametrizedKnot.trefoil) := fun h =>
  mk_trefoil_ne_unknot (isConnectedSum_unknot_right_iff.1 h).symm

/-- The summands of the trivial knot are trivial. -/
theorem eq_unknot_of_isConnectedSum_unknot (h : IsConnectedSum K₁ K₂ unknot) :
    K₁ = unknot ∧ K₂ = unknot :=
  h.eq_unknot

/-- The trivial knot is not the sum of the trefoil and another knot. -/
theorem not_isConnectedSum_trefoil_unknot (K₂ : KnotType) :
    ¬IsConnectedSum (mk ParametrizedKnot.trefoil) K₂ unknot := fun h =>
  mk_trefoil_ne_unknot h.eq_unknot.1

/-- The genus of knots is additive under the connected sum of their types. -/
theorem genus_eq_add_of_isConnectedSum
    {k₁ k₂ k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum k₁.knotType k₂.knotType k.knotType) :
    Knot.genus k = Knot.genus k₁ + Knot.genus k₂ :=
  Knot.ConnectedSum.Sanity.genus_eq_add (isConnectedSum_knotType_iff.1 h)

/-- The trefoil is not a sum of two trefoils: such a sum has genus two. -/
theorem not_isConnectedSum_trefoil_trefoil_trefoil :
    ¬IsConnectedSum (mk ParametrizedKnot.trefoil) (mk ParametrizedKnot.trefoil)
      (mk ParametrizedKnot.trefoil) := by
  rw [← Knot.knotType_leftTrefoil]
  intro h
  have hg := genus_eq_add_of_isConnectedSum h
  rw [Knot.SeifertSanity.genus_leftTrefoil] at hg
  omega

/-! ### Prime knots -/

/-- A knot type is prime exactly when its representatives are knotted and are prime knots in the
sense of `Knot.IsPrime`, which does not exclude the trivial knot. -/
theorem isPrime_knotType_iff_isPrime
    {k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsPrime k.knotType ↔ ¬k.IsotopicB Knot.unknot ∧ Knot.IsPrime k :=
  isPrime_knotType_iff

/-- The trefoil is prime. -/
theorem isPrime_mk_trefoil : IsPrime (mk ParametrizedKnot.trefoil) := by
  rw [← Knot.knotType_leftTrefoil, isPrime_knotType_iff]
  exact ⟨Knot.ConnectedSum.Sanity.isPrime_trefoil.1.2, Knot.ConnectedSum.Sanity.isPrime_trefoil.1.1⟩

/-- The right trefoil is prime. -/
theorem isPrime_knotType_rightTrefoil : IsPrime Knot.rightTrefoil.knotType :=
  isPrime_knotType_iff.2 ⟨Knot.ConnectedSum.Sanity.isPrime_trefoil.2.2,
    Knot.ConnectedSum.Sanity.isPrime_trefoil.2.1⟩

/-- A knot of genus one has a prime knot type. -/
theorem isPrime_knotType_of_genus_eq_one
    {k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Knot.genus k = 1) : IsPrime k.knotType := by
  refine isPrime_knotType_iff.2 ⟨fun hk => ?_, Knot.isPrime_of_genus_eq_one h⟩
  rw [(Knot.genus_eq_zero_iff_isotopic_unknot k).2 hk] at h
  exact zero_ne_one h

/-- The trivial knot is not prime. -/
theorem not_isPrime_unknot' : ¬IsPrime unknot :=
  not_isPrime_unknot

/-- A sum of two nontrivial knots is not prime. -/
theorem not_isPrime_of_isConnectedSum (h : IsConnectedSum K₁ K₂ K) (h₁ : K₁ ≠ unknot)
    (h₂ : K₂ ≠ unknot) : ¬IsPrime K :=
  h.not_isPrime h₁ h₂

/-- Knot types that are neither trivial nor prime exist: the sum of two trefoils is one. -/
theorem exists_ne_unknot_not_isPrime : ∃ K : KnotType, K ≠ unknot ∧ ¬IsPrime K := by
  obtain ⟨K, hK⟩ := exists_isConnectedSum (mk ParametrizedKnot.trefoil) (mk ParametrizedKnot.trefoil)
  exact ⟨K, hK.ne_unknot_of_left mk_trefoil_ne_unknot,
    hK.not_isPrime mk_trefoil_ne_unknot mk_trefoil_ne_unknot⟩

/-- A knot type is prime exactly when it is not trivial and is not the sum of two nontrivial
knot types. -/
theorem isPrime_iff_not_exists :
    IsPrime K ↔ K ≠ unknot ∧
      ¬∃ K₁ K₂, K₁ ≠ unknot ∧ K₂ ≠ unknot ∧ IsConnectedSum K₁ K₂ K := by
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun ⟨K₁, K₂, h₁, h₂, hs⟩ => (h K₁ K₂ hs).elim h₁ h₂⟩
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun K₁ K₂ hs => ?_⟩
    by_contra hc
    exact h ⟨K₁, K₂, fun h₁ => hc (Or.inl h₁), fun h₂ => hc (Or.inr h₂), hs⟩

/-- The only ways to write a prime knot as a sum are the two with a trivial summand. -/
theorem eq_of_isPrime_of_isConnectedSum (hK : IsPrime K) (h : IsConnectedSum K₁ K₂ K) :
    K₁ = unknot ∧ K₂ = K ∨ K₂ = unknot ∧ K₁ = K := by
  rcases hK.2 K₁ K₂ h with h₁ | h₂
  · subst h₁
    exact Or.inl ⟨rfl, isConnectedSum_unknot_left_iff.1 h⟩
  · subst h₂
    exact Or.inr ⟨rfl, isConnectedSum_unknot_right_iff.1 h⟩

/-! ### The monoid of knots -/

/-- The relation of the monoid of knots holds between the word of two knot types and the word of
their connected sum. -/
theorem connectedSumRel_of_isConnectedSum (h : IsConnectedSum K₁ K₂ K) :
    connectedSumRel (FreeMonoid.of K₁ * FreeMonoid.of K₂) (FreeMonoid.of K) :=
  Or.inl ⟨K₁, K₂, K, h, rfl, rfl⟩

/-- The relation of the monoid of knots holds between the word of the trivial knot type and the
empty word. -/
theorem connectedSumRel_unknot_one : connectedSumRel (FreeMonoid.of unknot) 1 :=
  Or.inr ⟨rfl, rfl⟩

/-- A word of two letters is related exactly to the one-letter words of the connected sums of
its letters. -/
theorem connectedSumRel_of_mul_of_iff {b : FreeMonoid KnotType} :
    connectedSumRel (FreeMonoid.of K₁ * FreeMonoid.of K₂) b ↔
      ∃ K, IsConnectedSum K₁ K₂ K ∧ b = FreeMonoid.of K := by
  constructor
  · rintro (⟨L₁, L₂, L, h, e, rfl⟩ | ⟨e, -⟩)
    · have e' := congrArg FreeMonoid.toList e
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.cons.injEq, and_true] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact ⟨L, h, rfl⟩
    · have e' := congrArg (fun w => (FreeMonoid.toList w).length) e
      simp at e'
  · rintro ⟨K, h, rfl⟩
    exact connectedSumRel_of_isConnectedSum h

/-- A word of one letter is related to another word only if the letter is the trivial knot type,
and then to the empty word. -/
theorem connectedSumRel_of_iff {b : FreeMonoid KnotType} :
    connectedSumRel (FreeMonoid.of K) b ↔ K = unknot ∧ b = 1 := by
  constructor
  · rintro (⟨L₁, L₂, L, -, e, -⟩ | ⟨e, rfl⟩)
    · have e' := congrArg (fun w => (FreeMonoid.toList w).length) e
      simp at e'
    · exact ⟨FreeMonoid.of_injective e, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact connectedSumRel_unknot_one

/-- The monoid of knots is the set of knot types: every element is the class of exactly one knot
type. -/
theorem knotMonoid_of_bijective :
    Function.Bijective fun K : KnotType =>
      ((FreeMonoid.of K : FreeMonoid KnotType) : KnotMonoid) :=
  KnotMonoid.of_bijective

/-- The product of the monoid of knots is the connected sum: the product of the classes of `K₁`
and `K₂` is the class of `K` exactly when `K` is a connected sum of `K₁` and `K₂`. -/
theorem knotMonoid_of_mul_of_eq_iff :
    ((FreeMonoid.of K₁ : FreeMonoid KnotType) : KnotMonoid) *
      ((FreeMonoid.of K₂ : FreeMonoid KnotType) : KnotMonoid) =
      ((FreeMonoid.of K : FreeMonoid KnotType) : KnotMonoid) ↔ IsConnectedSum K₁ K₂ K :=
  KnotMonoid.of_mul_of_eq_iff

/-- The unit of the monoid of knots is the class of the trivial knot type, and of no other. -/
theorem knotMonoid_of_eq_one_iff :
    ((FreeMonoid.of K : FreeMonoid KnotType) : KnotMonoid) = 1 ↔ K = unknot :=
  KnotMonoid.of_eq_one_iff

/-- The monoid of knots is commutative. -/
theorem knotMonoid_mul_comm (x y : KnotMonoid) : x * y = y * x :=
  KnotMonoid.mul_comm x y

/-- In the monoid of knots no element but the unit has an inverse: a product is the unit only if
both factors are. -/
theorem knotMonoid_eq_one_of_mul_eq_one {x y : KnotMonoid} (h : x * y = 1) : x = 1 ∧ y = 1 := by
  obtain ⟨L₁, rfl⟩ := KnotMonoid.exists_of_eq x
  obtain ⟨L₂, rfl⟩ := KnotMonoid.exists_of_eq y
  rw [← KnotMonoid.of_unknot, KnotMonoid.of_mul_of_eq_iff] at h
  obtain ⟨rfl, rfl⟩ := h.eq_unknot
  exact ⟨KnotMonoid.of_unknot, KnotMonoid.of_unknot⟩

/-- In the monoid of knots the square of the trefoil is neither the unit nor the trefoil. -/
theorem knotMonoid_trefoil_mul_trefoil_ne :
    ((FreeMonoid.of (mk ParametrizedKnot.trefoil) : FreeMonoid KnotType) : KnotMonoid) *
        ((FreeMonoid.of (mk ParametrizedKnot.trefoil) : FreeMonoid KnotType) : KnotMonoid) ≠ 1 ∧
      ((FreeMonoid.of (mk ParametrizedKnot.trefoil) : FreeMonoid KnotType) : KnotMonoid) *
        ((FreeMonoid.of (mk ParametrizedKnot.trefoil) : FreeMonoid KnotType) : KnotMonoid) ≠
        ((FreeMonoid.of (mk ParametrizedKnot.trefoil) : FreeMonoid KnotType) : KnotMonoid) := by
  constructor
  · intro h
    rw [← KnotMonoid.of_unknot, KnotMonoid.of_mul_of_eq_iff] at h
    exact not_isConnectedSum_trefoil_unknot _ h
  · intro h
    exact not_isConnectedSum_trefoil_trefoil_trefoil (KnotMonoid.of_mul_of_eq_iff.1 h)

/-! ### The algebra of knots -/

/-- In the algebra of knots the product of the knot types `K₁` and `K₂` is the knot type `K`
exactly when `K` is a connected sum of `K₁` and `K₂`. -/
theorem knotAlgebra_of_mul_of_eq_iff :
    KnotAlgebra.of K₁ * KnotAlgebra.of K₂ = KnotAlgebra.of K ↔ IsConnectedSum K₁ K₂ K :=
  KnotAlgebra.of_mul_of_eq_iff

/-- The trivial knot type is the unit of the algebra of knots. -/
theorem knotAlgebra_of_unknot : KnotAlgebra.of unknot = 1 :=
  KnotAlgebra.of_unknot

/-- Distinct knot types are distinct elements of the algebra of knots. -/
theorem knotAlgebra_of_injective : Function.Injective KnotAlgebra.of :=
  KnotAlgebra.of_injective

/-- The algebra of knots is larger than the set of knot types: the knot types do not exhaust
it, its zero for one being no knot type. -/
theorem knotAlgebra_of_not_surjective : ¬Function.Surjective KnotAlgebra.of := by
  intro h
  obtain ⟨K, hK⟩ := h 0
  have e := congrArg (MonoidAlgebra.lift ℤ ℤ KnotMonoid 1) hK
  rw [KnotAlgebra.of, MonoidAlgebra.lift_of, MonoidHom.one_apply, map_zero] at e
  exact one_ne_zero e

/-- The knot types are a basis of the algebra of knots over `ℤ`: they are linearly independent
and span it, so that its elements are the finite formal sums of knot types with integer
coefficients. -/
theorem knotAlgebra_basis :
    LinearIndependent ℤ KnotAlgebra.of ∧ Submodule.span ℤ (Set.range KnotAlgebra.of) = ⊤ :=
  ⟨KnotAlgebra.linearIndependent_of, KnotAlgebra.span_range_of⟩

/-- The algebra of knots is commutative. -/
theorem knotAlgebra_mul_comm (x y : KnotAlgebra) : x * y = y * x :=
  KnotAlgebra.mul_comm x y

/-- The difference of the trefoil and the trivial knot is a nonzero element of the algebra of
knots. -/
theorem knotAlgebra_of_trefoil_sub_of_unknot_ne_zero :
    KnotAlgebra.of (mk ParametrizedKnot.trefoil) - KnotAlgebra.of unknot ≠ 0 := fun h =>
  mk_trefoil_ne_unknot (KnotAlgebra.of_injective (sub_eq_zero.1 h))

/-- The coefficients of the algebra of knots are integers: a knot type is not the double of an
element of the algebra. -/
theorem knotAlgebra_not_exists_add_self_eq_of (K : KnotType) :
    ¬∃ x : KnotAlgebra, x + x = KnotAlgebra.of K := by
  rintro ⟨x, hx⟩
  have h := congrArg (MonoidAlgebra.lift ℤ ℤ KnotMonoid 1) hx
  rw [map_add, KnotAlgebra.of, MonoidAlgebra.lift_of, MonoidHom.one_apply] at h
  omega

/-- A function on knot types, such as a knot invariant with integer values, extends in exactly
one way to a `ℤ`-linear functional on the algebra of knots. -/
theorem knotAlgebra_existsUnique_linearMap (v : KnotType → ℤ) :
    ∃! φ : KnotAlgebra →ₗ[ℤ] ℤ, ∀ K, φ (KnotAlgebra.of K) = v K := by
  let b : Module.Basis KnotType ℤ KnotAlgebra :=
    Module.Basis.mk KnotAlgebra.linearIndependent_of (ge_of_eq KnotAlgebra.span_range_of)
  have hb : ∀ K, b K = KnotAlgebra.of K := fun K => by
    rw [Module.Basis.mk_apply]
  refine ⟨b.constr ℤ v, fun K => ?_, fun φ hφ => ?_⟩
  · rw [← hb, Module.Basis.constr_basis]
  · refine b.ext fun K => ?_
    rw [Module.Basis.constr_basis, hb, hφ]

end Sanity

end KnotType
