/-
Tests for `Canon.Vassiliev.SkeinExtension`: the extension of a knot invariant to singular knots.
-/
import Canon.Vassiliev.SkeinExtension
import Canon.Lemmas.Vassiliev.ResolutionSum
import Canon.Lemmas.Vassiliev.PositiveFace
import Canon.Lemmas.Vassiliev.SingularCriterion
import Canon.Lemmas.Vassiliev.SkeinExtension
import Canon.Lemmas.Vassiliev.TrefoilCrossing
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for the extension of a knot invariant to singular knots

* The resolution that the definition takes does not matter: the value is the alternating sum
  over every positive complete resolution.
* The marking does not matter: marked singular knots with the same curves have the same value.
* On a knot, a singular knot without double points, the value is the value of the invariant.
* The Vassiliev skein relation: the value at a singular knot is the value at the singular knot
  with one double point replaced by a positive crossing minus the value at the one with a
  negative crossing there; and the extension is the only function of singular knots with these
  two properties.
* The closed forms for one and for two double points.
* Examples: a singular knot with one double point whose positive crossing gives a trivial knot
  and whose negative crossing gives the left trefoil, in every positive resolution, with the
  value `v(O) - v(T)`; a singular knot with two double points whose resolution has the left
  trefoil at the two negative crossings and trivial knots elsewhere, with the value
  `v(O) - v(O) - v(O) + v(T)`; the extension of a constant vanishes on every singular knot with
  a double point, and the extensions of the invariant that tells the left trefoil from all other
  knots and of the tautological invariant do not.
* The symbol of an invariant and the Vassiliev invariants of order at most `d` in terms of the
  extension.
-/

namespace Vassiliev

namespace SkeinExtensionSanity

open scoped Manifold

open Knot Knot.MarkedSingularLink

variable {A : Type*} [AddCommGroup A] {k : ℕ}

/-- The classes on which the invariants are defined are the isotopy classes of knots: two knots
have the same class exactly when they are isotopic. -/
theorem quot_mk_eq_iff
    (L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Quot.mk Link.IsotopicB L = Quot.mk Link.IsotopicB L' ↔ L.IsotopicB L' := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  exact (Equivalence.eqvGen_iff ⟨Link.IsotopicB.refl, Link.IsotopicB.symm,
    Link.IsotopicB.trans⟩).1 (Quot.eqvGen_exact h)

/-- The positive resolution that the definition takes does not matter: the value at `K` is the
alternating sum of the invariant over every positive complete resolution of `K`. -/
theorem skeinExtension_eq_sum
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) :
    skeinExtension v K = ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (Quot.mk _ (T ε)) :=
  sum_eq_of_isPositiveResolution K (exists_isPositiveResolution K).choose_spec hT
    (fun L => v (Quot.mk _ L)) fun _ _ h => congrArg v (Quot.sound h)

/-- The extension is a function of the singular knot: two marked singular knots with the same
curves, so two markings of one singular knot, take the same value. -/
theorem skeinExtension_eq_of_toFun_eq
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    {K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    (h : ∀ i t, K' i t = K i t) :
    skeinExtension v K' = skeinExtension v K :=
  Vassiliev.skeinExtension_eq_of_toFun_eq v h

/-- On a knot, regarded as a singular knot without double points, the extension takes the value
of the invariant. -/
theorem skeinExtension_ofLink
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    skeinExtension v (ofLink L) = v (Quot.mk _ L) := by
  obtain ⟨F, hF, -, hc⟩ := (exists_isPositiveResolution (ofLink L)).choose_spec
  have hT : ∀ ε, (exists_isPositiveResolution (ofLink L)).choose ε = L := by
    intro ε
    refine Link.ext fun i t => ?_
    rw [hc ε i t, show (fun j : Fin 0 => if ε j then (1 : ℝ) else -1) = 0 from
      Subsingleton.elim _ _, hF.2.1 i t]
    rfl
  unfold skeinExtension
  rw [Fintype.sum_unique, hT]
  simp

/-- Every singular knot without double points is a knot, and the extension takes the value of
the invariant on it. -/
theorem skeinExtension_of_zero
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 0) :
    skeinExtension v K = v (Quot.mk _ K.toLink) := by
  rw [← skeinExtension_ofLink v K.toLink, ofLink_toLink]

/-- Resolving one double point. Let `T` be a positive complete resolution of a singular knot
`K` with `k + 1` double points, `j` one of the double points and `b` a truth value. The knots of
`T` with a positive crossing (`b` true) or a negative crossing (`b` false) at the `j`-th double
point form a positive complete resolution of a singular knot with `k` double points, which are
the other double points of `K`: the singular knot `K₊` or `K₋`. -/
theorem exists_isPositiveResolution_insertNth
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (k + 1)}
    {T : (Fin (k + 1) → Bool) →
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) (j : Fin (k + 1)) (b : Bool) :
    ∃ K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k,
      (∀ l, K'.branch l = K.branch (j.succAbove l)) ∧
        K'.IsPositiveResolution fun ε => T (j.insertNth b ε) := by
  obtain ⟨K', hbr, hK'⟩ := hT.exists_face (e := j.succAbove) Fin.succAbove_right_injective
    fun _ => b
  refine ⟨K', hbr, ?_⟩
  simpa only [Cube.extend_succAbove] using hK'

/-- **The Vassiliev skein relation.** Let `T` be a positive complete resolution of a singular
knot `K` with `k + 1` double points and `j` one of the double points. If `K₊` is a singular knot
whose positive resolution consists of the knots of `T` with a positive crossing at the `j`-th
double point, and `K₋` one for the knots with a negative crossing there, then
`v(K) = v(K₊) - v(K₋)`. -/
theorem skeinExtension_eq_sub
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (k + 1)}
    {T : (Fin (k + 1) → Bool) →
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) (j : Fin (k + 1))
    {Kp Kn : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    (hp : Kp.IsPositiveResolution fun ε => T (j.insertNth true ε))
    (hn : Kn.IsPositiveResolution fun ε => T (j.insertNth false ε)) :
    skeinExtension v K = skeinExtension v Kp - skeinExtension v Kn := by
  rw [skeinExtension_eq_sum v hT, skeinExtension_eq_sum v hp, skeinExtension_eq_sum v hn]
  exact Cube.sum_insertNth (fun ε => v (Quot.mk _ (T ε))) j

/-- The extension is the only function of singular knots that takes the values of the invariant
on knots and satisfies the Vassiliev skein relation at the first double point. -/
theorem eq_skeinExtension_of_skein
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    (w : ∀ k : ℕ,
      MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k → A)
    (h0 : ∀ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      w 0 (ofLink L) = v (Quot.mk _ L))
    (hs : ∀ (k : ℕ)
      (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (k + 1))
      (T : (Fin (k + 1) → Bool) →
        Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (Kp Kn : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k),
      K.IsPositiveResolution T →
      (Kp.IsPositiveResolution fun ε => T (Fin.insertNth 0 true ε)) →
      (Kn.IsPositiveResolution fun ε => T (Fin.insertNth 0 false ε)) →
      w (k + 1) K = w k Kp - w k Kn)
    (k : ℕ)
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    w k K = skeinExtension v K := by
  induction k with
  | zero => rw [← ofLink_toLink K, h0, skeinExtension_ofLink]
  | succ k ih =>
    obtain ⟨T, hT⟩ := exists_isPositiveResolution K
    obtain ⟨Kp, -, hp⟩ := exists_isPositiveResolution_insertNth hT 0 true
    obtain ⟨Kn, -, hn⟩ := exists_isPositiveResolution_insertNth hT 0 false
    rw [hs k K T Kp Kn hT hp hn, ih Kp, ih Kn, skeinExtension_eq_sub v hT 0 hp hn]

/-- One double point: for a positive resolution `T` of a singular knot `K` with one double
point, the knot `T true` is `K` with the positive crossing in place of the double point and
`T false` is `K` with the negative crossing, and the value of the extension is
`v(K₊) - v(K₋)`. -/
theorem skeinExtension_one_doublePoint
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1}
    {T : (Fin 1 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) :
    skeinExtension v K =
      v (Quot.mk _ (T fun _ => true)) - v (Quot.mk _ (T fun _ => false)) := by
  rw [skeinExtension_eq_sum v hT]
  exact Cube.sum_fin_one fun ε => v (Quot.mk Link.IsotopicB (T ε))

/-- Two double points: for a positive resolution `T` of a singular knot `K` with two double
points the value of the extension is the sum over the four knots of `T`, the two knots with one
positive and one negative crossing taken with the sign `-` and the knot with two negative
crossings with the sign `+`. -/
theorem skeinExtension_two_doublePoints
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 2}
    {T : (Fin 2 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) :
    skeinExtension v K =
      v (Quot.mk _ (T ![true, true])) - v (Quot.mk _ (T ![true, false])) -
        v (Quot.mk _ (T ![false, true])) + v (Quot.mk _ (T ![false, false])) := by
  rw [skeinExtension_eq_sum v hT]
  exact Cube.sum_fin_two fun ε => v (Quot.mk Link.IsotopicB (T ε))

/-- A singular knot with one double point between the trivial knot and the left trefoil: the
positive crossing gives a trivial knot and the negative crossing the left trefoil, so the value
of the extension is `v(O) - v(T)`. -/
theorem skeinExtension_trefoilCrossingSingular
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A) :
    skeinExtension v trefoilCrossingSingular =
      v (Quot.mk _ unknot) - v (Quot.mk _ leftTrefoil) := by
  rw [skeinExtension_eq_sum v isPositiveResolution_trefoilCrossingResolution]
  have e := Cube.sum_fin_one fun ε => v (Quot.mk Link.IsotopicB (trefoilCrossingResolution ε))
  have e' : ∑ ε : Fin 1 → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      v (Quot.mk Link.IsotopicB (trefoilCrossingResolution ε)) =
        v (Quot.mk _ (trefoilCrossingResolution fun _ => true)) -
          v (Quot.mk _ (trefoilCrossingResolution fun _ => false)) := e
  rw [e', Quot.sound trefoilCrossingResolution_true_isotopic, trefoilCrossingResolution_false]

/-- The crossing sign is fixed by the singular knot: in every positive resolution `T` of the
singular knot `trefoilCrossingSingular` with one double point, the knot with the positive
crossing is trivial and the knot with the negative crossing is the left trefoil, up to isotopy.
So no positive resolution has the left trefoil at the positive crossing, and the value of the
extension is `v(O) - v(T)` computed on any of them. -/
theorem isotopicB_of_isPositiveResolution_trefoilCrossingSingular
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    {T : (Fin 1 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : trefoilCrossingSingular.IsPositiveResolution T) :
    (T fun _ => true).IsotopicB unknot ∧ (T fun _ => false).IsotopicB leftTrefoil ∧
      ¬ (T fun _ => true).IsotopicB leftTrefoil ∧
      skeinExtension v trefoilCrossingSingular =
        v (Quot.mk _ (T fun _ => true)) - v (Quot.mk _ (T fun _ => false)) := by
  classical
  have hne : Quot.mk Link.IsotopicB unknot ≠ Quot.mk Link.IsotopicB leftTrefoil := fun h =>
    not_isotopic_leftTrefoil_unknot ((quot_mk_eq_iff _ _).1 h).symm
  have hsum := sum_eq_of_isPositiveResolution trefoilCrossingSingular hT
    isPositiveResolution_trefoilCrossingResolution
    (fun L => Finsupp.single (Quot.mk Link.IsotopicB L) (1 : ℤ))
    fun _ _ h => congrArg (fun c => Finsupp.single c (1 : ℤ)) (Quot.sound h)
  have e : Finsupp.single (Quot.mk Link.IsotopicB (T fun _ => true)) (1 : ℤ) -
      Finsupp.single (Quot.mk Link.IsotopicB (T fun _ => false)) (1 : ℤ) =
        Finsupp.single (Quot.mk Link.IsotopicB unknot) (1 : ℤ) -
          Finsupp.single (Quot.mk Link.IsotopicB leftTrefoil) (1 : ℤ) := by
    have e1 := Cube.sum_fin_one fun ε =>
      Finsupp.single (Quot.mk Link.IsotopicB (T ε)) (1 : ℤ)
    have e2 := Cube.sum_fin_one fun ε =>
      Finsupp.single (Quot.mk Link.IsotopicB (trefoilCrossingResolution ε)) (1 : ℤ)
    rw [Quot.sound trefoilCrossingResolution_true_isotopic,
      trefoilCrossingResolution_false] at e2
    exact e1.symm.trans (hsum.trans e2)
  have ho := DFunLike.congr_fun e (Quot.mk Link.IsotopicB unknot)
  have ht := DFunLike.congr_fun e (Quot.mk Link.IsotopicB leftTrefoil)
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, if_neg hne,
    if_neg hne.symm] at ho ht
  have hp : Quot.mk Link.IsotopicB (T fun _ => true) = Quot.mk Link.IsotopicB unknot := by
    by_contra h
    rw [if_neg h] at ho
    split_ifs at ho <;> omega
  have hn : Quot.mk Link.IsotopicB (T fun _ => false) = Quot.mk Link.IsotopicB leftTrefoil := by
    by_contra h
    rw [if_neg h] at ht
    split_ifs at ht <;> omega
  exact ⟨(quot_mk_eq_iff _ _).1 hp, (quot_mk_eq_iff _ _).1 hn,
    fun h => hne (hp.symm.trans (Quot.sound h)), skeinExtension_one_doublePoint v hT⟩

/-- The singular knot `trefoilUnfoldSingular` has two double points. It has a positive
resolution `T` whose knot with two negative crossings is the left trefoil and whose three other
knots, with a positive crossing at one double point or at both, are trivial; so the value of the
extension is `v(O) - v(O) - v(O) + v(T)`: the left trefoil enters with the sign `+` of its two
negative crossings. -/
theorem skeinExtension_trefoilUnfoldSingular
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A) :
    ∃ T : (Fin 2 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      trefoilUnfoldSingular.IsPositiveResolution T ∧
        (T ![true, true]).IsotopicB unknot ∧ (T ![true, false]).IsotopicB unknot ∧
        (T ![false, true]).IsotopicB unknot ∧ T ![false, false] = leftTrefoil ∧
        skeinExtension v trefoilUnfoldSingular =
          v (Quot.mk _ (T ![true, true])) - v (Quot.mk _ (T ![true, false])) -
            v (Quot.mk _ (T ![false, true])) + v (Quot.mk _ (T ![false, false])) :=
  ⟨trefoilUnfoldResolution, isPositiveResolution_trefoilUnfoldResolution,
    trefoilUnfoldResolution_true_true_isotopic, trefoilUnfoldResolution_true_false_isotopic,
    trefoilUnfoldResolution_false_true_isotopic, trefoilUnfoldResolution_false_false,
    skeinExtension_two_doublePoints v isPositiveResolution_trefoilUnfoldResolution⟩

/-- The extension of a constant invariant vanishes on every singular knot that has a double
point. -/
theorem skeinExtension_const (a : A)
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (k + 1)) :
    skeinExtension (fun _ => a) K = 0 :=
  Cube.sum_const_eq_zero a

open Classical in
/-- The extension does not vanish on all singular knots: for the integer invariant that is one
on the left trefoil and zero on all other knots, the value is `-1` on the singular knot
`trefoilCrossingSingular` with one double point, whose negative crossing gives the left
trefoil. -/
theorem skeinExtension_indicator_leftTrefoil :
    skeinExtension (fun c => if c = Quot.mk _ leftTrefoil then (1 : ℤ) else 0)
        trefoilCrossingSingular = -1 := by
  have hne : Quot.mk Link.IsotopicB unknot ≠ Quot.mk Link.IsotopicB leftTrefoil := fun h =>
    not_isotopic_leftTrefoil_unknot ((quot_mk_eq_iff _ _).1 h).symm
  rw [skeinExtension_trefoilCrossingSingular]
  simp [hne]

/-- The tautological invariant, which sends a knot to its class in the free abelian group on
the classes of knots: its extension takes the value `[O] - [T]` on the singular knot
`trefoilCrossingSingular`, and this is not zero. -/
theorem skeinExtension_single_trefoilCrossingSingular :
    skeinExtension (fun c => Finsupp.single c (1 : ℤ)) trefoilCrossingSingular =
        Finsupp.single (Quot.mk _ unknot) 1 - Finsupp.single (Quot.mk _ leftTrefoil) 1 ∧
      skeinExtension (fun c => Finsupp.single c (1 : ℤ)) trefoilCrossingSingular ≠ 0 := by
  classical
  have hne : Quot.mk Link.IsotopicB unknot ≠ Quot.mk Link.IsotopicB leftTrefoil := fun h =>
    not_isotopic_leftTrefoil_unknot ((quot_mk_eq_iff _ _).1 h).symm
  refine ⟨skeinExtension_trefoilCrossingSingular _, fun h => ?_⟩
  rw [skeinExtension_trefoilCrossingSingular] at h
  have ho := DFunLike.congr_fun h (Quot.mk Link.IsotopicB unknot)
  simp [hne.symm] at ho

/-- The extension is additive in the invariant. -/
theorem skeinExtension_add
    (v w : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    skeinExtension (v + w) K = skeinExtension v K + skeinExtension w K := by
  simp only [skeinExtension, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- A homomorphism of the groups of values carries the extension of an invariant to the
extension of its composition with the invariant. -/
theorem map_skeinExtension {B : Type*} [AddCommGroup B] (f : A →+ B)
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    f (skeinExtension v K) = skeinExtension (fun c => f (v c)) K := by
  simp only [skeinExtension, map_sum, map_zsmul]

/-- The symbol in terms of the extension: `r` is the value of the symbol of a knot invariant at
the chord diagram `D` exactly when the invariant is of order at most that of `D` and the extension takes
the value `r` on every singular knot with chord diagram `D`. -/
theorem isSymbolAt_iff_skeinExtension
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A)
    (D : ChordDiagram.OnCircles 1) (r : A) :
    IsSymbolAt (fun L => v (Quot.mk _ L)) D r ↔
      Link.IsVassilievOfOrderLE D.order (fun L => v (Quot.mk _ L)) ∧ ∀ (k : ℕ)
        (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k),
        K.chordDiagram = D → skeinExtension v K = r := by
  constructor
  · exact fun h => ⟨h.1, fun k K hK => h.2 k K _ hK (exists_isPositiveResolution K).choose_spec⟩
  · rintro ⟨hv, h⟩
    refine ⟨hv, fun k K T hK hT => ?_⟩
    rw [← skeinExtension_eq_sum v hT]
    exact h k K hK

/-- Vassiliev invariants in terms of the extension: a knot invariant has order at most `d`
exactly when its extension vanishes on every singular knot with more than `d` double points. -/
theorem isVassilievOfOrderLE_iff_skeinExtension (d : ℕ)
    (v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A) :
    Link.IsVassilievOfOrderLE d (fun L => v (Quot.mk _ L)) ↔
      ∀ (k : ℕ)
        (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k),
        d < k → skeinExtension v K = 0 := by
  constructor
  · rintro ⟨-, h⟩ k K hk
    obtain ⟨F, hF, -, hc⟩ := (exists_isPositiveResolution K).choose_spec
    exact h k K _ hk ⟨F, hF, hc⟩
  · intro h
    exact Link.isVassilievOfOrderLE_of_exists_isPositiveResolution d _
      (fun L L' hL => congrArg v (Quot.sound hL))
      fun k K hk => ⟨_, (exists_isPositiveResolution K).choose_spec, h k K hk⟩

end SkeinExtensionSanity

end Vassiliev
