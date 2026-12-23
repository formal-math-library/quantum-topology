import Canon.Topology.Knot.Braid.Garside
import Canon.Lemmas.BraidGroup.PositiveEquivalence
import Canon.Lemmas.Braid.TetrahedralModel

/-!
# Tests for the band relations, positive equivalence and chain-length

The defining relations between positive band words, on three and four strands and in the braid
group; the monoid that they present, its generators, its length and its embedding in the braid
group; positive equivalence of positive words as equality of braids, with the words for `δ` as
examples; transformations and their chain-lengths.
-/

namespace BraidGroup

open FreeMonoid

variable {n : ℕ}

section BandRelation

/-- Value. On three strands the three words `a32 a21`, `a31 a32` and `a21 a31` are pairwise
related: the three equalities of (8). -/
theorem bandRelation_triangle_three (a b c : BandLetter 3) (ha : a.1 = (1, 0))
    (hb : b.1 = (2, 0)) (hc : c.1 = (2, 1)) :
    BandRelation (of c * of a) (of b * of c) ∧ BandRelation (of b * of c) (of a * of b) ∧
      BandRelation (of c * of a) (of a * of b) := by
  obtain rfl : a = ⟨(1, 0), by decide⟩ := Subtype.ext ha
  obtain rfl : b = ⟨(2, 0), by decide⟩ := Subtype.ext hb
  obtain rfl : c = ⟨(2, 1), by decide⟩ := Subtype.ext hc
  exact ⟨BandRelation.left 2 1 0 (by decide) (by decide),
    BandRelation.right 2 1 0 (by decide) (by decide),
    BandRelation.outer 2 1 0 (by decide) (by decide)⟩

/-- Value. On four strands the letters of the pairs `{0, 1}` and `{2, 3}`, which lie side by
side, are related by (7), and so are the letters of the nested pairs `{0, 3}` and `{1, 2}`. -/
theorem bandRelation_commute_four (a b c d : BandLetter 4) (ha : a.1 = (1, 0))
    (hb : b.1 = (3, 2)) (hc : c.1 = (3, 0)) (hd : d.1 = (2, 1)) :
    BandRelation (of a * of b) (of b * of a) ∧ BandRelation (of c * of d) (of d * of c) := by
  refine ⟨BandRelation.commute a b ?_, BandRelation.commute c d ?_⟩
  · rw [ha, hb]
    decide
  · rw [hc, hd]
    decide

/-- Property. Both sides of a relation are words of two letters. -/
theorem bandRelation_length {x y : FreeMonoid (BandLetter n)} (h : BandRelation x y) :
    x.length = 2 ∧ y.length = 2 :=
  h.length_eq

/-- Property. The two sides of a relation are different words. -/
theorem bandRelation_ne {x y : FreeMonoid (BandLetter n)} (h : BandRelation x y) : x ≠ y :=
  h.ne

/-- Property. The relations hold between the band generators of the braid group: the two sides
of a relation have the same product of band generators. -/
theorem bandRelation_lift_band {x y : FreeMonoid (BandLetter n)} (h : BandRelation x y) :
    FreeMonoid.lift (fun a : BandLetter n => Braid.band a.1.1 a.1.2) x =
      FreeMonoid.lift (fun a : BandLetter n => Braid.band a.1.1 a.1.2) y :=
  h.lift_band_eq

/-- Non-example. On four strands the letters of the interlaced pairs `{0, 2}` and `{1, 3}` are
not related by (7): the product `(t - r)(t - q)(s - r)(s - q)` is negative. -/
theorem not_bandRelation_interlaced_four (a b : BandLetter 4) (ha : a.1 = (2, 0))
    (hb : b.1 = (3, 1)) : ¬ BandRelation (of a * of b) (of b * of a) := by
  intro h
  have h1 := h.lift_band_eq
  simp only [map_mul, FreeMonoid.lift_eval_of, ha, hb] at h1
  have e1 : Braid.band (2 : Fin 4) 0 =
      Braid.BraidGroup.σ 1 * Braid.BraidGroup.σ 0 * (Braid.BraidGroup.σ 1)⁻¹ := by
    simp [Braid.band, Braid.descendingSegment, List.finRange_succ]
  have e2 : Braid.band (3 : Fin 4) 1 =
      Braid.BraidGroup.σ 2 * Braid.BraidGroup.σ 1 * (Braid.BraidGroup.σ 2)⁻¹ := by
    simp [Braid.band, Braid.descendingSegment, List.finRange_succ]
  rw [e1, e2] at h1
  exact Braid.BraidGroup.σ_one_conj_mul_σ_two_conj_ne h1

/-- Non-example. On three strands the letters `a21` and `a32`, whose pairs share a strand, are
not related by (7). -/
theorem not_bandRelation_adjacent_three (a c : BandLetter 3) (ha : a.1 = (1, 0))
    (hc : c.1 = (2, 1)) : ¬ BandRelation (of a * of c) (of c * of a) := by
  intro h
  have h1 := congrArg (Braid.BraidGroup.toPerm 3) h.lift_band_eq
  simp only [map_mul, FreeMonoid.lift_eval_of, ha, hc, Braid.toPerm_band] at h1
  revert h1
  decide

/-- Non-example. The equalities of (8) fail with the factors in the other order: on three
strands `a21 a32` is not related to `a32 a31`. -/
theorem not_bandRelation_reversed_three (a b c : BandLetter 3) (ha : a.1 = (1, 0))
    (hb : b.1 = (2, 0)) (hc : c.1 = (2, 1)) : ¬ BandRelation (of a * of c) (of c * of b) := by
  intro h
  have h1 := h.lift_band_eq
  simp only [map_mul, FreeMonoid.lift_eval_of, ha, hb, hc] at h1
  have e1 : Braid.band (2 : Fin 3) 1 = Braid.BraidGroup.σ 1 := Braid.band_succ (n := 3) 1
  have e0 : Braid.band (1 : Fin 3) 0 = Braid.BraidGroup.σ 0 := Braid.band_succ (n := 3) 0
  have e2 : Braid.band (2 : Fin 3) 0 =
      Braid.BraidGroup.σ 1 * Braid.BraidGroup.σ 0 * (Braid.BraidGroup.σ 1)⁻¹ := by
    simp [Braid.band, Braid.descendingSegment, List.finRange_succ]
  rw [e1, e0, e2] at h1
  apply Braid.BraidGroup.σ_one_sq_mul_σ_zero_ne
  rw [pow_two]
  calc (Braid.BraidGroup.σ 1 * Braid.BraidGroup.σ 1 * Braid.BraidGroup.σ 0 : Braid.BraidGroup 3)
      = Braid.BraidGroup.σ 1 * (Braid.BraidGroup.σ 1 * Braid.BraidGroup.σ 0 *
          (Braid.BraidGroup.σ 1)⁻¹) * Braid.BraidGroup.σ 1 := by group
    _ = Braid.BraidGroup.σ 0 * Braid.BraidGroup.σ 1 * Braid.BraidGroup.σ 1 := by rw [← h1]
    _ = Braid.BraidGroup.σ 0 * (Braid.BraidGroup.σ 1 * Braid.BraidGroup.σ 1) := by group

end BandRelation

section PositiveBraidMonoid

/-- Property. The monoid is the monoid of positive band words of the braid group: an
isomorphism with `Braid.BandMonoid n` matches the generators. -/
theorem exists_mulEquiv_bandMonoid (n : ℕ) :
    ∃ e : PositiveBraidMonoid n ≃* Braid.BandMonoid n,
      ∀ a : BandLetter n,
        e (PresentedMonoid.of BandRelation a) = Braid.BandMonoid.a a.1.1 a.1.2 :=
  ⟨positiveBraidMonoidEquiv n, positiveBraidMonoidEquiv_of⟩

/-- Property. The monoid embeds in the braid group: a homomorphism that sends every generator
to the band generator of its two strands is injective, and its image is the submonoid generated
by the band generators. -/
theorem exists_injective_hom_braidGroup (n : ℕ) :
    ∃ φ : PositiveBraidMonoid n →* Braid.BraidGroup n, Function.Injective φ ∧
      (∀ a : BandLetter n, φ (PresentedMonoid.of BandRelation a) = Braid.band a.1.1 a.1.2) ∧
        MonoidHom.mrange φ = Braid.bandSubmonoid n :=
  ⟨positiveBraidMonoidHom n, positiveBraidMonoidHom_injective n, positiveBraidMonoidHom_of,
    mrange_positiveBraidMonoidHom n⟩

/-- Value. In the monoid on three strands `a32 a21 = a31 a32 = a21 a31`. -/
theorem positiveBraidMonoid_triangle_three (a b c : BandLetter 3) (ha : a.1 = (1, 0))
    (hb : b.1 = (2, 0)) (hc : c.1 = (2, 1)) :
    (PresentedMonoid.of BandRelation c * PresentedMonoid.of BandRelation a :
        PositiveBraidMonoid 3) =
      PresentedMonoid.of BandRelation b * PresentedMonoid.of BandRelation c ∧
    (PresentedMonoid.of BandRelation b * PresentedMonoid.of BandRelation c :
        PositiveBraidMonoid 3) =
      PresentedMonoid.of BandRelation a * PresentedMonoid.of BandRelation b := by
  obtain ⟨h1, h2, -⟩ := bandRelation_triangle_three a b c ha hb hc
  exact ⟨PresentedMonoid.mk_eq_mk_of_rel h1, PresentedMonoid.mk_eq_mk_of_rel h2⟩

/-- Non-example. The monoid on three strands is not commutative: `a21 a32 ≠ a32 a21`. -/
theorem positiveBraidMonoid_not_comm_three (a c : BandLetter 3) (ha : a.1 = (1, 0))
    (hc : c.1 = (2, 1)) :
    (PresentedMonoid.of BandRelation a * PresentedMonoid.of BandRelation c :
        PositiveBraidMonoid 3) ≠
      PresentedMonoid.of BandRelation c * PresentedMonoid.of BandRelation a := by
  intro h
  have h1 := congrArg (fun x => Braid.BraidGroup.toPerm 3 (positiveBraidMonoidHom 3 x)) h
  simp only [map_mul, positiveBraidMonoidHom_of, ha, hc, Braid.toPerm_band] at h1
  revert h1
  decide

/-- Property. The length of a positive word is well defined on the monoid: a homomorphism to
the natural numbers sends every generator to `1`. -/
theorem exists_length_hom (n : ℕ) :
    ∃ L : PositiveBraidMonoid n →* Multiplicative ℕ,
      ∀ a : BandLetter n, L (PresentedMonoid.of BandRelation a) = Multiplicative.ofAdd 1 :=
  ⟨positiveBraidMonoidLength n, positiveBraidMonoidLength_of⟩

/-- Non-example. A generator is not the identity, and distinct letters give distinct
generators. -/
theorem of_ne_one_and_injective (n : ℕ) :
    (∀ a : BandLetter n, (PresentedMonoid.of BandRelation a : PositiveBraidMonoid n) ≠ 1) ∧
      Function.Injective
        (PresentedMonoid.of BandRelation : BandLetter n → PositiveBraidMonoid n) := by
  constructor
  · intro a h
    have h1 := congrArg (positiveBraidMonoidLength n) h
    rw [positiveBraidMonoidLength_of, (positiveBraidMonoidLength n).map_one] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by simp)
  · intro a b h
    have h1 := congrArg (positiveBraidMonoidHom n) h
    rw [positiveBraidMonoidHom_of, positiveBraidMonoidHom_of] at h1
    obtain ⟨h2, h3⟩ := (Braid.band_eq_band_iff a.2 b.2).1 h1
    exact Subtype.ext (Prod.ext h2 h3)

/-- Value. The monoid has an element other than the identity exactly from two strands on: below
the source's range, for at most one strand, there is no letter and the monoid is trivial. -/
theorem nontrivial_positiveBraidMonoid_iff (n : ℕ) :
    Nontrivial (PositiveBraidMonoid n) ↔ 2 ≤ n := by
  constructor
  · intro h
    by_contra hn
    have hE : IsEmpty (BandLetter n) := by
      refine ⟨fun a => ?_⟩
      have h1 := a.2
      have h2 := a.1.1.isLt
      omega
    have hX : ∀ Z : FreeMonoid (BandLetter n), Z = 1 := by
      intro Z
      induction Z using FreeMonoid.inductionOn with
      | one => rfl
      | of a => exact hE.elim a
      | mul x y hx hy => rw [hx, hy, mul_one]
    obtain ⟨x, y, hxy⟩ := h
    obtain ⟨X, rfl⟩ := PresentedMonoid.surjective_mk x
    obtain ⟨Y, rfl⟩ := PresentedMonoid.surjective_mk y
    exact hxy (by rw [hX X, hX Y])
  · intro hn
    exact ⟨PresentedMonoid.of BandRelation
      ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), Fin.mk_lt_mk.2 (by omega)⟩, 1,
      (of_ne_one_and_injective n).1 _⟩

/-- Value. The monoid on three strands is not free on its generators: three elements, none of
which is the identity or a product of two elements other than the identity, satisfy
`x * y = z * x` with `y ≠ z` (the generators `a32`, `a21` and `a31`). -/
theorem exists_atoms_mul_eq_mul :
    ∃ x y z : PositiveBraidMonoid 3,
      (x ≠ 1 ∧ ∀ u v, x = u * v → u = 1 ∨ v = 1) ∧
        (y ≠ 1 ∧ ∀ u v, y = u * v → u = 1 ∨ v = 1) ∧
        (z ≠ 1 ∧ ∀ u v, z = u * v → u = 1 ∨ v = 1) ∧ y ≠ z ∧ x * y = z * x := by
  have hne := (of_ne_one_and_injective 3).1
  have hinj := (of_ne_one_and_injective 3).2
  refine ⟨PresentedMonoid.of BandRelation ⟨(2, 1), by decide⟩,
    PresentedMonoid.of BandRelation ⟨(1, 0), by decide⟩,
    PresentedMonoid.of BandRelation ⟨(2, 0), by decide⟩,
    ⟨hne _, fun u v h => eq_one_or_eq_one_of_of_eq_mul h⟩,
    ⟨hne _, fun u v h => eq_one_or_eq_one_of_of_eq_mul h⟩,
    ⟨hne _, fun u v h => eq_one_or_eq_one_of_of_eq_mul h⟩, ?_, ?_⟩
  · intro h
    exact absurd (congrArg (fun a : BandLetter 3 => a.1.1) (hinj h)) (by decide)
  · exact (positiveBraidMonoid_triangle_three ⟨(1, 0), by decide⟩ ⟨(2, 0), by decide⟩
      ⟨(2, 1), by decide⟩ rfl rfl rfl).1

/-- Value. The products of generators in the monoid follow the order of the source:
`a32 a21 = a31 a32`. -/
theorem positiveBraidMonoid_of_mul_of_three (a b c : BandLetter 3) (ha : a.1 = (1, 0))
    (hb : b.1 = (2, 0)) (hc : c.1 = (2, 1)) :
    PositiveBraidMonoid.of c * PositiveBraidMonoid.of a =
      PositiveBraidMonoid.of b * PositiveBraidMonoid.of c :=
  (positiveBraidMonoid_triangle_three a b c ha hb hc).1

/-- Non-example. The monoid on three strands has two elements that do not commute. -/
theorem positiveBraidMonoid_exists_mul_ne :
    ∃ x y : PositiveBraidMonoid 3, x * y ≠ y * x :=
  ⟨_, _, positiveBraidMonoid_not_comm_three ⟨(1, 0), by decide⟩ ⟨(2, 1), by decide⟩ rfl rfl⟩

end PositiveBraidMonoid

section PositiveEquivalent

/-- Property. Two positive words are positively equivalent exactly when they give the same
element of the positive braid monoid. -/
theorem positiveEquivalent_iff_mk_eq' {X Y : FreeMonoid (BandLetter n)} :
    PositiveEquivalent X Y ↔
      PresentedMonoid.mk BandRelation X = PresentedMonoid.mk BandRelation Y :=
  positiveEquivalent_iff_mk_eq

/-- Property. Two positive words are positively equivalent exactly when they represent the same
braid, that is, when the products of the band generators of their letters agree: the embedding
theorem of Birman, Ko and Lee. -/
theorem positiveEquivalent_iff_braid_eq {X Y : FreeMonoid (BandLetter n)} :
    PositiveEquivalent X Y ↔
      FreeMonoid.lift (fun a : BandLetter n => Braid.band a.1.1 a.1.2) X =
        FreeMonoid.lift (fun a : BandLetter n => Braid.band a.1.1 a.1.2) Y :=
  positiveEquivalent_iff_lift_band_eq

/-- Property. Positive equivalence is an equivalence relation on positive words. -/
theorem positiveEquivalent_isEquivalence (n : ℕ) : Equivalence (PositiveEquivalent (n := n)) :=
  positiveEquivalent_equivalence

/-- Property. Positive equivalence is compatible with the product of words. -/
theorem positiveEquivalent_mul {X X' Y Y' : FreeMonoid (BandLetter n)}
    (h : PositiveEquivalent X X') (h' : PositiveEquivalent Y Y') :
    PositiveEquivalent (X * Y) (X' * Y') :=
  PositiveEquivalent.mul h h'

/-- Property. Positively equivalent words have the same number of letters. -/
theorem positiveEquivalent_length {X Y : FreeMonoid (BandLetter n)}
    (h : PositiveEquivalent X Y) : X.length = Y.length :=
  h.length_eq

/-- Value. On three strands the word `a32 a21` of `δ` is positively equivalent to `a31 a32` and
to `a21 a31`: to words that begin and end with each of the three letters. -/
theorem positiveEquivalent_delta_three (a b c : BandLetter 3) (ha : a.1 = (1, 0))
    (hb : b.1 = (2, 0)) (hc : c.1 = (2, 1)) :
    PositiveEquivalent (of c * of a) (of b * of c) ∧
      PositiveEquivalent (of c * of a) (of a * of b) := by
  obtain ⟨h1, -, h3⟩ := bandRelation_triangle_three a b c ha hb hc
  exact ⟨Relation.ReflTransGen.single (RewriteStep.of_rel h1),
    Relation.ReflTransGen.single (RewriteStep.of_rel h3)⟩

/-- Value. The source's example: a positive word that represents `δ` is positively equivalent
to a word that begins with any given letter, and to a word that ends with it. -/
theorem exists_positiveEquivalent_delta {D : FreeMonoid (BandLetter n)}
    (hD : FreeMonoid.lift (fun a : BandLetter n => Braid.band a.1.1 a.1.2) D =
      Braid.dualGarside n) (a : BandLetter n) :
    (∃ W, PositiveEquivalent D (of a * W)) ∧ ∃ W, PositiveEquivalent D (W * of a) :=
  exists_positiveEquivalent_of_lift_band_eq_dualGarside hD a

/-- Non-example. On three strands `a21 a32` and `a32 a21` are not positively equivalent, and a
word of one letter is not positively equivalent to the empty word. -/
theorem not_positiveEquivalent_three (a c : BandLetter 3) (ha : a.1 = (1, 0))
    (hc : c.1 = (2, 1)) :
    ¬ PositiveEquivalent (of a * of c) (of c * of a) ∧ ¬ PositiveEquivalent (of a) 1 := by
  constructor
  · intro h
    have h1 := congrArg (Braid.BraidGroup.toPerm 3) (positiveEquivalent_iff_lift_band_eq.1 h)
    simp only [map_mul, FreeMonoid.lift_eval_of, ha, hc, Braid.toPerm_band] at h1
    revert h1
    decide
  · intro h
    have h1 := h.length_eq
    simp at h1

end PositiveEquivalent

section PositiveTransformation

/-- Property. Two positive words are joined by a transformation exactly when they are
positively equivalent. -/
theorem nonempty_positiveTransformation_iff {X Y : FreeMonoid (BandLetter n)} :
    Nonempty (PositiveTransformation X Y) ↔ PositiveEquivalent X Y :=
  PositiveTransformation.nonempty_iff

/-- Value. The transformations of chain-length `0` are the ones without any step: one joins
`X` to `Y` exactly when `X` and `Y` are the same word. -/
theorem exists_chainLength_eq_zero_iff {X Y : FreeMonoid (BandLetter n)} :
    (∃ T : PositiveTransformation X Y, T.chainLength = 0) ↔ X = Y := by
  constructor
  · rintro ⟨T, hT⟩
    exact T.eq_of_chainLength_eq_zero hT
  · rintro rfl
    exact ⟨PositiveTransformation.refl X, rfl⟩

/-- Value. The transformations of chain-length `1` are the single applications of a relation:
one joins `X` to `Y` exactly when `Y` is `X` with a subword that is one side of a relation
replaced by the other side. -/
theorem exists_chainLength_eq_one_iff {X Y : FreeMonoid (BandLetter n)} :
    (∃ T : PositiveTransformation X Y, T.chainLength = 1) ↔
      ∃ u v x y : FreeMonoid (BandLetter n),
        (BandRelation x y ∨ BandRelation y x) ∧ X = u * x * v ∧ Y = u * y * v := by
  constructor
  · rintro ⟨T, hT⟩
    exact T.rewriteStep_of_chainLength_eq_one hT
  · intro h
    exact ⟨PositiveTransformation.single h, rfl⟩

/-- Value. The chain-length belongs to the transformation: on three strands `a32 a21` and
`a21 a31` are joined by a transformation of chain-length `1`, the outer equality of (8), and by
one of chain-length `2`, through `a31 a32`. -/
theorem exists_chainLength_one_and_two (a b c : BandLetter 3) (ha : a.1 = (1, 0))
    (hb : b.1 = (2, 0)) (hc : c.1 = (2, 1)) :
    (∃ T : PositiveTransformation (of c * of a) (of a * of b), T.chainLength = 1) ∧
      ∃ T : PositiveTransformation (of c * of a) (of a * of b), T.chainLength = 2 := by
  obtain ⟨h1, h2, h3⟩ := bandRelation_triangle_three a b c ha hb hc
  exact ⟨⟨PositiveTransformation.single (RewriteStep.of_rel h3), rfl⟩,
    ⟨(PositiveTransformation.single (RewriteStep.of_rel h1)).trans
      (PositiveTransformation.single (RewriteStep.of_rel h2)), rfl⟩⟩

/-- Property. Transformations compose, and their chain-lengths add. -/
theorem exists_chainLength_eq_add {X Y Z : FreeMonoid (BandLetter n)}
    (T : PositiveTransformation X Y) (T' : PositiveTransformation Y Z) :
    ∃ T'' : PositiveTransformation X Z, T''.chainLength = T.chainLength + T'.chainLength :=
  ⟨T.trans T', T.chainLength_trans T'⟩

/-- Property. A transformation can be read backwards, with the same chain-length. -/
theorem exists_chainLength_eq_reverse {X Y : FreeMonoid (BandLetter n)}
    (T : PositiveTransformation X Y) :
    ∃ T' : PositiveTransformation Y X, T'.chainLength = T.chainLength :=
  T.exists_symm

/-- Non-example. No transformation joins `a21 a32` to `a32 a21` on three strands, and a
transformation between two different words has a positive chain-length. -/
theorem isEmpty_positiveTransformation_three (a c : BandLetter 3) (ha : a.1 = (1, 0))
    (hc : c.1 = (2, 1)) :
    IsEmpty (PositiveTransformation (of a * of c) (of c * of a)) ∧
      ∀ {X Y : FreeMonoid (BandLetter 3)} (T : PositiveTransformation X Y), X ≠ Y →
        0 < T.chainLength := by
  constructor
  · refine ⟨fun T => ?_⟩
    exact (not_positiveEquivalent_three a c ha hc).1 T.positiveEquivalent
  · intro X Y T hXY
    rcases Nat.eq_zero_or_pos T.chainLength with h | h
    · exact absurd (T.eq_of_chainLength_eq_zero h) hXY
    · exact h

end PositiveTransformation

end BraidGroup
