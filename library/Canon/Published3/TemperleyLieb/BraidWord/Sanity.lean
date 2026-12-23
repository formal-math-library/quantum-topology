import Canon.JonesRep.PathModel
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.TemperleyLieb.BraidUnits
import Canon.Published3.TemperleyLieb.BraidWord
import Canon.Skein.Braid.Representation

/-!
# Tests for braid words in the Temperley–Lieb algebra

In the Temperley–Lieb algebra the letters have the values of the Temperley–Lieb representation of
the braid group, and in the path model those of its unitary representation. When the elements `e i`
satisfy the relations of the Temperley–Lieb algebra, the value of a word is a unit that depends on
the braid alone. Values of `e i` that do not satisfy them can tell apart two words of one braid.
-/

namespace Published3.TemperleyLieb.BraidWordSanity

variable {R 𝒜 : Type*} [CommRing R] [Ring 𝒜] [Algebra R 𝒜] {n : ℕ}

/-- The value of a generator. -/
theorem resolveLetter_true (a b : R) (e : Fin (n - 1) → 𝒜) (i : Fin (n - 1)) :
    resolveLetter a b e (i, true) = algebraMap R 𝒜 a + b • e i := by
  rw [resolveLetter, if_pos rfl, Algebra.algebraMap_eq_smul_one]

/-- The value of the inverse of a generator. -/
theorem resolveLetter_false (a b : R) (e : Fin (n - 1) → 𝒜) (i : Fin (n - 1)) :
    resolveLetter a b e (i, false) = algebraMap R 𝒜 b + a • e i := by
  rw [resolveLetter, if_neg Bool.false_ne_true, Algebra.algebraMap_eq_smul_one]

/-- The value of a word with two letters, in the order of the word. -/
theorem resolveWord_pair (a b : R) (e : Fin (n - 1) → 𝒜) (i j : Fin (n - 1)) :
    resolveWord a b e [(i, true), (j, false)] = (a • 1 + b • e i) * (b • 1 + a • e j) := by
  simp [resolveWord, resolveLetter]

/-- When the turn of the strands counts `-a² - a⁻²`, as for two strands joined on one side, a
crossing counts `-a⁻³` and its inverse `-a³`: the values of a curl in the Kauffman bracket. -/
theorem resolveLetter_curl {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (i : Fin (n - 1)) :
    resolveLetter a a⁻¹ (fun _ => -a ^ 2 - a⁻¹ ^ 2) (i, true) = -a⁻¹ ^ 3 ∧
      resolveLetter a a⁻¹ (fun _ => -a ^ 2 - a⁻¹ ^ 2) (i, false) = -a ^ 3 := by
  rw [resolveLetter_true, resolveLetter_false]
  constructor <;> simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] <;>
    field_simp <;> ring

/-- The values of a curl and of its mirror image for `a = 2`. -/
theorem curl_two : resolveLetter (n := 2) (2 : ℚ) (1 / 2) (fun _ => (-17 / 4 : ℚ)) (0, true) =
    -1 / 8 := by
  norm_num [resolveLetter]

/-- On three strands with `a = b = 1`, in the representation on the planar pictures from three
points to one point: the first letter of the word is the first factor. -/
theorem three_strands : resolveWord (n := 3) (1 : ℤ) 1 ![!![-2, 1; 0, 0], !![0, 0; 1, -2]]
    [(0, true), (1, true)] = !![0, -1; 1, -1] := by
  decide

/-- A straight braid has the value `1`. -/
theorem resolveWord_nil (a b : R) (e : Fin (n - 1) → 𝒜) : resolveWord a b e [] = 1 :=
  rfl

/-- Braids one after the other: the values are multiplied. -/
theorem resolveWord_append (a b : R) (e : Fin (n - 1) → 𝒜) (v w : Braid.Word n) :
    resolveWord a b e (v ++ w) = resolveWord a b e v * resolveWord a b e w := by
  simp [resolveWord]

/-- For the generators of the Temperley–Lieb algebra the letters have the values of the
Temperley–Lieb representation of the braid group. -/
theorem coe_braidRep (A : Rˣ) (i : Fin (n - 1)) :
    (_root_.TemperleyLieb.braidRep n A (_root_.BraidGroup.sigma i)).val =
        resolveLetter (A : R) ((A⁻¹ : Rˣ) : R) (_root_.TemperleyLieb.e R _ n) (i, true) ∧
      ((_root_.TemperleyLieb.braidRep n A (_root_.BraidGroup.sigma i))⁻¹).val =
        resolveLetter (A : R) ((A⁻¹ : Rˣ) : R) (_root_.TemperleyLieb.e R _ n) (i, false) := by
  have h : _root_.TemperleyLieb.braidRep n A (_root_.BraidGroup.sigma i) =
      _root_.TemperleyLieb.braidGenerator n A i :=
    PresentedGroup.toGroup.of _
  exact ⟨by rw [h]; rfl, by rw [h]; rfl⟩

/-- If the elements `e i` satisfy the relations of the Temperley–Lieb algebra for the loop value
`-a² - b²` and `a b = 1`, then the values of the words are those of a homomorphism from the braid
group to the units of the algebra. -/
theorem exists_hom {a b : R} (hab : a * b = 1) {e : Fin (n - 1) → 𝒜}
    (hsq : ∀ i, e i * e i = (-a ^ 2 - b ^ 2) • e i)
    (hadj : ∀ i j : Fin (n - 1), i.val + 1 = j ∨ j.val + 1 = i → e i * e j * e i = e i)
    (hfar : ∀ i j : Fin (n - 1), i.val + 2 ≤ j → e i * e j = e j * e i) :
    ∃ ρ : _root_.Braid.BraidGroup n →* 𝒜ˣ, ∀ w : Braid.Word n,
      (ρ (_root_.Braid.BraidGroup.mk n (FreeGroup.mk w))).val = resolveWord a b e w := by
  let u (i : Fin (n - 1)) : 𝒜ˣ := ⟨a • 1 + b • e i, b • 1 + a • e i,
    _root_.TemperleyLieb.affine_mul_inverse hab rfl (hsq i),
    _root_.TemperleyLieb.affine_mul_inverse ((mul_comm b a).trans hab) (by ring) (hsq i)⟩
  refine ⟨_root_.Braid.BraidGroup.lift u (fun i j h => Units.ext ?_)
    (fun i j h => Units.ext ?_), fun w => ?_⟩
  · simp only [u, Units.val_mul, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one,
      hfar i j h]
    module
  · exact _root_.TemperleyLieb.affine_braid hab rfl (hsq i) (hsq j) (hadj i j (Or.inl h))
      (hadj j i (Or.inr h))
  · induction w with
    | nil => simp [resolveWord, ← FreeGroup.one_eq_mk]
    | cons s w ih =>
      have hs : FreeGroup.mk (s :: w) = FreeGroup.mk [s] * FreeGroup.mk w := by
        rw [FreeGroup.mul_mk, List.singleton_append]
      rw [hs, map_mul, map_mul, Units.val_mul, ih]
      change _ = resolveLetter a b e s * resolveWord a b e w
      congr 1
      obtain ⟨i, _ | _⟩ := s
      · have h : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [h, map_inv, map_inv]
        exact congrArg (fun x : 𝒜ˣ => (x⁻¹).val) (_root_.Braid.BraidGroup.lift_σ u _ _ i)
      · exact congrArg Units.val (_root_.Braid.BraidGroup.lift_σ u _ _ i)

/-- Two words of one braid can have different values when the elements `e i` are arbitrary. -/
theorem resolveWord_ne :
    resolveWord (n := 2) (1 : ℤ) (1 : ℤ) (fun _ => (1 : ℤ)) [(0, true), (0, false)] ≠
      resolveWord (n := 2) (1 : ℤ) (1 : ℤ) (fun _ => (1 : ℤ)) [] := by
  decide

/-- In the path model of Aharonov, Jones and Landau a generator acts by `b + a E i` for their number
`a`. -/
theorem braidMatrix_eq (r n ℓ : ℕ) (i : Fin (n - 1)) : JonesRep.braidMatrix r n ℓ i =
    resolveLetter (JonesRep.kauffmanA r)⁻¹ (JonesRep.kauffmanA r)
      (fun j => (JonesRep.tl r n ℓ j).map Complex.ofReal) (i, true) := by
  rw [resolveLetter, if_pos rfl, JonesRep.braidMatrix, add_comm]

end Published3.TemperleyLieb.BraidWordSanity
