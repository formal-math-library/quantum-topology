import Canon.Skein.Spider.LinearSpider
import Canon.Skein.Spider.Linear.Sanity
import Mathlib.Algebra.Star.Free
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests of the linear spider

* The scalar spiders on the A1 strand set are classified (`exists_isScalar_iff`): each of the
  axioms 1, 5, 7, 9 and 11 is seen to bind, and three near-misses are excluded.
* The twelve axioms do not give the interchange of stitch and join (`exists_not_stitch_join`).
* `LinearSpider` is compared with the predicate `LinearSpiderData.IsSpider` of the library
  (`isSpider_iff_exists_linearSpider`), which gives the tensor spider of `ℚ²` as an example, an
  additive spider over `ℤ`, and the non-spherical pivotal data as a non-example.
* Two consequences of the axioms: rotations invert each other, and the empty web is a left unit.
-/

namespace SpiderAxiomsSanity

universe u v w

open LinearSpiderSanity

/-! ### Scalar spiders -/

/-- On a constant family of web spaces, carrying a web along an equality of words does nothing. -/
theorem cast_const {R : Type} [CommRing R] {S : Type} {M : Type} [AddCommGroup M] [Module R M]
    {s t : S} (h : s = t) (u : M) :
    LinearEquiv.cast (R := R) (M := fun _ : S => M) h u = u := by
  subst h; rfl

/-- The middle stitch, applied to a web: rotate, recast, stitch, rotate back. -/
theorem midStitchOf_apply {R : Type w} [CommRing R] {S : Type u} [Monoid S] [StarMul S]
    {W : S → Type v} [∀ s, AddCommGroup (W s)] [∀ s, Module R (W s)]
    (rotate : ∀ a b : S, W (a * b) →ₗ[R] W (b * a))
    (stitch : ∀ a b : S, W (a * star a * b) →ₗ[R] W b) (b a c : S)
    (x : W (b * (a * star a * c))) :
    LinearSpider.midStitchOf R rotate stitch b a c x = rotate c b (stitch a (c * b)
      (LinearEquiv.cast (R := R) (mul_assoc (a * star a) c b) (rotate b (a * star a * c) x))) :=
  rfl

/-- The dual of a word of the A1 strand set has the same length. -/
theorem length_star (a : FreeMonoid Unit) : (star a).length = a.length :=
  List.length_reverse

/-- The word of length `n` of the A1 strand set. -/
def word (n : ℕ) : FreeMonoid Unit := FreeMonoid.ofList (List.replicate n ())

/-- The word `word n` has length `n`. -/
theorem length_word (n : ℕ) : (word n).length = n := List.length_replicate

/-- A linear spider `L` over `ℚ` on the A1 strand set whose web spaces are all the line `ℚ` is
scalar with parameters `k`, `r`, `g`, `h` when the bare strand on a word of length `m` is `g m`,
the join is `u ✶ v = k u v`, every rotation is multiplication by `r`, and the stitch `σ_{a,b}` is
multiplication by `h |a| |b|`. -/
def IsScalar (L : LinearSpider ℚ (fun _ : FreeMonoid Unit => ℚ)) (k r : ℚ) (g : ℕ → ℚ)
    (h : ℕ → ℕ → ℚ) : Prop :=
  (∀ a, L.bare a = g a.length) ∧ (∀ a b u v, L.join a b u v = k * (u * v)) ∧
    (∀ a b u, L.rotate a b u = r * u) ∧ ∀ a b u, L.stitch a b u = h a.length b.length * u

/-- The scalar linear spiders: the parameters `k`, `r`, `g`, `h` come from a linear spider exactly
when the rotation is trivial (axiom 1), `k g(0) = 1` (axiom 5), `g(m + n) = k g(m) g(n)`
(axiom 7), `h(m, n + m) k g(m) = 1` (axiom 11) and the stitches commute as in axiom 9. -/
theorem exists_isScalar_iff (k r : ℚ) (g : ℕ → ℚ) (h : ℕ → ℕ → ℚ) :
    (∃ L : LinearSpider ℚ (fun _ : FreeMonoid Unit => ℚ), IsScalar L k r g h) ↔
      r = 1 ∧ k * g 0 = 1 ∧ (∀ m n, g (m + n) = k * (g m * g n)) ∧
        (∀ m n, h m (n + m) * (k * g m) = 1) ∧
        ∀ a b c d, h a (b + d) * h c (d + (a + a + b)) = h c (d + b) * h a (b + (c + c + d)) := by
  constructor
  · rintro ⟨L, hb, hj, hr, hs⟩
    have h1 : r = 1 := by
      have := L.rotate_one_right 1 (1 : ℚ)
      rw [hr, cast_const] at this
      simpa using this
    refine ⟨h1, ?_, fun m n => ?_, fun m n => ?_, fun a b c d => ?_⟩
    · have := L.join_empty 1 (1 : ℚ)
      rw [hj, hb, cast_const] at this
      simpa using this
    · have := L.bare_mul (word m) (word n)
      simp only [cast_const, hr, hj, hb, h1, FreeMonoid.length_mul, length_star, length_word,
        one_mul] at this
      exact this
    · have := L.midStitch_bare_join (word m) (word n) (1 : ℚ)
      simp only [midStitchOf_apply, cast_const, hr, hs, hj, hb, h1, FreeMonoid.length_mul,
        length_star, length_word, one_mul, mul_one] at this
      exact this
    · have := L.stitch_midStitch (word a) (word b) (word c) (word d) (1 : ℚ)
      simp only [midStitchOf_apply, cast_const, hr, hs, h1, FreeMonoid.length_mul,
        length_star, length_word, one_mul, mul_one] at this
      exact this
  · rintro ⟨rfl, h5, h7, h11, h9⟩
    exact ⟨{ bare := fun a => g a.length
             join := fun _ _ => k • LinearMap.mul ℚ ℚ
             rotate := fun _ _ => LinearMap.id
             stitch := fun a b => h a.length b.length • LinearMap.id
             rotate_one_right := fun _ _ => by simp only [cast_const, LinearMap.id_apply]
             rotate_one_left := fun _ _ => by simp only [cast_const, LinearMap.id_apply]
             rotate_rotate_rotate := fun _ _ _ _ => by simp only [cast_const, LinearMap.id_apply]
             rotate_bare := fun _ => by simp only [cast_const, LinearMap.id_apply, length_star]
             join_assoc := fun _ _ _ u v x => by
               simp only [cast_const, LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]
               ring
             join_empty := fun _ u => by
               simp only [cast_const, LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul,
                 FreeMonoid.length_one]
               linear_combination u * h5
             rotate_join_empty := fun _ _ _ _ => by simp only [cast_const, LinearMap.id_apply]
             bare_mul := fun a b => by
               simp only [cast_const, LinearMap.id_apply, LinearMap.smul_apply,
                 LinearMap.mul_apply', smul_eq_mul, FreeMonoid.length_mul, length_star]
               exact h7 _ _
             rotate_join := fun _ _ u v => by
               simp only [LinearMap.id_apply, LinearMap.smul_apply, LinearMap.mul_apply',
                 smul_eq_mul]
               ring
             stitch_midStitch := fun a b c d x => by
               simp only [midStitchOf_apply, cast_const, LinearMap.id_apply, LinearMap.smul_apply,
                 smul_eq_mul, FreeMonoid.length_mul, length_star]
               linear_combination x * h9 a.length b.length c.length d.length
             stitch_empty := fun _ _ => by
               simp only [cast_const, LinearMap.id_apply, LinearMap.smul_apply, length_star]
             midStitch_bare_join := fun a b u => by
               simp only [midStitchOf_apply, cast_const, LinearMap.id_apply,
                 LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul, FreeMonoid.length_mul,
                 length_star]
               linear_combination u * h11 a.length b.length
             midStitch_join := fun a b c u v => by
               simp only [midStitchOf_apply, cast_const, LinearMap.id_apply,
                 LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul, FreeMonoid.length_mul,
                 length_star, Nat.add_comm c.length b.length]
               ring },
      fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ u => (one_mul u).symm, fun _ _ _ => rfl⟩

/-- A near-miss that breaks axiom 11 alone: with bare strands `1`, join the product and trivial
rotations, the stitches cannot all be multiplication by `2`, since stitching the bare strand
against a web must return the web. -/
theorem not_exists_isScalar_stitch_two :
    ¬ ∃ L : LinearSpider ℚ (fun _ : FreeMonoid Unit => ℚ),
      IsScalar L 1 1 (fun _ => 1) fun _ _ => 2 := by
  rw [exists_isScalar_iff]
  rintro ⟨-, -, -, h11, -⟩
  have := h11 0 0
  norm_num at this

/-- A near-miss that breaks axiom 7 alone: the bare strands cannot be `2` on the words of length
one and `1` on all others, with stitches their inverses, since the bare strand on a product is the
rotated join of two bare strands. -/
theorem not_exists_isScalar_bare_two :
    ¬ ∃ L : LinearSpider ℚ (fun _ : FreeMonoid Unit => ℚ),
      IsScalar L 1 1 (fun n => if n = 1 then 2 else 1) fun m _ => if m = 1 then 1 / 2 else 1 := by
  rw [exists_isScalar_iff]
  rintro ⟨-, -, h7, -, -⟩
  have := h7 1 1
  norm_num at this

/-- A near-miss that breaks axiom 9 alone: the stitch `σ_{a,∅}` cannot be multiplication by
`|a| + 1` with all other stitches trivial, since two stitches must commute. -/
theorem not_exists_isScalar_stitch_length :
    ¬ ∃ L : LinearSpider ℚ (fun _ : FreeMonoid Unit => ℚ),
      IsScalar L 1 1 (fun _ => 1) fun m n => if n = 0 then (m : ℚ) + 1 else 1 := by
  rw [exists_isScalar_iff]
  rintro ⟨-, -, -, -, h9⟩
  have := h9 1 0 2 0
  norm_num at this

/-- The loop spiders: for every `lam` there is a scalar linear spider with bare strands `1`, join
the product, and stitch `σ_{a,b}` equal to `lam` when `a` is not empty and `b` is empty, and to
`1` otherwise. -/
theorem exists_isScalar_loop (lam : ℚ) :
    ∃ L : LinearSpider ℚ (fun _ : FreeMonoid Unit => ℚ),
      IsScalar L 1 1 (fun _ => 1) fun m n => if m ≠ 0 ∧ n = 0 then lam else 1 := by
  rw [exists_isScalar_iff]
  refine ⟨rfl, by norm_num, fun _ _ => by norm_num, fun m n => ?_, fun a b c d => ?_⟩
  · by_cases hm : m = 0 <;> simp [hm]
  · by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> simp [ha, hc, and_comm]

/-- The twelve axioms do not give the interchange of stitch and join,
`σ_{a,bc}(u ✶ v) = σ_{a,b}(u) ✶ v`: it fails in a loop spider with `lam = 2`. -/
theorem exists_not_stitch_join :
    ∃ L : LinearSpider ℚ (fun _ : FreeMonoid Unit => ℚ),
      ¬ ∀ (a b c : FreeMonoid Unit) (u v : ℚ),
        L.stitch a (b * c) (LinearEquiv.cast (R := ℚ) (M := fun _ : FreeMonoid Unit => ℚ)
          (mul_assoc (a * star a) b c) (L.join (a * star a * b) c u v)) =
          L.join b c (L.stitch a b u) v := by
  obtain ⟨L, -, hj, -, hs⟩ := exists_isScalar_loop 2
  refine ⟨L, fun hsj => ?_⟩
  have := hsj (word 1) 1 (word 1) 1 1
  rw [cast_const, hs, hj, hj, hs] at this
  simp [length_word] at this

/-! ### Comparison with the spider predicate of the library -/

/-- A web of linear spider data equals the recast of another as soon as the two are `HEq`. -/
theorem eq_cast_of_heq {S : Type u} [Monoid S] [StarMul S] {R : Type w} [CommRing R]
    (D : LinearSpiderData.{u, v, w} S R) {s t : S} (h : s = t) (x : D.W t) (y : D.W s)
    (hx : HEq x y) : x = LinearEquiv.cast (R := R) (M := fun s => D.W s) h y := by
  subst h; exact eq_of_heq hx

/-- A web of linear spider data is `HEq` to another as soon as it equals its recast. -/
theorem heq_of_eq_cast {S : Type u} [Monoid S] [StarMul S] {R : Type w} [CommRing R]
    (D : LinearSpiderData.{u, v, w} S R) {s t : S} (h : s = t) (x : D.W t) (y : D.W s)
    (hx : x = LinearEquiv.cast (R := R) (M := fun s => D.W s) h y) : HEq x y := by
  subst h; exact heq_of_eq hx

/-- Linear spider data `D` satisfy the spider predicate `LinearSpiderData.IsSpider` of the library
exactly when the operations of `D` are those of a `LinearSpider`. -/
theorem isSpider_iff_exists_linearSpider {S : Type u} [Monoid S] [StarMul S] {R : Type w}
    [CommRing R] (D : LinearSpiderData.{u, v, w} S R) :
    D.IsSpider ↔ ∃ L : LinearSpider R (fun s => D.W s), L.bare = D.bare ∧ L.join = D.join ∧
      L.rotate = D.rotate ∧ L.stitch = D.stitch := by
  constructor
  · intro h
    have h' : D.toSpiderData.IsSpider := h
    exact ⟨{  bare := D.bare
              join := D.join
              rotate := D.rotate
              stitch := D.stitch
              rotate_one_right := fun a x => eq_cast_of_heq D _ _ _ (h'.rotate_one_right a x)
              rotate_one_left := fun a x => eq_cast_of_heq D _ _ _ (h'.rotate_one_left a x)
              rotate_rotate_rotate := fun a b c x =>
                eq_cast_of_heq D _ _ _ (h'.rotate_rotate_rotate a b c x)
              rotate_bare := fun a => eq_cast_of_heq D _ _ _ (h'.rotate_bare a)
              join_assoc := fun a b c x y z => eq_cast_of_heq D _ _ _ (h'.join_assoc x y z)
              join_empty := fun a x => eq_cast_of_heq D _ _ _ (h'.join_bare_one x)
              rotate_join_empty := fun a b x y =>
                eq_cast_of_heq D _ _ _ (h'.rotate_join_one a b x y)
              bare_mul := fun a b => eq_cast_of_heq D _ _ _ (h'.bare_mul a b)
              rotate_join := fun a b x y => h'.rotate_join x y
              stitch_midStitch := fun a b c d x => h'.stitch_midStitch a b c d x
              stitch_empty := fun a x => h'.stitch_one a x
              midStitch_bare_join := fun a b x => h'.midStitch_bare_join a b x
              midStitch_join := fun a b c x y => h'.midStitch_join a b c x y },
      rfl, rfl, rfl, rfl⟩
  · rintro ⟨⟨bare, join, rotate, stitch, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13⟩, rfl, rfl, rfl, rfl⟩
    exact (LinearSpiderData.isSpider_iff D).2
      { rotate_one_right := fun a x => heq_of_eq_cast D _ _ _ (h1 a x)
        rotate_one_left := fun a x => heq_of_eq_cast D _ _ _ (h2 a x)
        rotate_rotate_rotate := fun a b c x => heq_of_eq_cast D _ _ _ (h3 a b c x)
        rotate_bare := fun a => heq_of_eq_cast D _ _ _ (h4 a)
        join_assoc := fun {a b c} x y z => heq_of_eq_cast D _ _ _ (h5 a b c x y z)
        join_bare_one := fun {a} x => heq_of_eq_cast D _ _ _ (h6 a x)
        rotate_join := fun {a b} x y => h9 a b x y
        bare_mul := fun a b => heq_of_eq_cast D _ _ _ (h8 a b)
        stitch_midStitch := fun a b c d x => h10 a b c d x
        midStitch_bare_join := fun a b x => h12 a b x
        midStitch_join := fun a b c x y => h13 a b c x y
        rotate_join_one := fun a b x y => heq_of_eq_cast D _ _ _ (h7 a b x y)
        stitch_one := fun a x => h11 a x }

/-- A linear spider over the field `ℚ`, of the source's kind: the tensor spider of `ℚ²`, with web
spaces the tensor powers of `ℚ²`, join the tensor product, rotation the cyclic shift and stitch
the contraction. Its closed loop `σ_{x,∅}(β_x)` has value `2`. -/
theorem exists_linearSpider_tens :
    ∃ L : LinearSpider ℚ (fun s => tensLin.W s), L.bare = tensLin.bare ∧ L.join = tensLin.join ∧
      L.rotate = tensLin.rotate ∧ L.stitch = tensLin.stitch ∧
      (show Tens 1 from L.stitch (FreeMonoid.of ()) 1 (L.bare (FreeMonoid.of ()))) [] rfl = 2 := by
  obtain ⟨L, hb, hj, hr, hs⟩ := (isSpider_iff_exists_linearSpider tensLin).1 tensLin_isSpider
  refine ⟨L, hb, hj, hr, hs, ?_⟩
  rw [hs, hb]
  exact tensLin_loop

/-- In the tensor spider the middle stitch `σ_{b,a,c}` contracts the pair `a a*` standing between
`b` and `c`: the coordinate of `σ_{b,a,c}(x)` at a word `w` is the sum of the coordinates of `x`
at the words obtained from `w` by inserting `r` and its reverse after the first `|b|` letters. -/
theorem tens_midStitchOf_apply (b a c : FreeMonoid Unit) (x : Tens (b * (a * star a * c)))
    (w : List (Fin 2)) (hw : w.length = (b * c).length) :
    (show Tens (b * c) from LinearSpider.midStitchOf (W := fun s => tensLin.W s) ℚ
        tensLin.rotate tensLin.stitch b a c x) w hw =
      ∑ r : List.Vector (Fin 2) a.length,
        x (w.take b.length ++ (r.toList ++ (r.toList.reverse ++ w.drop b.length)))
          (by simp at hw; simp [hw, TensorWords.len_star]; omega) :=
  tensData_midStitch_apply b a c x w hw

/-- An additive spider: over `ℤ`, on the A1 strand set, all web spaces the abelian group `ℤ`, all
bare strands `1`, join the product and rotation and stitch the identity. -/
theorem exists_additive_spider :
    ∃ L : LinearSpider ℤ (fun _ : FreeMonoid Unit => ℤ), (∀ a, L.bare a = 1) ∧
      (∀ a b x y, L.join a b x y = x * y) ∧ (∀ a b x, L.rotate a b x = x) ∧
      ∀ a b x, L.stitch a b x = x := by
  obtain ⟨L, hb, hj, hr, hs⟩ :=
    (isSpider_iff_exists_linearSpider lineDataZ).1 lineDataZ_isSpider
  exact ⟨L, fun a => congrFun hb a, fun a b x y => by rw [hj]; rfl, fun a b x => by rw [hr]; rfl,
    fun a b x => by rw [hs]; rfl⟩

/-- In an additive spider the join is additive in each argument, and need not be additive on the
product of the two web spaces: `(1 + 1) ✶ (1 + 1) = 4`, while `1 ✶ 1 + 1 ✶ 1 = 2`. -/
theorem exists_additive_spider_join_not_additive :
    ∃ L : LinearSpider ℤ (fun _ : FreeMonoid Unit => ℤ),
      (∀ a b x x' y, L.join a b (x + x') y = L.join a b x y + L.join a b x' y) ∧
      (∀ a b x y y', L.join a b x (y + y') = L.join a b x y + L.join a b x y') ∧
      ¬ ∀ x x' y y' : ℤ, L.join 1 1 (x + x') (y + y') = L.join 1 1 x y + L.join 1 1 x' y' := by
  obtain ⟨L, -, hj, -, -⟩ := exists_additive_spider
  refine ⟨L, fun a b x x' y => by rw [map_add, LinearMap.add_apply],
    fun a b x y y' => map_add _ _ _, fun h => ?_⟩
  have := h 1 1 1 1
  rw [hj, hj] at this
  norm_num at this

/-- Something that is not a linear spider: the operations of the non-spherical pivotal structure
on the pointed category of the integers satisfy every axiom but the tenth, so no linear spider
has these operations. -/
theorem not_exists_linearSpider_pivotal :
    ¬ ∃ L : LinearSpider ℚ (fun s => pivotalLin.W s), L.bare = pivotalLin.bare ∧
      L.join = pivotalLin.join ∧ L.rotate = pivotalLin.rotate ∧ L.stitch = pivotalLin.stitch :=
  fun hL => pivotalLin_isPreSpider_not_isSpider.2 ((isSpider_iff_exists_linearSpider _).2 hL)

/-! ### Consequences of the axioms -/

/-- Carrying a web along two equalities of words is carrying it along their composite. -/
theorem cast_cast {R : Type w} [CommRing R] {S : Type u} {W : S → Type v}
    [∀ s, AddCommGroup (W s)] [∀ s, Module R (W s)] {s t r : S} (h : s = t) (h' : t = r)
    (x : W s) :
    LinearEquiv.cast (R := R) h' (LinearEquiv.cast (R := R) h x) =
      LinearEquiv.cast (R := R) (h.trans h') x := by
  subst h h'; rfl

section Consequences

variable {R : Type w} [CommRing R] {S : Type u} [Monoid S] [StarMul S] {W : S → Type v}
  [∀ s, AddCommGroup (W s)] [∀ s, Module R (W s)]

/-- Rotation commutes with carrying a web along an equality of the second word. -/
theorem rotate_cast (L : LinearSpider R W) (a : S) {b b' : S} (h : b = b')
    (h' : a * b = a * b') (x : W (a * b)) :
    L.rotate a b' (LinearEquiv.cast (R := R) h' x) =
      LinearEquiv.cast (R := R) (congrArg (· * a) h) (L.rotate a b x) := by
  subst h; rfl

/-- Rotating back: `ρ_{b,a} ∘ ρ_{a,b}` is the identity, by axioms 1 and 2. -/
theorem rotate_rotate (L : LinearSpider R W) (a b : S) (x : W (a * b)) :
    L.rotate b a (L.rotate a b x) = x := by
  have h := L.rotate_rotate_rotate b a 1
    (LinearEquiv.cast (R := R) (congrArg (a * ·) (one_mul b).symm) x)
  rw [rotate_cast L a (one_mul b).symm, cast_cast, L.rotate_one_left, cast_cast, cast_cast,
    rotate_cast L b (mul_one a).symm, cast_cast] at h
  exact (LinearEquiv.cast (R := R) _).injective h

/-- The empty web is a left unit as well: `1 ✶ x = x`, by axioms 1, 5 and 8. -/
theorem empty_join (L : LinearSpider R W) (a : S) (x : W a) :
    L.join (1 * star 1) a (L.bare 1) x =
      LinearEquiv.cast (R := R) (by simp only [star_one, one_mul]) x := by
  have e : (1 : S) = 1 * star 1 := by simp only [star_one, one_mul]
  rw [← L.rotate_join a (1 * star 1) x (L.bare 1), L.join_empty,
    ← cast_cast (R := R) (mul_one a).symm (congrArg (a * ·) e) x, rotate_cast L a e,
    L.rotate_one_right, cast_cast, cast_cast]

end Consequences

end SpiderAxiomsSanity
