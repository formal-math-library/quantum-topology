import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Linear and additive spiders

Kuperberg's spiders, in their linear form: web spaces `W s` indexed by the words `s` of a strand
monoid with duality, a bare strand in each `W (a * star a)`, and the operations join, rotation and
stitch, subject to the twelve spider axioms.

## Main definitions

* `LinearSpider R W`: the structure of a linear spider over the commutative ring `R` on a family
  `W` of `R`-modules indexed by a monoid with an anti-involution. For `R = ℤ` this is an additive
  spider.
* `LinearSpider.midStitchOf`: the stitch in the middle of a word, built from a rotation and a
  stitch.

## Implementation notes

The source identifies the web spaces of equal words, such as `W ((a * b) * c)` and
`W (a * (b * c))`, without a word. Here these identifications are written: `LinearEquiv.cast h`
reads a web of `W s` as a web of `W t` along `h : s = t`.
-/

universe u v w

/-- The stitch in the middle of a word: for a rotation `ρ` and a stitch `σ` on the web spaces `W`,
the map `σ_{b,a,c} = ρ_{c,b} ∘ σ_{a,cb} ∘ ρ_{b,aa*c}` from `W (b a a* c)` to `W (b c)`, which
stitches the pair `a a*` standing between `b` and `c`. The word `b a a* c` is bracketed as
`b * (a * star a * c)`. -/
def LinearSpider.midStitchOf (R : Type w) [CommRing R] {S : Type u} [Monoid S] [StarMul S]
    {W : S → Type v} [∀ s, AddCommGroup (W s)] [∀ s, Module R (W s)]
    (rotate : ∀ a b : S, W (a * b) →ₗ[R] W (b * a))
    (stitch : ∀ a b : S, W (a * star a * b) →ₗ[R] W b) (b a c : S) :
    W (b * (a * star a * c)) →ₗ[R] W (b * c) :=
  rotate c b ∘ₗ stitch a (c * b) ∘ₗ
    (LinearEquiv.cast (R := R) (M := W) (mul_assoc (a * star a) c b)).toLinearMap ∘ₗ
      rotate b (a * star a * c)

/-- A linear spider over a commutative ring `R`, on web spaces `W s` indexed by the words `s` of
a strand set `S`: a monoid, with unit the empty word, and an anti-involution `star`, the duality.
The web spaces are `R`-modules. The data are a bare strand `β_a` in `W (a a*)` for every word `a`,
a bilinear join `u ✶ v` from `W a` and `W b` to `W (a b)`, a linear rotation `ρ_{a,b}` from
`W (a b)` to `W (b a)` and a linear stitch `σ_{a,b}` from `W (a a* b)` to `W b`; the empty web is
`1 = β_∅`. They satisfy the twelve axioms of a spider, the fields below, written with the middle
stitch `σ_{b,a,c}` of `LinearSpider.midStitchOf`.

The case `R = ℤ` is an additive spider: each `W s` is an abelian group, the rotations and the
stitches are group homomorphisms and the join is biadditive. For `R` a field this is a linear
spider in the sense of the source; the definition allows any commutative ring.

See more: kuperberg-spiders p.9
See more: kuperberg-spiders p.10
Convention: `W (a a* b)` is `W (a * star a * b)`. Equal words have equal web spaces, and
`LinearEquiv.cast h` carries a web along an equality `h` of words. Axiom 12 is read with the
middle stitch `σ_{c,a*,b}` on its right-hand side and the outer rotation `ρ_{c,b}`, as on the
page. -/
structure LinearSpider (R : Type w) [CommRing R] {S : Type u} [Monoid S] [StarMul S]
    (W : S → Type v) [∀ s, AddCommGroup (W s)] [∀ s, Module R (W s)] where
  /-- The bare strand `β_a` on the word `a`, a web with boundary `a a*`. -/
  bare (a : S) : W (a * star a)
  /-- The join `u ✶ v` of two webs, bilinear. -/
  join : ∀ a b : S, W a →ₗ[R] W b →ₗ[R] W (a * b)
  /-- The rotation `ρ_{a,b}`, which moves the part `a` of the boundary behind `b`. -/
  rotate : ∀ a b : S, W (a * b) →ₗ[R] W (b * a)
  /-- The stitch `σ_{a,b}`, which joins the leading pair `a a*` of the boundary. -/
  stitch : ∀ a b : S, W (a * star a * b) →ₗ[R] W b
  /-- Axiom 1, first half: `ρ_{a,∅}` is the identity. -/
  rotate_one_right (a : S) (u : W (a * 1)) :
    rotate a 1 u = LinearEquiv.cast (R := R) ((mul_one a).trans (one_mul a).symm) u
  /-- Axiom 1, second half: `ρ_{∅,a}` is the identity. -/
  rotate_one_left (a : S) (u : W (1 * a)) :
    rotate 1 a u = LinearEquiv.cast (R := R) ((one_mul a).trans (mul_one a).symm) u
  /-- Axiom 2: `ρ_{a,bc} ∘ ρ_{c,ab} ∘ ρ_{b,ca}` is the identity. -/
  rotate_rotate_rotate (a b c : S) (u : W (b * (c * a))) :
    rotate a (b * c) (LinearEquiv.cast (R := R) (mul_assoc a b c)
      (rotate c (a * b) (LinearEquiv.cast (R := R) (mul_assoc c a b) (rotate b (c * a) u)))) =
      LinearEquiv.cast (R := R) (mul_assoc b c a).symm u
  /-- Axiom 3: `ρ_{a,a*}(β_a) = β_{a*}`. -/
  rotate_bare (a : S) :
    rotate a (star a) (bare a) =
      LinearEquiv.cast (R := R) (congrArg (star a * ·) (star_star a)) (bare (star a))
  /-- Axiom 4: `(u ✶ v) ✶ x = u ✶ (v ✶ x)`. -/
  join_assoc (a b c : S) (u : W a) (v : W b) (x : W c) :
    join (a * b) c (join a b u v) x =
      LinearEquiv.cast (R := R) (mul_assoc a b c).symm (join a (b * c) u (join b c v x))
  /-- Axiom 5: `u ✶ 1 = u`, where `1 = β_∅` is the empty web. -/
  join_empty (a : S) (u : W a) :
    join a (1 * star 1) u (bare 1) =
      LinearEquiv.cast (R := R) (by simp only [star_one, mul_one]) u
  /-- Axiom 6: `ρ_{a,b}(u ✶ v) = ρ_{a,b}(u) ✶ v` for a web `v` without boundary. -/
  rotate_join_empty (a b : S) (u : W (a * b)) (v : W 1) :
    rotate a b (LinearEquiv.cast (R := R) (mul_one (a * b)) (join (a * b) 1 u v)) =
      LinearEquiv.cast (R := R) (mul_one (b * a)) (join (b * a) 1 (rotate a b u) v)
  /-- Axiom 7: `β_{ab} = ρ_{a*,abb*}(β_{a*} ✶ β_b)`. -/
  bare_mul (a b : S) :
    bare (a * b) = LinearEquiv.cast (R := R) (by simp only [star_mul, mul_assoc])
      (rotate (star a) (a * b * star b) (LinearEquiv.cast (R := R)
        (by simp only [star_star, mul_assoc])
        (join (star a * star (star a)) (b * star b) (bare (star a)) (bare b))))
  /-- Axiom 8: `ρ_{a,b}(u ✶ v) = v ✶ u`. -/
  rotate_join (a b : S) (u : W a) (v : W b) : rotate a b (join a b u v) = join b a v u
  /-- Axiom 9: `σ_{a,bd} ∘ σ_{aa*b,c,d} = σ_{b,c,d} ∘ σ_{a,bcc*d}`. -/
  stitch_midStitch (a b c d : S) (x : W (a * star a * b * (c * star c * d))) :
    stitch a (b * d) (LinearEquiv.cast (R := R) (mul_assoc (a * star a) b d)
      (LinearSpider.midStitchOf R rotate stitch (a * star a * b) c d x)) =
      LinearSpider.midStitchOf R rotate stitch b c d (stitch a (b * (c * star c * d))
        (LinearEquiv.cast (R := R) (mul_assoc (a * star a) b (c * star c * d)) x))
  /-- Axiom 10: `σ_{a,∅} = σ_{a*,∅} ∘ ρ_{a,a*}`. -/
  stitch_empty (a : S) (u : W (a * star a * 1)) :
    stitch a 1 u = stitch (star a) 1 (LinearEquiv.cast (R := R)
      (by simp only [star_star, mul_one])
      (rotate a (star a) (LinearEquiv.cast (R := R) (mul_one (a * star a)) u)))
  /-- Axiom 11: `σ_{a,a*,b}(β_a ✶ u) = u`. -/
  midStitch_bare_join (a b : S) (u : W (a * b)) :
    LinearSpider.midStitchOf R rotate stitch a (star a) b (LinearEquiv.cast (R := R)
      (by simp only [star_star, mul_assoc])
      (join (a * star a) (a * b) (bare a) u)) = u
  /-- Axiom 12: `σ_{b,a,c}(u ✶ v) = ρ_{c,b}(σ_{c,a*,b}(ρ_{a*,c}(v) ✶ ρ_{b,a}(u)))` for `u` in
  `W (b a)` and `v` in `W (a* c)`. -/
  midStitch_join (a b c : S) (u : W (b * a)) (v : W (star a * c)) :
    LinearSpider.midStitchOf R rotate stitch b a c (LinearEquiv.cast (R := R)
      (by simp only [mul_assoc])
      (join (b * a) (star a * c) u v)) =
      rotate c b (LinearSpider.midStitchOf R rotate stitch c (star a) b (LinearEquiv.cast (R := R)
        (by simp only [star_star, mul_assoc])
        (join (c * star a) (a * b) (rotate (star a) c v) (rotate b a u))))
