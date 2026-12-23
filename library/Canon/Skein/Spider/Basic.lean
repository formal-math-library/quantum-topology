/-
Spiders and pre-spiders as operations subject to laws; free pre-spiders; quotients of linear
pre-spiders by ideals.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Spiders and pre-spiders

A spider in Kuperberg's sense assigns a web space to each word of a monoid with duality.  Each word
also has a bare strand, and webs can be joined, rotated and stitched.  A spider obeys twelve laws,
a pre-spider only ten of them.  Linear pre-spiders resemble rings: there are ideals and quotients,
and the linear extension of a free pre-spider is the free linear pre-spider on the same labels.

The source does not distinguish the web spaces of equal words.  Here a web is carried from one to
the other by `cast`, and agreement of webs over equal words is stated with `HEq`.

## Main definitions

* `SpiderData` and `LinearSpiderData` hold the operations, without and with linearity.
* `SpiderData.IsPreSpider` and `SpiderData.IsSpider` state the laws.
* `SpiderData.free L` and `LinearSpiderData.free R L` are the free pre-spiders with labels `L`.
* `LinearSpiderData.Ideal` and `LinearSpiderData.quotient` are ideals and quotients by them.
* `LinearSpiderData.presented` is the linear pre-spider with given generators and relators.
-/

universe u v w

variable (S : Type u) [Monoid S] [StarMul S]

/-- The operations of a spider, on web spaces indexed by a monoid `S` of words.  The unit of `S` is
the empty word and `star` is its anti-involution.  No law is part of the structure; for these see
`SpiderData.IsPreSpider` and `SpiderData.IsSpider`.

See more: kuperberg-spiders p.9
Convention: the part defined here is the data of a spider only; the twelve laws are the separate notion `SpiderData.IsSpider`, so a spider is such data satisfying it; words form a monoid with anti-involution. -/
structure SpiderData where
  /-- The web space of a word. -/
  W (s : S) : Type v
  /-- The bare strand `β_s`, which has no vertices. -/
  bare (s : S) : W (s * star s)
  /-- The join, which puts two webs next to each other. -/
  join {a b : S} : W a → W b → W (a * b)
  /-- Rotation `ρ_{s,t}`, which moves `s` past `t`. -/
  rotate (s t : S) : W (s * t) → W (t * s)
  /-- Stitch `σ_{s,t}`, which connects `s` to the adjacent `s*`. -/
  stitch (s t : S) : W (s * star s * t) → W t

variable {S}

namespace SpiderData

variable (D : SpiderData.{u, v} S)

/-- The stitch of `t t*` in the middle of a word, between `s` and `r`.  Read from right to left, it
is the composite `σ_{s,t,r} = ρ_{r,s} σ_{t,rs} ρ_{s,tt*r}`. -/
def midStitch (s t r : S) (x : D.W (s * (t * star t * r))) : D.W (s * r) :=
  D.rotate r s <| D.stitch t (r * s) <|
    cast (congrArg D.W (mul_assoc (t * star t) r s)) <| D.rotate s (t * star t * r) x

/-- The property of being a *pre-spider*: the operations of `D` obey the spider laws numbered 1 to
5, 7 to 9, 11 and 12 by Kuperberg.  Not required are law 6, which lets a web with empty boundary
pass from face to face, and law 10, sphericality.

See more: standard textbooks
See more: kuperberg-spiders p.10
Convention: law 12 is read with the stitch `σ_{c,a*,b}` on its right-hand side and the outer rotation `ρ_{c,b}`, as our literal formal reading of the printed form does not type-check in Lean; the two laws left out are the printed 6 and 10, as on the page; webs over equal words are compared along the equality. -/
structure IsPreSpider : Prop where
  /-- Law 1 for an empty second word: `ρ_{s,∅} = id`. -/
  rotate_one_right (s : S) (x : D.W (s * 1)) : HEq (D.rotate s 1 x) x
  /-- Law 1 for an empty first word: `ρ_{∅,s} = id`. -/
  rotate_one_left (s : S) (x : D.W (1 * s)) : HEq (D.rotate 1 s x) x
  /-- Law 2, three rotations make a full turn: `ρ_{s,tr} ρ_{r,st} ρ_{t,rs} = id`. -/
  rotate_rotate_rotate (s t r : S) (x : D.W (t * (r * s))) :
    HEq
      (D.rotate s (t * r) <| cast (congrArg D.W (mul_assoc s t r)) <|
        D.rotate r (s * t) <| cast (congrArg D.W (mul_assoc r s t)) <|
          D.rotate t (r * s) x)
      x
  /-- Law 3, bare strands rotate to bare strands: `ρ_{s,s*}(β_s) = β_{s*}`. -/
  rotate_bare (s : S) :
    HEq (D.rotate s (star s) (D.bare s)) (D.bare (star s))
  /-- Law 4: the join is associative. -/
  join_assoc {a b c : S} (x : D.W a) (y : D.W b) (z : D.W c) :
    HEq (D.join (D.join x y) z) (D.join x (D.join y z))
  /-- Law 5: the empty web `β_∅` is a right unit for the join. -/
  join_bare_one {a : S} (x : D.W a) : HEq (D.join x (D.bare 1)) x
  /-- Law 7, how bare strands depend on products: `β_{st} = ρ_{s*,stt*}(β_{s*} ✶ β_t)`. -/
  bare_mul (s t : S) :
    HEq (D.bare (s * t))
      (D.rotate (star s) (s * t * star t) <|
        cast (congrArg D.W (by simp only [star_star, mul_assoc])) <|
          D.join (D.bare (star s)) (D.bare t))
  /-- Law 8, a join is turned around by rotation: `ρ_{a,b}(x ✶ y) = y ✶ x`. -/
  rotate_join {a b : S} (x : D.W a) (y : D.W b) :
    D.rotate a b (D.join x y) = D.join y x
  /-- Law 9, disjoint stitches may be made in either order:
  `σ_{s,tm} σ_{ss*t,r,m} = σ_{t,r,m} σ_{s,trr*m}`. -/
  stitch_midStitch (s t r m : S) (x : D.W (s * star s * t * (r * star r * m))) :
    D.stitch s (t * m)
        (cast (congrArg D.W (mul_assoc (s * star s) t m))
          (D.midStitch (s * star s * t) r m x)) =
      D.midStitch t r m
        (D.stitch s (t * (r * star r * m))
          (cast (congrArg D.W (mul_assoc (s * star s) t _)) x))
  /-- Law 11, a bare strand that is stitched on disappears: `σ_{s,s*,t}(β_s ✶ x) = x`. -/
  midStitch_bare_join (s t : S) (x : D.W (s * t)) :
    D.midStitch s (star s) t
      (cast (congrArg D.W <| by simp only [mul_assoc, star_star])
        (D.join (D.bare s) x)) = x
  /-- Law 12, the two views of a stitch that connects two webs:
  `σ_{t,s,r}(x ✶ y) = ρ_{r,t} σ_{r,s*,t}(ρ_{s*,r}(y) ✶ ρ_{t,s}(x))`. -/
  midStitch_join (s t r : S) (x : D.W (t * s)) (y : D.W (star s * r)) :
    D.midStitch t s r
        (cast (congrArg D.W (by simp only [mul_assoc])) (D.join x y)) =
      D.rotate r t
        (D.midStitch r (star s) t
          (cast (congrArg D.W <| by simp only [mul_assoc, star_star])
            (D.join (D.rotate (star s) r y) (D.rotate t s x))))

/-- The property of being a *spider*: the web spaces, bare strands, joins, rotations and stitches
of `D` obey all twelve laws, that is, the pre-spider laws together with laws 6 and 10.

See more: standard textbooks
See more: kuperberg-spiders p.10
Convention: law 12 is read with the stitch `σ_{c,a*,b}` on its right-hand side and the outer rotation `ρ_{c,b}`; webs over equal words are compared along the equality. -/
structure IsSpider : Prop extends IsPreSpider D where
  /-- Law 6: `ρ_{s,t}(x ✶ y) = ρ_{s,t}(x) ✶ y` whenever the boundary of `y` is empty. -/
  rotate_join_one (s t : S) (x : D.W (s * t)) (y : D.W 1) :
    HEq
      (D.rotate s t (cast (congrArg D.W (mul_one (s * t))) (D.join x y)))
      (D.join (D.rotate s t x) y)
  /-- Law 10, closing a strand to the left or to the right: `σ_{s,∅} = σ_{s*,∅} ρ_{s,s*}`. -/
  stitch_one (s : S) (x : D.W (s * star s * 1)) :
    D.stitch s 1 x =
      D.stitch (star s) 1
        (cast (congrArg D.W (by rw [star_star, mul_one]))
          (D.rotate s (star s) (cast (congrArg D.W (mul_one _)) x)))

end SpiderData

variable (L : S → Type u) in
/-- Formal expressions for compound webs.  They start from the labels in `L` and apply the spider
operations; different expressions stay different. -/
inductive SpiderTerm : S → Type u
  /-- The vertex with a given label. -/
  | label {s : S} : L s → SpiderTerm s
  /-- A bare strand, as an expression. -/
  | bare (s : S) : SpiderTerm (s * star s)
  /-- A join, as an expression. -/
  | join {a b : S} : SpiderTerm a → SpiderTerm b → SpiderTerm (a * b)
  /-- A rotation, as an expression. -/
  | rotate (s t : S) : SpiderTerm (s * t) → SpiderTerm (t * s)
  /-- A stitch, as an expression. -/
  | stitch (s t : S) : SpiderTerm (s * star s * t) → SpiderTerm t

variable (S) in
/-- Compound webs over `t` made of strands alone, there being no labels for vertices. -/
abbrev SpiderTerm.Web (t : S) : Type u :=
  SpiderTerm (fun _ : S => PEmpty) t

namespace SpiderData

/-- Evaluation of compound webs in `D`, where `κ` says which web each label stands for. -/
def compoundWeb (D : SpiderData.{u, v} S) {L : S → Type u}
    (κ : ∀ t : S, L t → D.W t) :
    {s : S} → SpiderTerm L s → D.W s
  | _, .label m => κ _ m
  | _, .bare s => D.bare s
  | _, .join p q => D.join (D.compoundWeb κ p) (D.compoundWeb κ q)
  | _, .rotate s t p => D.rotate s t (D.compoundWeb κ p)
  | _, .stitch s t p => D.stitch s t (D.compoundWeb κ p)

variable (L : S → Type u)

/-- The compound webs over `L` as spider data, with the formal operations. -/
abbrev terms : SpiderData.{u, u} S where
  W := SpiderTerm L
  bare := SpiderTerm.bare
  join := SpiderTerm.join
  rotate := SpiderTerm.rotate
  stitch := SpiderTerm.stitch

/-- The equivalence of compound webs that defines the free pre-spider.  Two of them are equivalent
when they have equal values in every pre-spider, whatever webs the labels stand for. -/
def freeSetoid (t : S) : Setoid (SpiderTerm L t) where
  r p q := ∀ (E : SpiderData.{u, u} S) (κ : ∀ s : S, L s → E.W s), E.IsPreSpider →
    E.compoundWeb κ p = E.compoundWeb κ q
  iseqv :=
    ⟨fun _ _ _ _ => rfl,
      fun e F φ hF => (e F φ hF).symm,
      fun e e' F φ hF => (e F φ hF).trans (e' F φ hF)⟩

/-- The free pre-spider `S(X, L)` on the labels `L`: compound webs modulo `SpiderData.freeSetoid`,
with the operations induced by the formal ones. -/
def free : SpiderData.{u, u} S where
  W t := Quotient (freeSetoid L t)
  bare s := Quotient.mk (freeSetoid L _) (.bare s)
  join := Quotient.map₂ SpiderTerm.join fun _ _ e _ _ e' F φ hF =>
    congrArg₂ F.join (e F φ hF) (e' F φ hF)
  rotate s t := Quotient.map (SpiderTerm.rotate s t) fun _ _ e F φ hF =>
    congrArg (F.rotate s t) (e F φ hF)
  stitch s t := Quotient.map (SpiderTerm.stitch s t) fun _ _ e F φ hF =>
    congrArg (F.stitch s t) (e F φ hF)

end SpiderData

variable (S) in
/-- The operations of a linear spider.  Web spaces are modules here, joins are bilinear maps, and
rotations and stitches are linear maps.  The laws are those of the `SpiderData` that remains when
linearity is forgotten.

See more: kuperberg-spiders p.10
Convention: the part defined here is the data of a linear spider only; the twelve laws are the separate notion `SpiderData.IsSpider` of its underlying operations, so a linear spider is such data satisfying it; any commutative ring of scalars. -/
structure LinearSpiderData (R : Type w) [CommRing R] where
  /-- The web space of a word, as a module. -/
  W (s : S) : ModuleCat.{v} R
  /-- The bare strand `β_s`, which has no vertices. -/
  bare (s : S) : W (s * star s)
  /-- The bilinear join. -/
  join (a b : S) : W a →ₗ[R] W b →ₗ[R] W (a * b)
  /-- The linear rotation `ρ_{s,t}`. -/
  rotate (s t : S) : W (s * t) →ₗ[R] W (t * s)
  /-- The linear stitch `σ_{s,t}`. -/
  stitch (s t : S) : W (s * star s * t) →ₗ[R] W t

variable (R : Type w) [CommRing R]

/-- The linear extension of `D` over `R`.  Its web space at `t` consists of the formal combinations
of webs in `D.W t`; the operations are extended linearly, and the join bilinearly. -/
noncomputable def SpiderData.linearExtension
    (D : SpiderData.{u, v} S) : LinearSpiderData.{u, max v w, w} S R where
  W t := ModuleCat.of R (D.W t →₀ R)
  bare s := Finsupp.single (D.bare s) 1
  join _ _ := Finsupp.linearCombination R fun p => Finsupp.lmapDomain R R (D.join p)
  rotate s t := Finsupp.lmapDomain R R (D.rotate s t)
  stitch s t := Finsupp.lmapDomain R R (D.stitch s t)

namespace LinearSpiderData

variable {R}
variable (D : LinearSpiderData.{u, v, w} S R)

/-- The spider data underlying linear spider data, without the module structures.

See more: kuperberg-spiders p.10
Convention: the part defined here is the passage from linear spider data to the underlying spider data; the laws are the separate notion `SpiderData.IsSpider`, asked of the result. -/
abbrev toSpiderData :
    SpiderData.{u, v} S where
  W t := D.W t
  bare := LinearSpiderData.bare D
  join {s t} p q := D.join s t p q
  rotate s t := D.rotate s t
  stitch s t := D.stitch s t

/-- An *ideal* of a linear pre-spider: a family of submodules, one in each web space, that is closed
under rotation and stitch and contains every join in which at least one factor belongs to it.

See more: standard textbooks
See more: kuperberg-spiders p.11
Convention: join with an arbitrary web is asked on both sides; only the operations enter the definition, so it is stated for linear operations over any commutative ring. -/
structure Ideal where
  /-- The members of the ideal over a given word. -/
  carrier (t : S) : Submodule R (D.W t)
  /-- Rotations of members are members. -/
  rotate_mem : ∀ {a b : S} {x},
    x ∈ carrier (a * b) → D.rotate a b x ∈ carrier (b * a)
  /-- Stitches of members are members. -/
  stitch_mem : ∀ {a b : S} {x},
    x ∈ carrier (a * star a * b) → D.stitch a b x ∈ carrier b
  /-- Members absorb joins with any web on their right. -/
  join_mem_left : ∀ {a b : S} {x} (y : D.W b),
    x ∈ carrier a → D.join a b x y ∈ carrier (a * b)
  /-- Members absorb joins with any web on their left. -/
  join_mem_right : ∀ {a b : S} {y} (x : D.W a),
    y ∈ carrier b → D.join a b x y ∈ carrier (a * b)

/-- The ideal of those webs that lie in every ideal of the set `𝒦`. -/
def Ideal.sInf (𝒦 : Set D.Ideal) : D.Ideal where
  carrier t := ⨅ K : 𝒦, K.1.carrier t
  rotate_mem hx := (Submodule.mem_iInf _).mpr fun J =>
    J.1.rotate_mem ((Submodule.mem_iInf _).mp hx J)
  stitch_mem hx := (Submodule.mem_iInf _).mpr fun J =>
    J.1.stitch_mem ((Submodule.mem_iInf _).mp hx J)
  join_mem_left y hx := (Submodule.mem_iInf _).mpr fun J =>
    J.1.join_mem_left y ((Submodule.mem_iInf _).mp hx J)
  join_mem_right x hy := (Submodule.mem_iInf _).mpr fun J =>
    J.1.join_mem_right x ((Submodule.mem_iInf _).mp hy J)

/-- The ideal generated by a family `T` of sets of webs, one set over each word. -/
def idealSpan
    (T : ∀ t : S, Set (D.W t)) : D.Ideal :=
  Ideal.sInf D {K | ∀ t, T t ⊆ K.carrier t}

/-- The quotient of linear spider data by an ideal `I`, formed in each web space separately, with
the induced operations. -/
def quotient
    (I : D.Ideal) : LinearSpiderData.{u, v, w} S R where
  W t := ModuleCat.of R (D.W t ⧸ I.carrier t)
  bare s := Submodule.Quotient.mk (D.bare s)
  join s t := ((D.join s t).compr₂ (I.carrier (s * t)).mkQ).liftQ₂
    (I.carrier s) (I.carrier t)
    (fun _ hx => LinearMap.mem_ker.mpr <| LinearMap.ext fun y =>
      (Submodule.Quotient.mk_eq_zero _).mpr (I.join_mem_left y hx))
    (fun _ hy => LinearMap.mem_ker.mpr <| LinearMap.ext fun x =>
      (Submodule.Quotient.mk_eq_zero _).mpr (I.join_mem_right x hy))
  rotate s t := Submodule.mapQ _ _ (D.rotate s t) fun _ hx => I.rotate_mem hx
  stitch s t := Submodule.mapQ _ _ (D.stitch s t) fun _ hx => I.stitch_mem hx

variable (R)

/-- Formal linear combinations of compound webs over `L`: the operations are extended linearly and
no law is imposed. -/
noncomputable abbrev termData (L : S → Type u) : LinearSpiderData.{u, max u w, w} S R :=
  SpiderData.linearExtension R (SpiderData.terms L)

/-- The *free linear pre-spider* generated by the labels `L`.  Its webs over a word are the formal
linear combinations of the webs of the free pre-spider `S(X, L)` over that word, and its operations
are those of `S(X, L)` extended linearly.

See more: standard textbooks
See more: kuperberg-spiders p.11
Convention: by the compound web principle the webs of `S(X, L)` are the compound webs up to equality in every pre-spider; the strand set is any monoid with anti-involution, so the free monoid on `X` is a case, and the coefficients form any commutative ring. -/
noncomputable def free (L : S → Type u) : LinearSpiderData.{u, max u w, w} S R :=
  SpiderData.linearExtension R (SpiderData.free L)

/-- A label `x`, seen as a web of the free linear pre-spider: the single vertex marked `x`, taken
with coefficient one. -/
noncomputable def generator {L : S → Type u} {s : S} (x : L s) :
    (free R L).W s :=
  Finsupp.single (Quotient.mk (SpiderData.freeSetoid L s) (SpiderTerm.label x)) 1

/-- Presentation by generators and relators: the free linear pre-spider on `L`, divided by the
smallest ideal that contains every web in `T`. -/
noncomputable def presented (L : S → Type u)
    (T : ∀ a, Set ((free R L).W a)) : LinearSpiderData.{u, max u w, w} S R :=
  quotient (free R L) <| idealSpan (free R L) T

end LinearSpiderData
