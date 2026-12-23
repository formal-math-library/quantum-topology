import Canon.Skein.Spider.CutPath

universe u v w

namespace LinearSpiderData

open Spider

variable {S : Type u} [Monoid S] [StarMul S] {R : Type w} [CommRing R]
  (D : LinearSpiderData.{u, v, w} S R) {L : S → Type u} (ι : ∀ s, L s → D.W s)
  (x : S) (src : D.W (x * x * x)) (snk : D.W (star x * star x * star x))

/-- The A2 H-web `W(x* x (x x*)*)`, taking `x x*` to `x* x`: the vertices `src` and `snk` joined by
one internal edge, `src ∘ snk ∈ W(x x x* x*)` with its last leg turned to the front.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 20, prose.
Catalogue: qt-def-h-web. -/
def hWeb : D.W (star x * x * star (x * star x)) :=
  cast (by simp only [star_mul, star_star, mul_assoc]) (D.rotate (x * x * star x) (star x)
    (cast (by simp only [mul_assoc]) (D.compose (a := x * x) (b := x) (c := star x * star x) src
      (cast (by simp only [mul_assoc]) snk))))

/-- The inverted A2 H-web `W(x x* (x* x)*)`, taking `x* x` to `x x*` (the H-web turned over, its
arrows reversed): `src ∘ snk ∈ W(x x x* x*)` with its first leg turned to the back.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 20, prose.
Catalogue: qt-def-h-web. -/
def hWebInv : D.W (x * star x * star (star x * x)) :=
  cast (by simp only [star_mul, star_star, mul_assoc]) (D.rotate x (x * (star x * star x))
    (cast (by simp only [mul_assoc]) (D.compose (a := x * x) (b := x) (c := star x * star x) src
      (cast (by simp only [mul_assoc]) snk))))

/-- The A2 H-move `w ↦ w'` at the first two endpoints `p`, `q` of a web `w ∈ W(x x* c)`, with
`w' ∈ W(x* x c)`: (1) a bare strand joining `p`, `q` (`w = β_x ✶ w₀`) is reversed; (2) an H-web
joining them (`w = hWebInv ∘ w₀`) is deleted; (3) otherwise `hWeb` is attached. The inverse is the
H-move of the same form for `x*`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 21, prose.
Catalogue: qt-def-h-move-a2-spider. -/
def IsHMove {c : S} (w : D.W (x * star x * c)) (w' : D.W (star x * x * c)) : Prop :=
  w ∈ D.webs ι _ ∧
    ((∃ w₀ ∈ D.webs ι c, w = D.join _ _ (D.bare x) w₀ ∧
        w' = cast (by rw [star_star]) (D.join _ _ (D.bare (star x)) w₀)) ∨
      (∃ w₀ ∈ D.webs ι (star x * x * c),
        w = D.compose (D.hWebInv x src snk) (cast (by rw [star_star]) w₀) ∧ w' = w₀) ∨
      ((¬ ∃ w₀ ∈ D.webs ι c, w = D.join _ _ (D.bare x) w₀) ∧
        (¬ ∃ w₀ ∈ D.webs ι (star x * x * c),
          w = D.compose (D.hWebInv x src snk) (cast (by rw [star_star]) w₀)) ∧
        w' = D.compose (D.hWeb x src snk) (cast (by rw [star_star]) w)))

variable {D ι} in
/-- An extremal cut path cutting off `s`: a minimal cut path lying beyond every minimal cut path
`q`, i.e. with a web `m` between them, `p.inner = q.inner ∘ m` and `q.outer = m ∘ p.outer` (the
maximal cut path of Lemma 6.6).
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 23, prose.
Catalogue: qt-def-core-of-a-basis-web-relative-to-a-clasp. -/
def CutPath.IsExtremal {Λ : Type*} [Preorder Λ] (wt : S → Λ) {s c : S} {y : D.W (s * c)}
    (p : D.CutPath ι s c y) : Prop :=
  p.IsMinimal wt ∧ ∀ q : D.CutPath ι s c y, q.IsMinimal wt →
    ∃ m ∈ D.webs ι (star (star q.word) * star p.word),
      p.inner = D.compose q.inner m ∧ q.outer = D.compose m p.outer

/-- `y ∈ W(t c)` is the core of `w ∈ W(s c)` relative to its front clasp `[s]`: the web beyond an
extremal cut path of `w` crossing `t`, i.e. `w` with `[s]` cut away, `[t]` the new clasp.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 23, prose.
Catalogue: qt-def-core-of-a-basis-web-relative-to-a-clasp. -/
def IsCore {Λ : Type*} [Preorder Λ] (wt : S → Λ) {s c : S} (w : D.W (s * c)) (t : S)
    (y : D.W (t * c)) : Prop :=
  ∃ p : D.CutPath ι s c w, p.IsExtremal wt ∧ p.word = t ∧ HEq p.outer y

/-- `B(c; μ)`: the cores, relative to the front clasp `[s]`, of the basis webs `B s ⊆ W(s c)`, over
all clasps `[s]` of weight `μ`; a core is recorded with its new clasp `[t]`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 23, prose.
Catalogue: qt-not-b-c-lambda-the-set-of-cores-of-weight-lambda. -/
def coresOfWeight {Λ : Type*} [Preorder Λ] (wt : S → Λ) (c : S) (B : ∀ s : S, Set (D.W (s * c)))
    (μ : Λ) : Set ((t : S) × D.W (t * c)) :=
  {y | ∃ s, wt s = μ ∧ ∃ w ∈ B s, D.IsCore ι wt w y.1 y.2}

/-- Chains of `n` H-webs attached to `W(s c)` at adjacent positions of `s`: `hWeb` turns `u x x* v`
into `u x* x v` (a unit square below the lattice path of `s`), `hWebInv` turns `u x* x v` into
`u x x* v` (a square above it, the H-web inverted with its arrows reversed).
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 23, prose (stair-step construction).
Catalogue: qt-con-stair-step-construction-of-a-basis-web-from-its-core. -/
inductive HChain (c : S) : ℕ → ((s : S) × D.W (s * c)) → ((s : S) × D.W (s * c)) → Prop
  /-- No H-web. -/
  | refl (y : (s : S) × D.W (s * c)) : HChain c 0 y y
  /-- Attach `hWeb` at `x x*`. -/
  | attach {n : ℕ} {y : (s : S) × D.W (s * c)} (u v : S) {z : D.W (u * (x * star x) * v * c)} :
      HChain c n y ⟨_, z⟩ → HChain c (n + 1) y ⟨u * (star x * x) * v, D.compose
        (D.tensor (D.tensor (D.bare u) (D.hWeb x src snk)) (D.bare v)) (cast (by rw [star_star]) z)⟩
  /-- Attach `hWebInv` at `x* x`. -/
  | attachInv {n : ℕ} {y : (s : S) × D.W (s * c)} (u v : S) {z : D.W (u * (star x * x) * v * c)} :
      HChain c n y ⟨_, z⟩ → HChain c (n + 1) y ⟨u * (x * star x) * v, D.compose
        (D.tensor (D.tensor (D.bare u) (D.hWebInv x src snk)) (D.bare v))
        (cast (by rw [star_star]) z)⟩

/-- The stair-step construction: `w' ∈ W(s' c)` is `w ∈ W(s c)` with one H-web attached in each unit
square between the lattice paths of `s` and `s'` (`x` a step right, `x*` a step down), as is below
the path of `s` and inverted above it: a chain of H-web attachments of least length.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 23, prose (stair-step construction).
Catalogue: qt-con-stair-step-construction-of-a-basis-web-from-its-core. -/
def IsStairStep (c : S) {s s' : S} (w : D.W (s * c)) (w' : D.W (s' * c)) : Prop :=
  ∃ n, D.HChain x src snk c n ⟨s, w⟩ ⟨s', w'⟩ ∧
    ∀ m (w'' : D.W (s' * c)), D.HChain x src snk c m ⟨s, w⟩ ⟨s', w''⟩ → n ≤ m

end LinearSpiderData

namespace Kuperberg

open Spider LinearSpiderData

variable {R : Type*} [CommRing R] (D : LinearSpiderData (FreeMonoid ℕ) R)
  (vtx : D.W (.ofList [1, 1, 2]))

/-- The B2/G2 H-web `W(21 (12)*)`, taking `12` to `21`: two `(1,1,2)` vertices `vtx` joined by a
type-`1` edge, `W(12 1) ∘ W(1 12) ∈ W(1212)` with its first leg turned to the back.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 26, prose.
Catalogue: qt-def-h-web-b2-and-g2-spiders. -/
def b2g2HWeb : D.W (.ofList [2, 1] * star (.ofList [1, 2])) :=
  D.rotate (.of 1) (.ofList [2, 1, 2]) (D.compose (a := .ofList [1, 2]) (b := .of 1)
    (c := .ofList [1, 2]) (D.rotate (.of 1) (.ofList [1, 2]) vtx) vtx)

/-- The B2/G2 H-web `W(12 (21)*)`, taking `21` to `12`: `W(21 1) ∘ W(1 21) ∈ W(2121)` with its last
leg turned to the front.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 26, prose.
Catalogue: qt-def-h-web-b2-and-g2-spiders. -/
def b2g2HWebInv : D.W (.ofList [1, 2] * star (.ofList [2, 1])) :=
  D.rotate (.ofList [2, 1, 2]) (.of 1) (D.compose (a := .ofList [2, 1]) (b := .of 1)
    (c := .ofList [2, 1]) (D.rotate (.ofList [1, 1]) (.of 2) vtx)
    (D.rotate (.of 1) (.ofList [1, 2]) vtx))

end Kuperberg

namespace ComplementaryLemmas

open LinearSpiderData

variable {R : Type*} [CommRing R]

/-- The vertex whose strands all have type `1`: it has four strands in the `B₂` spider and three in
the `G₂` spider. -/
inductive SingleVertex (D : LinearSpiderData (FreeMonoid ℕ) R)
  /-- The tetravalent vertex of the `B₂` spider. -/
  | b2 (X : D.W (.ofList [1, 1, 1, 1]))
  /-- The trivalent vertex of the `G₂` spider. -/
  | g2 (T : D.W (.ofList [1, 1, 1]))

variable {D : LinearSpiderData (FreeMonoid ℕ) R}

/-- The web that replaces a double edge between the first two and the last two of four strands: the
tetravalent vertex of the `B₂` spider, or the perpendicular single edge of the `G₂` spider, which
joins the last and the first strand to the two others. -/
def SingleVertex.contraction : SingleVertex D → D.W (.ofList [1, 1, 1, 1])
  | .b2 X => X
  | .g2 T => D.rotate (.ofList [1, 1, 1]) (.of 1)
      (D.compose (a := .ofList [1, 1]) (b := .of 1) (c := .ofList [1, 1]) T T)

namespace HMove

/-- The web `w` begins with `u`, and `w'` arises from it by putting `v` in the place of `u`. -/
abbrev Exchange {L : FreeMonoid ℕ → Type} (ι : ∀ s, L s → D.W s) {a a' b c : FreeMonoid ℕ}
    (u : D.W (a * b)) (v : D.W (a' * b)) (w : D.W (a * c)) (w' : D.W (a' * c)) : Prop :=
  ∃ w₀ ∈ D.webs ι (star b * c), w = D.compose u w₀ ∧ w' = D.compose v w₀

variable (vtx : D.W (.ofList [1, 1, 2])) (V : SingleVertex D) (T : D.W (.ofList [1, 1, 1]))

/-- A `Y` at endpoints `1` and `2`. -/
def y₁₂ : D.W (.ofList [1, 2] * .of 1) := D.rotate (.of 1) (.ofList [1, 2]) vtx

/-- A `Y` at endpoints `2` and `1`. -/
def y₂₁ : D.W (.ofList [2, 1] * .of 1) := D.rotate (.ofList [1, 1]) (.of 2) vtx

/-- An `H` at endpoints `1` and `2`, with a single edge and no other strand of type `2`. -/
def h₁₂ : D.W (.ofList [1, 2] * .ofList [1, 1]) :=
  D.rotate (.of 1) (.ofList [1, 2, 1])
    (D.compose (a := .ofList [1, 1]) (b := .of 1) (c := .ofList [2, 1]) T (y₁₂ vtx))

/-- An `H` at endpoints `2` and `1`, with a single edge and no other strand of type `2`. -/
def h₂₁ : D.W (.ofList [2, 1] * .ofList [1, 1]) :=
  D.rotate (.of 1) (.ofList [2, 1, 1])
    (D.compose (a := .ofList [1, 2]) (b := .of 1) (c := .ofList [1, 1]) (y₁₂ vtx) T)

/-- Endpoints `1` and `2`, the second of which ends at a vertex. -/
def v₁₂ : D.W (.ofList [1, 2] * .ofList [1, 1, 1]) :=
  D.tensor (a := .of 1) (b := .of 1) (a' := .of 2) (b' := .ofList [1, 1]) (D.bare (.of 1)) (y₂₁ vtx)

/-- Endpoints `2` and `1`, the first of which ends at a vertex. -/
def v₂₁ : D.W (.ofList [2, 1] * .ofList [1, 1, 1]) :=
  D.tensor (a := .of 2) (b := .ofList [1, 1]) (a' := .of 1) (b' := .of 1) (y₂₁ vtx) (D.bare (.of 1))

/-- The web `v₂₁` with an H-web attached to it and the double edge that this makes replaced. -/
def x₁₂ : D.W (.ofList [1, 2] * .ofList [1, 1, 1]) :=
  D.rotate (.ofList [2, 1, 1, 1]) (.of 1)
    (D.compose (a := .ofList [2, 1]) (b := .of 1) (c := .ofList [1, 1, 1]) (y₂₁ vtx)
      (D.rotate (.of 1) (.ofList [1, 1, 1]) V.contraction))

/-- The web `v₁₂` with an H-web attached to it and the double edge that this makes replaced. -/
def x₂₁ : D.W (.ofList [2, 1] * .ofList [1, 1, 1]) :=
  D.rotate (.of 1) (.ofList [2, 1, 1, 1])
    (D.compose (a := .ofList [1, 2]) (b := .of 1) (c := .ofList [1, 1, 1]) (y₁₂ vtx) V.contraction)

end HMove

end ComplementaryLemmas

namespace Kuperberg

open Spider LinearSpiderData ComplementaryLemmas ComplementaryLemmas.HMove

variable {R : Type*} [CommRing R] (D : LinearSpiderData (FreeMonoid ℕ) R)
  (vtx : D.W (.ofList [1, 1, 2]))

/-- The H-move `w ↦ w'` of the `B₂` and `G₂` spiders at the first two endpoints of the web `w`, of
type `1` and `2`. There are four exceptional cases: a `Y` at the endpoints is turned; an `H` at the
endpoints whose only strand of type `2` is one of them (in the `G₂` spider) is turned; an H-web at
the endpoints is removed; and so is one whose double edge was replaced, after the double edge is
restored. In all other cases an H-web is attached, and if this makes a double edge, it is replaced:
by a tetravalent vertex in the `B₂` spider, by a perpendicular single edge in the `G₂` spider.
Here `vtx` is the vertex with strands `1`, `1`, `2`, and `V` the vertex whose strands have type `1`,
which tells the `B₂` from the `G₂` spider. For endpoints of type `2` and `1` see `IsB2G2HMoveRev`.

See more: kuperberg-spiders p.25
See more: kuperberg-spiders p.26
Convention: the exceptional cases are those in which an attached H-web would make an elliptic face, if `w` is a basis web. -/
def IsB2G2HMove (V : SingleVertex D) {L : FreeMonoid ℕ → Type} (ι : ∀ s, L s → D.W s)
    {c : FreeMonoid ℕ} (w : D.W (.ofList [1, 2] * c)) (w' : D.W (.ofList [2, 1] * c)) : Prop :=
  let exceptional (w' : D.W (.ofList [2, 1] * c)) : Prop :=
    Exchange ι (y₁₂ vtx) (y₂₁ vtx) w w' ∨
      (∃ T, V = .g2 T ∧ Exchange ι (h₁₂ vtx T) (h₂₁ vtx T) w w') ∨
      (w' ∈ D.webs ι _ ∧ w = D.compose (b2g2HWebInv D vtx) w') ∨
      Exchange ι (x₁₂ vtx V) (v₂₁ vtx) w w'
  let replaced (w' : D.W (.ofList [2, 1] * c)) : Prop := Exchange ι (v₁₂ vtx) (x₂₁ vtx V) w w'
  w ∈ D.webs ι _ ∧ (exceptional w' ∨ (¬ ∃ w'', exceptional w'') ∧
    (replaced w' ∨ (¬ ∃ w'', replaced w'') ∧ w' = D.compose (b2g2HWeb D vtx) w))

/-- The H-move `w ↦ w'` of the `B₂` and `G₂` spiders at the first two endpoints of the web `w`, of
type `2` and `1`: the mirror image of `IsB2G2HMove`.

See more: kuperberg-spiders p.25
See more: kuperberg-spiders p.26
Convention: as for `IsB2G2HMove`. -/
def IsB2G2HMoveRev (V : SingleVertex D) {L : FreeMonoid ℕ → Type} (ι : ∀ s, L s → D.W s)
    {c : FreeMonoid ℕ} (w : D.W (.ofList [2, 1] * c)) (w' : D.W (.ofList [1, 2] * c)) : Prop :=
  let exceptional (w' : D.W (.ofList [1, 2] * c)) : Prop :=
    Exchange ι (y₂₁ vtx) (y₁₂ vtx) w w' ∨
      (∃ T, V = .g2 T ∧ Exchange ι (h₂₁ vtx T) (h₁₂ vtx T) w w') ∨
      (w' ∈ D.webs ι _ ∧ w = D.compose (b2g2HWeb D vtx) w') ∨
      Exchange ι (x₂₁ vtx V) (v₁₂ vtx) w w'
  let replaced (w' : D.W (.ofList [1, 2] * c)) : Prop := Exchange ι (v₂₁ vtx) (x₁₂ vtx V) w w'
  w ∈ D.webs ι _ ∧ (exceptional w' ∨ (¬ ∃ w'', exceptional w'') ∧
    (replaced w' ∨ (¬ ∃ w'', replaced w'') ∧ w' = D.compose (b2g2HWebInv D vtx) w))

end Kuperberg
