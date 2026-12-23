import Canon.Skein.Spider.Clasp

universe u v w

namespace LinearSpiderData

open Spider

variable {S : Type u} [Monoid S] [StarMul S] {R : Type w} [CommRing R]
  (D : LinearSpiderData.{u, v, w} S R) {L : S → Type u} (ι : ∀ s, L s → D.W s)

/-- The webs of `W(s)`: values of compound webs (planar composites of bare strands and generators
`ι`), not arbitrary vectors.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4.1, p. 17, prose.
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
def webs (s : S) : Set (D.W s) := Set.range (D.toSpiderData.compoundWeb ι (s := s))

/-- A cut path of `x ∈ W(s c)` cutting off `s`: the word `t` it crosses (read as `s`), webs
`y ∈ W(s t*)` on the side of `s` and `z ∈ W(t** c)` beyond, with `x = y ∘ z`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4.1, p. 17, prose.
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
structure CutPath (s c : S) (x : D.W (s * c)) where
  /-- The crossed word. -/ word : S
  /-- The web on the side of `s`. -/ inner : D.W (s * star word)
  /-- The web beyond the path. -/ outer : D.W (star (star word) * c)
  (inner_mem : inner ∈ D.webs ι _) (outer_mem : outer ∈ D.webs ι _)
  eq_compose : x = D.compose inner outer

variable {D ι} in
/-- The weight `wt(t)` of a cut path crossing the word `t`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4.1, p. 17, prose.
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
def CutPath.weight {Λ : Type*} (wt : S → Λ) {s c : S} {x : D.W (s * c)}
    (p : D.CutPath ι s c x) : Λ := wt p.word

/-- The clasp `[s]` at the front of `x ∈ W(s c)` is non-convex: every cut path cutting it off has
weight `≥ wt(s)` (other clasps are rotated to the front).
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4.1, p. 17, prose.
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
def IsNonConvex {Λ : Type*} [Preorder Λ] (wt : S → Λ) (s c : S) (x : D.W (s * c)) : Prop :=
  ∀ p : D.CutPath ι s c x, wt s ≤ p.weight wt

variable {D ι} in
/-- A cut path is minimal: its weight is minimal among those of the cut paths with the same
endpoints (cutting off the same `s` of the same web).
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4.1, p. 17, prose.
Catalogue: qt-def-minimal-cut-path-and-minimal-cut-weight. -/
def CutPath.IsMinimal {Λ : Type*} [Preorder Λ] (wt : S → Λ) {s c : S} {x : D.W (s * c)}
    (p : D.CutPath ι s c x) : Prop :=
  MinimalFor (fun _ => True) (fun q : D.CutPath ι s c x => q.weight wt) p

/-- `μ` is the minimal cut weight of `x` at `s`: a minimal cut path exists and all have weight `μ`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4.1, p. 17, prose.
Catalogue: qt-def-minimal-cut-path-and-minimal-cut-weight. -/
def IsMinimalCutWeight {Λ : Type*} [Preorder Λ] (wt : S → Λ) (s c : S) (x : D.W (s * c))
    (μ : Λ) : Prop :=
  (∃ p : D.CutPath ι s c x, p.IsMinimal wt) ∧
    ∀ p : D.CutPath ι s c x, p.IsMinimal wt → p.weight wt = μ

/-- `f ⊗ g ∈ W(a a' (b b')*)`: `f ∈ W(a b*)` and `g ∈ W(a' b'*)` side by side.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 17-18, prose.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider. -/
def tensor {a b a' b' : S} (f : D.W (a * star b)) (g : D.W (a' * star b')) :
    D.W (a * a' * star (b * b')) :=
  cast (congrArg (fun s => (D.W s : Type v)) (by simp only [star_mul, mul_assoc]))
    (D.rotate (a' * star b' * star b) a (cast (congrArg (fun s => (D.W s : Type v))
      (by simp only [mul_assoc])) (D.join _ _ g (D.rotate a (star b) f))))

/-- `v ∈ W(h (f h')*)` glued along `h'` to `w ∈ W(h' e b*)`: `(f ⊗ w) ∘ (v ⊗ e) ∈ W(h e (f b)*)`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 18, prose.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-g2-spider. -/
def glue {h f h' e b : S} (v : D.W (h * star (f * h'))) (w : D.W (h' * e * star b)) :
    D.W (h * e * star (f * b)) :=
  D.compose (D.tensor v (D.bare e)) (cast (congrArg (fun s => (D.W s : Type v))
    (by simp only [star_star, mul_assoc])) (D.tensor (D.bare f) w))

variable {P : Type*} (tile : P → (a : S) × (b : S) × D.W (a * star b))

/-- The strip of pieces with tiles `W(aᵢ bᵢ*)` side by side, in `W(a₁⋯aₙ (b₁⋯bₙ)*)`; empty: `β_∅`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 17-18, prose.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider. -/
def stripWeb : (l : List P) →
    D.W ((l.map fun τ => (tile τ).1).prod * star (l.map fun τ => (tile τ).2.1).prod)
  | [] => D.bare 1
  | τ :: l => D.tensor (tile τ).2.2 (stripWeb l)

/-- A cut path through pieces (crossed strands, vertices or strands it passes through): a strip
between two transverse paths, `x = y ∘ (strip ∘ z)` for webs `y` (side of `s`) and `z`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 17-18, prose.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 18, prose.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider,
  qt-def-cut-path-and-its-weight-for-the-clasped-g2-spider. -/
structure StripCutPath (s c : S) (x : D.W (s * c)) where
  /-- The pieces met, in order. -/ pieces : List P
  /-- The web on the side of `s`. -/ inner : D.W (s * star (pieces.map fun τ => (tile τ).1).prod)
  /-- The web beyond the strip. -/
  outer : D.W (star (star (pieces.map fun τ => (tile τ).2.1).prod) * c)
  (inner_mem : inner ∈ D.webs ι _) (outer_mem : outer ∈ D.webs ι _)
  eq_compose : x = D.compose inner (cast (congrArg (fun s => (D.W s : Type v))
    (by rw [star_star])) (D.compose (D.stripWeb tile pieces) outer))

variable {D ι tile} in
/-- The weight of a cut path through pieces: the sum of its pieces' weights.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 17-18, prose.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 18, prose.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider,
  qt-def-cut-path-and-its-weight-for-the-clasped-g2-spider. -/
def StripCutPath.weight {Λ : Type*} [AddCommMonoid Λ] (pw : P → Λ) {s c : S} {x : D.W (s * c)}
    (p : D.StripCutPath ι tile s c x) : Λ := (p.pieces.map pw).sum

/-- A vertex web: a generator `ι l` turned by rotations `ρ_{a,b}`, i.e. a generator vertex read
from any of its legs (a compound web, in general not itself a value of `ι`).
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 18, prose.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 22, prose (in the proof of Lemma 6.5).
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-g2-spider,
  qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
inductive IsVertexWeb : {s : S} → D.W s → Prop
  /-- A generator. -/
  | gen {s : S} (l : L s) : IsVertexWeb (ι s l)
  /-- A vertex web rotated by `ρ_{a,b}`. -/
  | rotate {a b : S} {v : D.W (a * b)} : IsVertexWeb v → IsVertexWeb (D.rotate a b v)

/-- A comb `Comb h e f`: a chain of vertex webs (generators up to rotation) entered by `h`, left by
`e`, with legs `f = f₁⋯fₙ` to one side; `cup e` has no vertex. Consecutive vertices are joined by
a nonempty word `h' ≠ 1`, the face-side strand they share.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 22, prose (in the proof of Lemma 6.5).
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
inductive Comb : S → S → S → Type (max u v)
  /-- No vertex: `e*` joined directly to `e`. -/
  | cup (e : S) : Comb (star e) e 1
  /-- A vertex web `v ∈ W(h (f h')*)` followed by a comb entered by a nonempty `h'`. -/
  | cons {h f h' e b : S} (v : D.W (h * star (f * h'))) (hv : D.IsVertexWeb ι v) (hh' : h' ≠ 1)
      (rest : Comb h' e b) : Comb h e (f * b)

variable {D ι}

/-- The web `W(h e f*)` of a comb.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 22, prose (in the proof of Lemma 6.5).
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
def Comb.web : {h e b : S} → D.Comb ι h e b → D.W (h * e * star b)
  | _, _, _, .cup e => cast (congrArg (fun s => (D.W s : Type v))
      (by simp only [star_star, star_one, mul_one])) (D.bare (star e))
  | _, _, _, .cons v _ _ rest => D.glue v rest.web

/-- The number of vertices of a comb.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 22, prose (in the proof of Lemma 6.5).
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
def Comb.length : {h e b : S} → D.Comb ι h e b → ℕ
  | _, _, _, .cup _ => 0
  | _, _, _, .cons _ _ _ rest => rest.length + 1

variable (D ι) in
/-- The boundary arc between adjacent endpoints `e₁`, `e₂` of `x ∈ W(e₁ e₂ c)`: the comb of vertices
connecting `e₁` to `e₂` (bounding the face between them) and the rest of `x`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 22, prose (in the proof of Lemma 6.5).
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
structure BoundaryArc (e₁ e₂ c : S) (x : D.W (e₁ * e₂ * c)) where
  /-- The legs of the comb. -/ legs : S
  /-- The vertices connecting `e₁` to `e₂`. -/ comb : D.Comb ι e₁ e₂ legs
  /-- The rest of the web. -/ rest : D.W (star (star legs) * c)
  rest_mem : rest ∈ D.webs ι _
  eq_compose : x = D.compose comb.web rest

/-- The exterior curvature `180° - n·60°` (degrees) of a boundary arc with `n` vertices.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 22, prose (in the proof of Lemma 6.5).
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
def BoundaryArc.exteriorCurvature {e₁ e₂ c : S} {x : D.W (e₁ * e₂ * c)}
    (α : D.BoundaryArc ι e₁ e₂ c x) : ℤ := 180 - 60 * α.comb.length

end LinearSpiderData

namespace Kuperberg

open Spider LinearSpiderData

variable {R : Type*} [CommRing R]

/-- The A2 weight `nλ₁ + kλ₂` of a cut path: `n` strands cross towards the clasp (`+`), `k` away
(`-`). The crossed word is read in signs by `σ`, which carries the duality of `S` to the A2 duality
(reverse and flip every sign, `(+--++)* = --++-`), so a strand reading `+` on the clasp side of the
path contributes `-`. Mathlib's `star` on `FreeMonoid ℤˣ` only reverses: it is not the A2 duality.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4.1, p. 17, prose.
See more: Kuperberg, Spiders for rank 2 Lie algebras, §4, p. 11, prose (the duality of sign strings).
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
def a2CutWeight {S : Type u} [Monoid S] [StarMul S] (σ : S →* FreeMonoid ℤˣ)
    (_hσ : ∀ a, σ (star a) = FreeMonoid.reverse (FreeMonoid.map (-·) (σ a)))
    {D : LinearSpiderData S R} {L : S → Type u} {ι : ∀ s, L s → D.W s} {s c : S}
    {x : D.W (s * c)} (p : D.CutPath ι s c x) : A2Weight :=
  a2Weight (FreeMonoid.toList (σ p.word))

/-- A B2 cut path piece: a crossed strand `ℓ`, or a diagonally bisected tetravalent vertex
(`turned`: which adjacent leg pair lies on the clasp side).
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 17-18, prose.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider. -/
inductive B2CutPiece
  | strand (ℓ : ℕ)
  | bisect (turned : Bool)

/-- The tile of a B2 piece: the bare strand, or the tetravalent vertex `X ∈ W(1111) = W(11 (11)*)`,
turned by one leg for the other diagonal.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 17-18, prose.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider. -/
def b2CutTile (D : LinearSpiderData (FreeMonoid ℕ) R) (X : D.W (.ofList [1, 1, 1, 1])) :
    B2CutPiece → (a : FreeMonoid ℕ) × (b : FreeMonoid ℕ) × D.W (a * star b)
  | .strand ℓ => ⟨.of ℓ, .of ℓ, D.bare _⟩
  | .bisect false => ⟨.ofList [1, 1], .ofList [1, 1], X⟩
  | .bisect true => ⟨.ofList [1, 1], .ofList [1, 1], D.rotate (.of 1) (.ofList [1, 1, 1]) X⟩

/-- The B2 weight of a piece: `λ₁` (crossed `1`), `λ₂` (crossed `2`; bisected vertex); a cut path
thus weighs `nλ₁ + (k + k')λ₂`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 17-18, prose.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider. -/
def b2CutPieceWeight : B2CutPiece → B2Weight
  | .strand ℓ => ![if ℓ = 1 then 1 else 0, if ℓ = 2 then 1 else 0]
  | .bisect _ => ![0, 1]

/-- A G2 cut path piece: a crossed strand `ℓ`, or a contained type-`1` strand joining vertex webs
(generators up to rotation) `v₁ ∈ W(a₁ (b₁ 1)*)`, `v₂ ∈ W(1 a₂ b₂*)` (legs `a₁ a₂` on the clasp
side, `b₁ b₂` beyond).
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 18, prose.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-g2-spider. -/
inductive G2CutPiece (D : LinearSpiderData (FreeMonoid ℕ) R) {L : FreeMonoid ℕ → Type}
    (ι : ∀ s, L s → D.W s) : Type _
  | strand (ℓ : ℕ)
  | contain {a₁ b₁ a₂ b₂ : FreeMonoid ℕ} (v₁ : D.W (a₁ * star (b₁ * .of 1)))
      (v₂ : D.W (.of 1 * a₂ * star b₂)) (h₁ : D.IsVertexWeb ι v₁) (h₂ : D.IsVertexWeb ι v₂)

/-- The tile of a G2 piece: the bare strand, or the vertices glued along the contained strand.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 18, prose.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-g2-spider. -/
def g2CutTile {D : LinearSpiderData (FreeMonoid ℕ) R} {L : FreeMonoid ℕ → Type}
    {ι : ∀ s, L s → D.W s} :
    G2CutPiece D ι → (a : FreeMonoid ℕ) × (b : FreeMonoid ℕ) × D.W (a * star b)
  | .strand ℓ => ⟨.of ℓ, .of ℓ, D.bare _⟩
  | .contain (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) v₁ v₂ _ _ =>
      ⟨a₁ * a₂, b₁ * b₂, D.glue v₁ v₂⟩

/-- The G2 weight of a piece: `λ₁` (crossed `1`), `λ₂` (crossed `2`; contained `1`); a cut path
thus weighs `nλ₁ + (k + k')λ₂`.
See more: Kuperberg, Spiders for rank 2 Lie algebras, p. 18, prose.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-g2-spider. -/
def g2CutPieceWeight {D : LinearSpiderData (FreeMonoid ℕ) R} {L : FreeMonoid ℕ → Type}
    {ι : ∀ s, L s → D.W s} : G2CutPiece D ι → G2Weight
  | .strand ℓ => ![if ℓ = 1 then 1 else 0, if ℓ = 2 then 1 else 0]
  | .contain .. => ![0, 1]

end Kuperberg
