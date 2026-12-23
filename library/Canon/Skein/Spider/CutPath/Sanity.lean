import Canon.Skein.Spider.CutPath
import Mathlib.Tactic.FinCases

namespace Spider.CutPathSanity

open Spider LinearSpiderData Kuperberg CartanMatrix

/-- The scalar spider over `R`. -/
abbrev scalar (S : Type) [Monoid S] [StarMul S] (R : Type) [CommRing R] :
    LinearSpiderData.{0, 0, 0} S R where
  W _ := ModuleCat.of R R
  bare _ := (1 : R)
  join _ _ := LinearMap.mul R R
  rotate _ _ := LinearMap.id
  stitch _ _ := LinearMap.id

/-- Words counted by length: `Multiplicative ℕ`. -/
abbrev M₁ : Type := Multiplicative ℕ

/-- The trivial duality on `Multiplicative ℕ`. -/
@[instance_reducible] def trivialStar : StarMul M₁ where
  star := id
  star_involutive _ := rfl
  star_mul a b := mul_comm a b

attribute [local instance] trivialStar

/-- The length of a word. -/
def len₁ (n : M₁) : ℕ := Multiplicative.toAdd n

/-- No generators. -/
abbrev L₀ : M₁ → Type := fun _ => PEmpty

/-- The empty generator family. -/
def ι₀ : ∀ s, L₀ s → (scalar M₁ ℤ).W s := fun _ e => e.elim

theorem len₁_mul (a b : M₁) : len₁ (a * b) = len₁ a + len₁ b := rfl

theorem len₁_star (a : M₁) : len₁ (star a) = len₁ a := rfl

/-- A web with no generators has an even number of boundary points. -/
theorem even_of_term {w : M₁} (T : SpiderTerm L₀ w) : len₁ w % 2 = 0 := by
  induction T with
  | label l => exact l.elim
  | bare a => rw [len₁_mul, len₁_star]; omega
  | join _ _ h h' => rw [len₁_mul]; omega
  | rotate a b _ h => rw [len₁_mul] at h ⊢; omega
  | stitch a b _ h => rw [len₁_mul, len₁_mul, len₁_star] at h; omega

/-- A cut path cutting `3` strands off a web crosses an odd number of strands. -/
theorem word_odd {c : M₁} {x : (scalar M₁ ℤ).W (.ofAdd 3 * c)}
    (q : (scalar M₁ ℤ).CutPath ι₀ (.ofAdd 3) c x) : len₁ q.word % 2 = 1 := by
  obtain ⟨T, -⟩ := q.inner_mem
  have h := even_of_term T
  rw [len₁_mul, len₁_star] at h
  change (3 + len₁ q.word) % 2 = 0 at h
  omega

/-- The cut path through one strand cutting `3` strands off the web `1 ∈ W(3 1)`. -/
def cp₁ : (scalar M₁ ℤ).CutPath ι₀ (.ofAdd 3) (.ofAdd 1) (1 : ℤ) :=
  ⟨.ofAdd 1, (1 : ℤ), (1 : ℤ), ⟨.bare (Multiplicative.ofAdd 2), rfl⟩,
    ⟨.bare (Multiplicative.ofAdd 1), rfl⟩, (mul_one (1 : ℤ)).symm⟩

/-- The cut path through three strands cutting `3` strands off the web `1 ∈ W(3 1)`. -/
def cp₃ : (scalar M₁ ℤ).CutPath ι₀ (.ofAdd 3) (.ofAdd 1) (1 : ℤ) :=
  ⟨.ofAdd 3, (1 : ℤ), (1 : ℤ), ⟨.bare (Multiplicative.ofAdd 3), rfl⟩,
    ⟨.bare (Multiplicative.ofAdd 2), rfl⟩, (mul_one (1 : ℤ)).symm⟩

/-- Rank-two dominance in coordinates: `ν - μ = p α₁ + q α₂` with `p, q ∈ ℕ`. -/
theorem dominanceLE_iff {A : Matrix (Fin 2) (Fin 2) ℤ} {a₀₀ a₀₁ a₁₀ a₁₁ : ℤ}
    (hA : A = !![a₀₀, a₀₁; a₁₀, a₁₁]) (a b c d : ℤ) :
    DominanceLE A ![a, b] ![c, d] ↔
      ∃ p q : ℕ, c - a = a₀₀ * p + a₀₁ * q ∧ d - b = a₁₀ * p + a₁₁ * q := by
  subst hA
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n 0, n 1, by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hn 0,
      by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hn 1⟩
  · rintro ⟨p, q, h₀, h₁⟩
    refine ⟨![p, q], funext fun i ↦ ?_⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h₀, h₁]

/-- One generator, of value `1`, at every boundary word. -/
def ιA : ∀ s, (fun _ : FreeMonoid ℤˣ => Unit) s → (scalar (FreeMonoid ℤˣ) ℤ).W s :=
  fun _ _ => (1 : ℤ)

/-- One generator, of value `1`, at every boundary word. -/
def ιN : ∀ s, (fun _ : FreeMonoid ℕ => Unit) s → (scalar (FreeMonoid ℕ) ℤ).W s :=
  fun _ _ => (1 : ℤ)

/-- Every web `1 ∈ W(s c)` of the A2 test spider has a cut path through every word `t`. -/
def cutAll (s c t : FreeMonoid ℤˣ) : (scalar (FreeMonoid ℤˣ) ℤ).CutPath ιA s c (1 : ℤ) :=
  ⟨t, (1 : ℤ), (1 : ℤ), ⟨.label (), rfl⟩, ⟨.label (), rfl⟩, (mul_one (1 : ℤ)).symm⟩

/-- Every web of the all-generators A2 test spider is `1`. -/
theorem compoundWeb_ιA {w : FreeMonoid ℤˣ} (T : SpiderTerm (fun _ => Unit) w) :
    ((scalar (FreeMonoid ℤˣ) ℤ).toSpiderData.compoundWeb ιA T : ℤ) = 1 := by
  induction T with
  | label l => rfl
  | bare a => rfl
  | join _ _ h h' => show (_ : ℤ) * _ = 1; rw [h, h', mul_one]
  | rotate a b _ h => exact h
  | stitch a b _ h => exact h

/-- Sign strings with the source's A2 duality: `FreeMonoid ℤˣ` with `star` reversing and flipping
every sign (Mathlib's `star` on `FreeMonoid ℤˣ` only reverses). -/
def Signs : Type := FreeMonoid ℤˣ

instance : Monoid Signs := inferInstanceAs (Monoid (FreeMonoid ℤˣ))

instance : StarMul Signs where
  star a := FreeMonoid.reverse (FreeMonoid.map (fun u : ℤˣ => -u) a)
  star_involutive a := by
    change FreeMonoid.reverse (FreeMonoid.map _ (FreeMonoid.reverse (FreeMonoid.map _ a))) = a
    apply FreeMonoid.toList.injective
    change List.reverse (List.map _ (List.reverse (List.map _ _))) = _
    simp [List.map_reverse, List.map_map]
  star_mul a b := by
    apply FreeMonoid.toList.injective
    change List.reverse (List.map _ (FreeMonoid.toList a ++ FreeMonoid.toList b)) =
      List.reverse (List.map _ (FreeMonoid.toList b)) ++
        List.reverse (List.map _ (FreeMonoid.toList a))
    rw [List.map_append, List.reverse_append]

/-- The sign string with letters `l`. -/
def sg (l : List ℤˣ) : Signs := FreeMonoid.ofList l

/-- The sign reading of `Signs`: the identity. -/
def signs : Signs →* FreeMonoid ℤˣ where
  toFun a := a
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `signs` carries the duality of `Signs` to the A2 duality (reverse and flip). -/
theorem signs_star (a : Signs) :
    signs (star a) = FreeMonoid.reverse (FreeMonoid.map (-·) (signs a)) := rfl

/-- One generator, of value `1`, at every boundary word of `Signs`. -/
def ιS : ∀ s, (fun _ : Signs => Unit) s → (scalar Signs ℤ).W s :=
  fun _ _ => (1 : ℤ)

/-- Every web `1 ∈ W(s c)` of the `Signs` test spider has a cut path through every word `t`. -/
def cutAllS (s c t : Signs) : (scalar Signs ℤ).CutPath ιS s c (1 : ℤ) :=
  ⟨t, (1 : ℤ), (1 : ℤ), ⟨.label (), rfl⟩, ⟨.label (), rfl⟩, (mul_one (1 : ℤ)).symm⟩

/-- A letter `a`, read through Mathlib's reversal-only `star`, is not the empty word. -/
theorem star_of_ne_one {α : Type} (a : α) : star (FreeMonoid.of a) ≠ 1 := by
  rw [FreeMonoid.star_of]
  exact FreeMonoid.of_ne_one a

/-- The A2 weight of a sign string. -/
def a2wt (t : FreeMonoid ℤˣ) : A2Weight := a2Weight (FreeMonoid.toList t)

/-- The source's B2 example: a path cutting a type-`1` strand and a type-`2` strand and bisecting
a tetravalent vertex. -/
def b2Example : (scalar (FreeMonoid ℕ) ℤ).StripCutPath ιN (b2CutTile _ (1 : ℤ)) (.of 1) 1 (1 : ℤ) :=
  ⟨[.strand 1, .strand 2, .bisect false], (1 : ℤ), (1 : ℤ), ⟨.label (), rfl⟩, ⟨.label (), rfl⟩, rfl⟩

/-- The contained type-`1` strand between two `(1,1,1)` vertices. -/
def g2Contain : G2CutPiece (scalar (FreeMonoid ℕ) ℤ) ιN :=
  .contain (a₁ := .of 1) (b₁ := .of 1) (a₂ := .of 1) (b₂ := .of 1) (1 : ℤ) (1 : ℤ) (.gen ())
    (.gen ())

/-- The source's G2 example: a path cutting a type-`1` strand and a type-`2` strand and containing
a type-`1` strand. -/
def g2Example : (scalar (FreeMonoid ℕ) ℤ).StripCutPath ιN (g2CutTile (ι := ιN)) (.of 1) 1 (1 : ℤ) :=
  ⟨[.strand 1, .strand 2, g2Contain], (1 : ℤ), (1 : ℤ), ⟨.label (), rfl⟩, ⟨.label (), rfl⟩, rfl⟩

/-- A boundary arc of the web `comb ∘ 1`, for a comb of the A2 test spider. -/
def arcOf {e₁ e₂ f : FreeMonoid ℤˣ} (γ : (scalar (FreeMonoid ℤˣ) ℤ).Comb ιA e₁ e₂ f) :
    (scalar (FreeMonoid ℤˣ) ℤ).BoundaryArc ιA e₁ e₂ 1 ((scalar _ ℤ).compose γ.web (1 : ℤ)) :=
  ⟨f, γ, (1 : ℤ), ⟨.label (), rfl⟩, rfl⟩

/-- The scalar spider over `ℤ` with rotations `-1`: a test spider whose rotation is not the
identity. -/
abbrev signed (S : Type) [Monoid S] [StarMul S] : LinearSpiderData.{0, 0, 0} S ℤ where
  W _ := ModuleCat.of ℤ ℤ
  bare _ := (1 : ℤ)
  join _ _ := LinearMap.mul ℤ ℤ
  rotate _ _ := -LinearMap.id
  stitch _ _ := LinearMap.id

/-- A vertex `W(+ (+ +*)*)`, entered by `+` and leaving by `+*` and a leg `+`. -/
def combVertex (h' : FreeMonoid ℤˣ) :
    (scalar (FreeMonoid ℤˣ) ℤ).W (.of 1 * star (.of 1 * h')) := (1 : ℤ)

/-- A one-strand clasp is non-convex when every web has an even number of boundary points: no cut
path cuts it off through zero strands.
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
theorem isNonConvex_parity_one :
    (scalar M₁ ℤ).IsNonConvex ι₀ len₁ (.ofAdd 1) (.ofAdd 1) (1 : ℤ) := by
  intro p
  obtain ⟨T, -⟩ := p.inner_mem
  have h := even_of_term T
  rw [len₁_mul, len₁_star] at h
  change (1 + len₁ p.word) % 2 = 0 at h
  change 1 ≤ len₁ p.word
  omega

/-- A three-strand clasp cut off through one strand is convex.
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
theorem not_isNonConvex_parity_three :
    ¬ (scalar M₁ ℤ).IsNonConvex ι₀ len₁ (.ofAdd 3) (.ofAdd 1) (1 : ℤ) := by
  intro h
  have h₁ := h ⟨.ofAdd 1, (1 : ℤ), (1 : ℤ), ⟨.bare (Multiplicative.ofAdd 2), rfl⟩,
    ⟨.bare (Multiplicative.ofAdd 1), rfl⟩, (mul_one (1 : ℤ)).symm⟩
  change 3 ≤ 1 at h₁
  omega

/-- The source's example: the clasp `[+-+]`, of weight `2λ₁ + λ₂`, cut off by a path of weight
`2λ₂` (crossing `--`) is convex.
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
theorem not_isNonConvex_a2_source_example :
    ¬ (scalar (FreeMonoid ℤˣ) ℤ).IsNonConvex ιA a2wt (.ofList [1, -1, 1]) 1 (1 : ℤ) := by
  intro h
  have h₁ := h (cutAll _ _ (.ofList [-1, -1]))
  have e₁ : a2wt (.ofList [1, -1, 1]) = ![2, 1] := by funext i; fin_cases i <;> decide
  have e₂ : a2wt (.ofList [-1, -1]) = ![0, 2] := by funext i; fin_cases i <;> decide
  change DominanceLE (A 2) (a2wt (.ofList [1, -1, 1])) (a2wt (.ofList [-1, -1])) at h₁
  rw [e₁, e₂] at h₁
  obtain ⟨p, q, h₀, h₂⟩ := (dominanceLE_iff A_two _ _ _ _).1 h₁
  omega

/-- The clasp `[+]` cut off through no strand (weight `0`, incomparable with `λ₁`) is convex:
non-convexity asks for weight `≥ λ₁`, not merely for no weight `< λ₁`.
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
theorem not_isNonConvex_a2_incomparable :
    ¬ (scalar (FreeMonoid ℤˣ) ℤ).IsNonConvex ιA a2wt (.of 1) 1 (1 : ℤ) := by
  intro h
  have h₁ := h (cutAll _ _ 1)
  have e₁ : a2wt (.of 1) = ![1, 0] := by funext i; fin_cases i <;> decide
  have e₂ : a2wt 1 = ![0, 0] := by funext i; fin_cases i <;> decide
  change DominanceLE (A 2) (a2wt (.of 1)) (a2wt 1) at h₁
  rw [e₁, e₂] at h₁
  obtain ⟨p, q, h₀, h₂⟩ := (dominanceLE_iff A_two _ _ _ _).1 h₁
  omega

/-- Twice a web is not a web: it has no cut path, so its clasp `[+]` is vacuously non-convex (cut
paths are factorisations into webs, not into vectors, which would give `2 = 2 ∘ 1` through `∅`).
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
theorem isNonConvex_a2_two :
    (scalar (FreeMonoid ℤˣ) ℤ).IsNonConvex ιA a2wt (.of 1) 1 (2 : ℤ) := by
  intro p
  obtain ⟨T, hT⟩ := p.inner_mem
  obtain ⟨T', hT'⟩ := p.outer_mem
  have h : (2 : ℤ) = (p.inner : ℤ) * p.outer := p.eq_compose
  rw [← hT, ← hT', compoundWeb_ιA, compoundWeb_ιA] at h
  simp at h

/-- A cut path crossing `+--` has A2 weight `λ₁ + 2λ₂`: `+` counts towards `λ₁`, `-` towards `λ₂`.
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
theorem a2CutWeight_plus_minus_minus :
    a2CutWeight signs signs_star (cutAllS 1 1 (sg [1, -1, -1])) = ![1, 2] := by
  funext i; fin_cases i <;> decide

/-- Cutting `3` strands off `1 ∈ W(3 1)` in the even spider, the minimal cut weight is `1`.
Catalogue: qt-def-minimal-cut-path-and-minimal-cut-weight. -/
theorem isMinimalCutWeight_parity :
    (scalar M₁ ℤ).IsMinimalCutWeight ι₀ len₁ (.ofAdd 3) (.ofAdd 1) (1 : ℤ) 1 := by
  refine ⟨⟨cp₁, trivial, fun ⦃q⦄ _ _ => ?_⟩, fun p hp => ?_⟩
  · have := word_odd q
    change 1 ≤ len₁ q.word
    omega
  · have hodd := word_odd p
    have h := hp.2 trivial (j := cp₁) (by change 1 ≤ len₁ p.word; omega)
    change len₁ p.word ≤ 1 at h
    change len₁ p.word = 1
    omega

/-- The cut path through three strands is not minimal: the one through one strand is lower.
Catalogue: qt-def-minimal-cut-path-and-minimal-cut-weight. -/
theorem not_isMinimal_cp₃ : ¬ cp₃.IsMinimal len₁ := by
  intro h
  have h₁ := h.2 trivial (j := cp₁) (by change 1 ≤ 3; omega)
  change 3 ≤ 1 at h₁
  omega

/-- With weights in which one strand (`(1,0)`) and three strands (`(0,3)`) are incomparable, both
cut paths are minimal with different weights, and there is no minimal cut weight.
Catalogue: qt-def-minimal-cut-path-and-minimal-cut-weight. -/
theorem not_isMinimalCutWeight_incomparable (μ : ℕ × ℕ) :
    ¬ (scalar M₁ ℤ).IsMinimalCutWeight ι₀
      (fun n => if len₁ n = 1 then ((1, 0) : ℕ × ℕ) else (0, len₁ n))
      (.ofAdd 3) (.ofAdd 1) (1 : ℤ) μ := by
  rintro ⟨-, h⟩
  have m₁ := h cp₁ ⟨trivial, fun ⦃q⦄ _ hq => by
    have := word_odd q
    change (if len₁ q.word = 1 then ((1, 0) : ℕ × ℕ) else (0, len₁ q.word)) ≤ (1, 0) at hq
    change ((1, 0) : ℕ × ℕ) ≤ if len₁ q.word = 1 then (1, 0) else (0, len₁ q.word)
    split_ifs at hq ⊢ with hl
    · exact le_rfl
    · simp only [Prod.mk_le_mk] at hq; omega⟩
  have m₃ := h cp₃ ⟨trivial, fun ⦃q⦄ _ hq => by
    have := word_odd q
    change (if len₁ q.word = 1 then ((1, 0) : ℕ × ℕ) else (0, len₁ q.word)) ≤ (0, 3) at hq
    change ((0, 3) : ℕ × ℕ) ≤ if len₁ q.word = 1 then (1, 0) else (0, len₁ q.word)
    split_ifs at hq ⊢ with hl
    · simp only [Prod.mk_le_mk] at hq; omega
    · simp only [Prod.mk_le_mk] at hq ⊢; omega⟩
  change ((1, 0) : ℕ × ℕ) = μ at m₁
  change ((0, 3) : ℕ × ℕ) = μ at m₃
  rw [← m₃] at m₁
  simp at m₁

/-- The source's B2 example: cutting a type-`1` and a type-`2` strand and bisecting one
tetravalent vertex gives weight `λ₁ + 2λ₂`.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider. -/
theorem b2Example_weight : b2Example.weight b2CutPieceWeight = ![1, 2] := by
  funext i; fin_cases i <;> decide

/-- Bisecting a tetravalent vertex weighs strictly less (`λ₂`) than cutting its two adjacent legs
(`2λ₁`), in the B2 order.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider. -/
theorem b2_bisect_lt_two_strands (b : Bool) :
    b2CutPieceWeight (.bisect b) < b2CutPieceWeight (.strand 1) + b2CutPieceWeight (.strand 1) := by
  have e₁ : b2CutPieceWeight (.bisect b) = ![0, 1] := rfl
  have e₂ : b2CutPieceWeight (.strand 1) + b2CutPieceWeight (.strand 1) = ![2, 0] := by
    funext i; fin_cases i <;> decide
  rw [e₁, e₂]
  refine ⟨(dominanceLE_iff B_two _ _ _ _).2 ⟨1, 0, by omega, by omega⟩, fun h => ?_⟩
  obtain ⟨p, q, h₀, h₁⟩ := (dominanceLE_iff B_two _ _ _ _).1 h
  omega

/-- The degenerate strip: the empty B2 strip is the bare strand `β_∅`, and the web `1 ∈ W(1)` has a
B2 cut path through no piece, of weight `0`.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider. -/
theorem b2_stripCutPath_empty :
    (scalar (FreeMonoid ℕ) ℤ).stripWeb (b2CutTile _ (1 : ℤ)) [] = (scalar _ ℤ).bare 1 ∧
      ∃ p : (scalar (FreeMonoid ℕ) ℤ).StripCutPath ιN (b2CutTile _ (1 : ℤ)) (.of 1) 1 (1 : ℤ),
        p.pieces = [] ∧ p.weight b2CutPieceWeight = 0 :=
  ⟨rfl, ⟨[], (1 : ℤ), (1 : ℤ), ⟨.label (), rfl⟩, ⟨.label (), rfl⟩, rfl⟩, rfl, rfl⟩

/-- The two diagonals of a bisected tetravalent vertex have different tiles once rotation is not
the identity: the tile of `bisect true` is `X` turned by one leg, not `X`.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider. -/
theorem b2CutTile_bisect_true_ne_false :
    (b2CutTile (signed (FreeMonoid ℕ)) (1 : ℤ) (.bisect true)).2.2 ≠
      (b2CutTile (signed (FreeMonoid ℕ)) (1 : ℤ) (.bisect false)).2.2 := by
  change (-(1 : ℤ)) ≠ 1
  decide

/-- The source's G2 example: cutting a type-`1` and a type-`2` strand and containing a type-`1`
strand gives weight `λ₁ + 2λ₂`.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-g2-spider. -/
theorem g2Example_weight : g2Example.weight g2CutPieceWeight = ![1, 2] := by
  funext i; fin_cases i <;> decide

/-- Containing a type-`1` strand weighs strictly less (`λ₂`) than cutting two type-`1` strands
(`2λ₁`), in the G2 order.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-g2-spider. -/
theorem g2_contain_lt_two_strands :
    g2CutPieceWeight g2Contain < g2CutPieceWeight (ι := ιN) (.strand 1) +
      g2CutPieceWeight (ι := ιN) (.strand 1) := by
  have e₁ : g2CutPieceWeight g2Contain = ![0, 1] := rfl
  have e₂ : g2CutPieceWeight (ι := ιN) (.strand 1) + g2CutPieceWeight (ι := ιN) (.strand 1) =
      ![2, 0] := by
    funext i; fin_cases i <;> decide
  rw [e₁, e₂]
  refine ⟨(dominanceLE_iff rfl _ _ _ _).2 ⟨1, 0, by omega, by omega⟩, fun h => ?_⟩
  obtain ⟨p, q, h₀, h₁⟩ := (dominanceLE_iff rfl _ _ _ _).1 h
  omega

/-- The degenerate strip: the empty G2 strip is the bare strand `β_∅`, and the web `1 ∈ W(1)` has a
G2 cut path through no piece, of weight `0`.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-g2-spider. -/
theorem g2_stripCutPath_empty :
    (scalar (FreeMonoid ℕ) ℤ).stripWeb (g2CutTile (ι := ιN)) [] = (scalar _ ℤ).bare 1 ∧
      ∃ p : (scalar (FreeMonoid ℕ) ℤ).StripCutPath ιN (g2CutTile (ι := ιN)) (.of 1) 1 (1 : ℤ),
        p.pieces = [] ∧ p.weight g2CutPieceWeight = 0 :=
  ⟨rfl, ⟨[], (1 : ℤ), (1 : ℤ), ⟨.label (), rfl⟩, ⟨.label (), rfl⟩, rfl⟩, rfl, rfl⟩

/-- An arc whose endpoints are joined by a strand (no vertex) has exterior curvature `180°`.
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
theorem exteriorCurvature_cup : (arcOf (.cup (.of 1))).exteriorCurvature = 180 := rfl

/-- An arc whose endpoints meet at one vertex has exterior curvature `120°` (the source's picture).
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
theorem exteriorCurvature_one_vertex :
    (arcOf (.cons (combVertex _) (.gen ()) (star_of_ne_one _)
      (.cup (FreeMonoid.of 1)))).exteriorCurvature = 120 := rfl

/-- An arc whose endpoints are joined through two vertices has exterior curvature `60°` (the
source's picture).
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
theorem exteriorCurvature_two_vertices :
    (arcOf (.cons (combVertex _) (.gen ()) (FreeMonoid.of_ne_one _)
      (.cons (combVertex _) (.gen ()) (star_of_ne_one _)
        (.cup (FreeMonoid.of 1))))).exteriorCurvature = 60 := rfl

/-- The A2 generator: the trivalent vertex `+++`. -/
abbrev A2Gen : FreeMonoid ℤˣ → Type := fun s => PLift (s = .ofList [1, 1, 1])

/-- The free A2 pre-spider over `ℤ`. -/
noncomputable abbrev a2Free : LinearSpiderData (FreeMonoid ℤˣ) ℤ := LinearSpiderData.free ℤ A2Gen

/-- The A2 generators as webs of the free pre-spider. -/
noncomputable def ιA2 : ∀ s, A2Gen s → a2Free.W s :=
  fun _ l => LinearSpiderData.generator ℤ l

/-- The trivalent vertex `+++` as a spider term. -/
def a2Vtx : SpiderTerm A2Gen (FreeMonoid.ofList [1, 1, 1]) := .label ⟨rfl⟩

/-- The oriented A2 generators over `Signs`: the source `+++` and the sink `---`. -/
abbrev HGen : Signs → Type := fun s => PLift (s = sg [1, 1, 1] ∨ s = sg [-1, -1, -1])

/-- The free pre-spider over `ℤ` on the oriented A2 vertices, with the A2 duality. -/
noncomputable abbrev hFree : LinearSpiderData Signs ℤ := LinearSpiderData.free ℤ HGen

/-- The oriented A2 generators as webs of the free pre-spider. -/
noncomputable def ιH : ∀ s, HGen s → hFree.W s :=
  fun _ l => LinearSpiderData.generator ℤ l

/-- The source vertex `+++` as a spider term. -/
def hSource : SpiderTerm HGen (sg [1, 1, 1]) := .label ⟨.inl rfl⟩

/-- The sink vertex `---` as a spider term. -/
def hSink : SpiderTerm HGen (sg [-1, -1, -1]) := .label ⟨.inr rfl⟩

/-- The oriented H-web of `W(++ --)`: the source `+++` and the sink `---` joined by their middle
edge (read `+` at the source, `+* = -` at the sink), the middle stitch of their join. -/
def hWebT : SpiderTerm HGen (sg [1, 1] * sg [-1, -1]) :=
  .rotate (sg [-1, -1]) (sg [1, 1])
    (.stitch (sg [1]) (sg [-1, -1] * sg [1, 1])
      (.rotate (sg [1, 1]) (sg [1] * star (sg [1]) * sg [-1, -1])
        (.join (a := sg [1, 1, 1]) (b := sg [-1, -1, -1]) hSource hSink)))

/-- The oriented H-web in the free pre-spider. -/
noncomputable def hWeb : hFree.W (sg [1, 1] * sg [-1, -1]) :=
  hFree.toSpiderData.compoundWeb ιH hWebT

/-- The cut path of the H-web cutting off the clasp `[++]` of the source through the middle edge:
the strand reads `+` on the clasp side, so the crossed word is its dual `-`.
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
noncomputable def hCut : CutPath hFree ιH (sg [1, 1]) (sg [-1, -1]) hWeb :=
  ⟨sg [-1], hFree.toSpiderData.compoundWeb ιH (s := sg [1, 1] * star (sg [-1])) hSource,
    hFree.toSpiderData.compoundWeb ιH (s := star (star (sg [-1])) * sg [-1, -1]) hSink,
    ⟨hSource, rfl⟩, ⟨hSink, rfl⟩, rfl⟩

/-- The H-web is a web.
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
theorem hWeb_mem_webs : hWeb ∈ hFree.webs ιH _ := ⟨hWebT, rfl⟩

/-- Cutting `[++]` off the oriented H-web through the middle edge crosses `-` (the dual of the `+`
the edge reads at the source, as `+* = -` in `Signs`) and weighs `λ₂` (`Λ²V ≅ V*`).
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
theorem a2CutWeight_hCut :
    star (sg [1]) = sg [-1] ∧ hCut.word = sg [-1] ∧
      a2CutWeight signs signs_star hCut = ![0, 1] := by
  refine ⟨rfl, rfl, ?_⟩
  funext i; fin_cases i <;> decide

/-- The one-vertex comb: the vertex `+++` entered and left by `+`, with one leg `+`. -/
noncomputable def a2Comb : a2Free.Comb ιA2 (.of 1) (.of 1) (.of 1 * 1) :=
  .cons (h' := star (FreeMonoid.of 1)) (ιA2 _ ⟨rfl⟩) (.gen _) (star_of_ne_one _)
    (.cup (FreeMonoid.of 1))

/-- The web `a2Comb ∘ (+++)`: the I-web, read from the comb at its first two endpoints. -/
noncomputable def combWeb : a2Free.W (.of 1 * .of 1 * .ofList [1, 1]) :=
  a2Free.compose (a := .of 1 * .of 1) (b := star (.of 1 * 1)) (c := .ofList [1, 1]) a2Comb.web
    (a2Free.toSpiderData.compoundWeb ιA2 a2Vtx)

/-- The boundary arc of `combWeb` between its first two endpoints, through one vertex.
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
noncomputable def iArc : BoundaryArc a2Free ιA2 (.of 1) (.of 1) (.ofList [1, 1]) combWeb where
  legs := .of 1 * 1
  comb := a2Comb
  rest := a2Free.toSpiderData.compoundWeb ιA2 a2Vtx
  rest_mem := ⟨a2Vtx, rfl⟩
  eq_compose := by delta combWeb; rfl

/-- The arc of the I-web through one vertex has exterior curvature `120°`.
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
theorem exteriorCurvature_iArc : iArc.exteriorCurvature = 120 := rfl

/-- The B2 generator: the trivalent vertex with legs `1, 1, 2`. -/
abbrev B2Gen : FreeMonoid ℕ → Type := fun s => PLift (s = .ofList [1, 1, 2])

/-- The free B2 pre-spider over `ℤ`. -/
noncomputable abbrev b2Free : LinearSpiderData (FreeMonoid ℕ) ℤ := LinearSpiderData.free ℤ B2Gen

/-- The B2 generators as webs of the free pre-spider. -/
noncomputable def ιB2 : ∀ s, B2Gen s → b2Free.W s :=
  fun _ l => LinearSpiderData.generator ℤ l

/-- The vertex `(1, 1, 2)` as a web of `W(11 2)`. -/
noncomputable def b2Vtx : b2Free.W (.ofList [1, 1] * .of 2) := ιB2 _ ⟨rfl⟩

/-- The tetravalent web `X ∈ W(1111)`: two `(1, 1, 2)` vertices glued along their type-`2` strand.
-/
noncomputable def b2X : b2Free.W (.ofList [1, 1, 1, 1]) :=
  b2Free.compose (a := .ofList [1, 1]) (b := .of 2) (c := .ofList [1, 1]) b2Vtx
    (b2Free.rotate (.ofList [1, 1]) (.of 2) b2Vtx)

/-- The strip pieces of the source's B2 example. -/
def b2Pieces : List B2CutPiece := [.strand 1, .strand 2, .bisect false]

/-- A bare strand of the free B2 pre-spider, as a compound web. -/
noncomputable def b2Bare (a : FreeMonoid ℕ) : b2Free.W (a * star a) :=
  b2Free.toSpiderData.compoundWeb ιB2 (.bare a)

/-- The web `β₁ ⊗ β₂ ⊗ X` (bare strands capped into the strip), in `W(1211 1121)`. -/
noncomputable def b2Web : b2Free.W (.ofList [1, 2, 1, 1] * .ofList [1, 1, 2, 1]) :=
  b2Free.compose (b2Bare (.ofList [1, 2, 1, 1])) (cast (congrArg (fun s => (b2Free.W s : Type))
    rfl) (b2Free.compose (b2Free.stripWeb (b2CutTile b2Free b2X) b2Pieces)
      (b2Bare (.ofList [1, 2, 1, 1]))))

/-- The source's B2 cut path: crossing a type-`1` and a type-`2` strand and bisecting `X`.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider. -/
noncomputable def b2Cut : StripCutPath b2Free ιB2 (b2CutTile b2Free b2X) (.ofList [1, 2, 1, 1])
    (.ofList [1, 1, 2, 1]) b2Web where
  pieces := b2Pieces
  inner := b2Bare (.ofList [1, 2, 1, 1])
  outer := b2Bare (.ofList [1, 2, 1, 1])
  inner_mem := ⟨.bare _, rfl⟩
  outer_mem := ⟨.bare _, rfl⟩
  eq_compose := rfl

/-- The source's B2 cut path weighs `λ₁ + 2λ₂`.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider. -/
theorem b2Cut_weight : b2Cut.weight b2CutPieceWeight = ![1, 2] := by
  funext i; fin_cases i <;> decide

/-- The G2 generators: the trivalent vertices `(1, 1, 1)` and `(1, 1, 2)`. -/
abbrev G2Gen : FreeMonoid ℕ → Type :=
  fun s => PLift (s = .ofList [1, 1, 1] ∨ s = .ofList [1, 1, 2])

/-- The free G2 pre-spider over `ℤ`. -/
noncomputable abbrev g2Free : LinearSpiderData (FreeMonoid ℕ) ℤ := LinearSpiderData.free ℤ G2Gen

/-- The G2 generators as webs of the free pre-spider. -/
noncomputable def ιG2 : ∀ s, G2Gen s → g2Free.W s :=
  fun _ l => LinearSpiderData.generator ℤ l

/-- The contained type-`1` strand joining two `(1, 1, 1)` vertices. -/
noncomputable def g2Contained : G2CutPiece g2Free ιG2 :=
  .contain (a₁ := .of 1) (b₁ := .of 1) (a₂ := .of 1) (b₂ := .of 1) (ιG2 _ ⟨.inl rfl⟩)
    (ιG2 _ ⟨.inl rfl⟩) (.gen _) (.gen _)

/-- The strip pieces of the source's G2 example. -/
noncomputable def g2Pieces : List (G2CutPiece g2Free ιG2) := [.strand 1, .strand 2, g2Contained]

/-- A bare strand of the free G2 pre-spider, as a compound web. -/
noncomputable def g2Bare (a : FreeMonoid ℕ) : g2Free.W (a * star a) :=
  g2Free.toSpiderData.compoundWeb ιG2 (.bare a)

/-- The web `β₁ ⊗ β₂ ⊗ (v₁ ∘ v₂)` (bare strands capped into the strip), in `W(1211 1121)`. -/
noncomputable def g2Web : g2Free.W (.ofList [1, 2, 1, 1] * .ofList [1, 1, 2, 1]) :=
  g2Free.compose (g2Bare (.ofList [1, 2, 1, 1])) (cast (congrArg (fun s => (g2Free.W s : Type))
    rfl) (g2Free.compose (g2Free.stripWeb (g2CutTile (ι := ιG2)) g2Pieces)
      (g2Bare (.ofList [1, 2, 1, 1]))))

/-- The source's G2 cut path: crossing a type-`1` and a type-`2` strand and containing a type-`1`
strand.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-g2-spider. -/
noncomputable def g2Cut : StripCutPath g2Free ιG2 (g2CutTile (ι := ιG2)) (.ofList [1, 2, 1, 1])
    (.ofList [1, 1, 2, 1]) g2Web where
  pieces := g2Pieces
  inner := g2Bare (.ofList [1, 2, 1, 1])
  outer := g2Bare (.ofList [1, 2, 1, 1])
  inner_mem := ⟨.bare _, rfl⟩
  outer_mem := ⟨.bare _, rfl⟩
  eq_compose := rfl

/-- The source's G2 cut path weighs `λ₁ + 2λ₂`.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-g2-spider. -/
theorem g2Cut_weight : g2Cut.weight g2CutPieceWeight = ![1, 2] := by
  funext i; fin_cases i <;> decide

/-- The `(1, 1, 2)` vertex read from its type-`2` leg, `ρ_{11,2}(ι 112) ∈ W(2 (1 1)*)`. -/
noncomputable def g2Vtx211 : g2Free.W (.of 2 * star (.of 1 * .of 1)) :=
  g2Free.rotate (.ofList [1, 1]) (.of 2) (ιG2 _ ⟨.inr rfl⟩)

/-- A contained type-`1` strand from the `(1, 1, 2)` vertex, its type-`2` leg on the clasp side, to
a `(1, 1, 1)` vertex. -/
noncomputable def g2RotContained : G2CutPiece g2Free ιG2 :=
  .contain (a₁ := .of 2) (b₁ := .of 1) (a₂ := .of 1) (b₂ := .of 1) g2Vtx211 (ιG2 _ ⟨.inl rfl⟩)
    (.rotate (.gen _)) (.gen _)

/-- A contained strand at a rotated generator: the `(1, 1, 2)` vertex with its type-`2` leg on the
clasp side is no value of `ι` at `W(2 (1 1)*)`, yet it bounds a contained strand of weight `λ₂`,
whose tile runs from `a₁a₂ = 21` (clasp side) to `b₁b₂ = 11`.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-g2-spider. -/
theorem g2CutTile_rotContained :
    (∀ v : g2Free.W (.of 2 * star (.of 1 * .of 1)), v ∉ Set.range (ιG2 _)) ∧
      (g2CutTile g2RotContained).1 = .ofList [2, 1] ∧
      (g2CutTile g2RotContained).2.1 = .ofList [1, 1] ∧
      g2CutPieceWeight g2RotContained = ![0, 1] := by
  refine ⟨?_, rfl, rfl, rfl⟩
  rintro v ⟨⟨h⟩, -⟩
  rcases h with h | h
  · exact absurd (congrArg FreeMonoid.toList h) (by decide)
  · exact absurd (congrArg FreeMonoid.toList h) (by decide)

/-- A one-vertex comb entered by the type-`2` leg of the `(1, 1, 2)` vertex. -/
noncomputable def g2RotComb : g2Free.Comb ιG2 (.of 2) (.of 1) (.of 1 * 1) :=
  .cons (h' := star (FreeMonoid.of 1)) g2Vtx211 (.rotate (.gen _)) (star_of_ne_one _)
    (.cup (FreeMonoid.of 1))

/-- A boundary arc of the web `comb ∘ T`, for a comb of the free G2 pre-spider and a term `T`. -/
noncomputable def g2ArcOf {e₁ e₂ f : FreeMonoid ℕ} (γ : g2Free.Comb ιG2 e₁ e₂ f) {c : FreeMonoid ℕ}
    (T : SpiderTerm G2Gen (star (star f) * c)) :
    BoundaryArc g2Free ιG2 e₁ e₂ c
      (g2Free.compose γ.web (g2Free.toSpiderData.compoundWeb ιG2 T)) :=
  ⟨f, γ, _, ⟨T, rfl⟩, rfl⟩

/-- An arc through a rotated generator (the `(1, 1, 2)` vertex entered by its type-`2` leg, closed
off by a bare strand) has exterior curvature `120°`.
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
theorem exteriorCurvature_g2RotArc : (g2ArcOf g2RotComb (.bare _)).exteriorCurvature = 120 := rfl

/-- Mathlib's `star` on `FreeMonoid ℕ` preserves length. -/
theorem length_star (a : FreeMonoid ℕ) : (star a).length = a.length :=
  List.length_reverse

/-- A vertex web of the free G2 pre-spider has three legs. -/
theorem length_of_isVertexWeb {s : FreeMonoid ℕ} {v : g2Free.W s}
    (hv : g2Free.IsVertexWeb ιG2 v) : s.length = 3 := by
  induction hv with
  | gen l =>
    obtain ⟨h | h⟩ := l <;> subst h <;> rfl
  | rotate _ ih =>
    rw [FreeMonoid.length_mul] at ih ⊢
    omega

/-- A comb of the free G2 pre-spider with `n` vertices: `|h| + |f| + min 1 n ≤ 2n + |e|`. Each
vertex has three legs, one of them on the nonempty face-side strand to the next. -/
theorem comb_length_bound {h e f : FreeMonoid ℕ} (γ : g2Free.Comb ιG2 h e f) :
    h.length + f.length + min 1 γ.length ≤ 2 * γ.length + e.length := by
  induction γ with
  | cup e =>
    change (star e).length + (1 : FreeMonoid ℕ).length + min 1 0 ≤ 2 * 0 + e.length
    rw [length_star, FreeMonoid.length_one]
    omega
  | @cons h f h' e b v hv hh' rest ih =>
    have h₃ := length_of_isVertexWeb hv
    have hpos : h'.length ≠ 0 := mt FreeMonoid.length_eq_zero.1 hh'
    change h.length + (f * b).length + min 1 (rest.length + 1) ≤
      2 * (rest.length + 1) + e.length
    rw [FreeMonoid.length_mul, length_star, FreeMonoid.length_mul] at h₃
    rw [FreeMonoid.length_mul]
    omega

/-- The loose comb is excluded: no comb of the free G2 pre-spider from `1` to `1` with legs
`11 11` has two vertices.
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
theorem comb_length_ne_two_loose
    (γ : g2Free.Comb ιG2 (.of 1) (.of 1) (.ofList [1, 1] * (.ofList [1, 1] * 1))) :
    γ.length ≠ 2 := by
  intro h₂
  have hb := comb_length_bound γ
  rw [h₂] at hb
  change 1 + 4 + min 1 2 ≤ 2 * 2 + 1 at hb
  omega

/-- The bare strand `β_{++} ∈ W(++ --)` of the oriented free pre-spider, as a compound web. -/
noncomputable def hBareTwo : hFree.W (sg [1, 1] * sg [-1, -1]) :=
  hFree.toSpiderData.compoundWeb ιH (s := sg [1, 1] * sg [-1, -1]) (.bare (sg [1, 1]))

/-- The H-web followed by the bare strand `β_{++}`: `hWeb ∘ β_{++} ∈ W(++ --)`. -/
noncomputable def hWebBare : hFree.W (sg [1, 1] * sg [-1, -1]) :=
  hFree.compose (a := sg [1, 1]) (b := sg [-1, -1]) (c := sg [-1, -1]) hWeb hBareTwo

/-- The cut path of `hWeb ∘ β_{++}` cutting off the clasp `[++]` of the source through the two legs
of the sink: the H-web lies on the clasp side, the bare strands beyond. The legs read `-` on the
clasp side, so the crossed word is their dual `++` (two strands crossed towards the clasp).
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
noncomputable def hCutTwo : CutPath hFree ιH (sg [1, 1]) (sg [-1, -1]) hWebBare :=
  ⟨sg [1, 1], hWeb, hBareTwo, ⟨hWebT, rfl⟩, ⟨.bare (sg [1, 1]), rfl⟩, rfl⟩

/-- The two-strand cut path crosses `++` and weighs `2λ₁`, the weight of the clasp `[++]` it cuts
off (`a2Weight [+, +] = 2λ₁`).
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
theorem a2CutWeight_hCutTwo :
    hCutTwo.word = sg [1, 1] ∧ a2CutWeight signs signs_star hCutTwo = ![2, 0] ∧
      a2wt (sg [1, 1]) = ![2, 0] := by
  refine ⟨rfl, ?_, ?_⟩ <;> (funext i; fin_cases i <;> decide)

/-- Of the two cut paths of the H-web cutting off `[++]`, the one through the middle edge (`λ₂`) is
strictly lower than the one along the sink's legs (`2λ₁`): `2λ₁ - λ₂ = α₁`.
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
theorem a2CutWeight_hCut_lt_hCutTwo :
    a2CutWeight signs signs_star hCut < a2CutWeight signs signs_star hCutTwo := by
  rw [a2CutWeight_hCut.2.2, a2CutWeight_hCutTwo.2.1]
  refine ⟨(dominanceLE_iff A_two _ _ _ _).2 ⟨1, 0, by omega, by omega⟩, fun h => ?_⟩
  obtain ⟨p, q, h₀, h₁⟩ := (dominanceLE_iff A_two _ _ _ _).1 h
  omega

/-- The source's convexity criterion on the H-web: the clasp `[++]` (weight `2λ₁`) is convex, since
the cut path through the middle edge weighs `λ₂ ≺ 2λ₁`; the H-web is zero in `W([++][--])`.
Catalogue: qt-def-cut-path-weight-of-a-cut-path-and-non-convex-clasp-a2. -/
theorem not_isNonConvex_hWeb :
    ¬ hFree.IsNonConvex ιH (fun a : Signs => a2wt (signs a)) (sg [1, 1]) (sg [-1, -1]) hWeb := by
  intro h
  have h₁ := h hCut
  change DominanceLE (A 2) (a2wt (signs (sg [1, 1]))) (a2wt (signs (sg [-1]))) at h₁
  have e₁ : a2wt (signs (sg [1, 1])) = ![2, 0] := by funext i; fin_cases i <;> decide
  have e₂ : a2wt (signs (sg [-1])) = ![0, 1] := by funext i; fin_cases i <;> decide
  rw [e₁, e₂] at h₁
  obtain ⟨p, q, h₀, h₂⟩ := (dominanceLE_iff A_two _ _ _ _).1 h₁
  omega

/-- The two-vertex comb: a vertex `+++` entered by `+`, joined by its face-side strand `+` to the
one-vertex comb `a2Comb`; legs `++`. -/
noncomputable def a2CombTwo : a2Free.Comb ιA2 (.of 1) (.of 1) (.of 1 * (.of 1 * 1)) :=
  .cons (h' := FreeMonoid.of 1) (ιA2 _ ⟨rfl⟩) (.gen _) (FreeMonoid.of_ne_one _) a2Comb

/-- A boundary arc of the web `comb ∘ T`, for a comb of the free A2 pre-spider and a term `T`. -/
noncomputable def a2ArcOf {e₁ e₂ f : FreeMonoid ℤˣ} (γ : a2Free.Comb ιA2 e₁ e₂ f)
    {c : FreeMonoid ℤˣ} (T : SpiderTerm A2Gen (star (star f) * c)) :
    BoundaryArc a2Free ιA2 e₁ e₂ c
      (a2Free.compose γ.web (a2Free.toSpiderData.compoundWeb ιA2 T)) :=
  ⟨f, γ, _, ⟨T, rfl⟩, rfl⟩

/-- The trivalent vertex `+++` as a term at the boundary word `(++)** +` of the legs of `a2CombTwo`
and one more endpoint. -/
def a2VtxAt : SpiderTerm A2Gen (star (star (.of 1 * (.of 1 * 1))) * .of 1) :=
  .label ⟨by apply FreeMonoid.toList.injective; decide⟩

/-- The web `a2CombTwo ∘ (+++)`: the triangle web, three vertices `+++` in a cycle, read from the
comb at its first two endpoints. -/
noncomputable def triangleWeb : a2Free.W (.of 1 * .of 1 * .of 1) :=
  a2Free.compose a2CombTwo.web (a2Free.toSpiderData.compoundWeb ιA2 a2VtxAt)

/-- The boundary arc of the triangle web between its first two endpoints, through two vertices.
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
noncomputable def triangleArc : BoundaryArc a2Free ιA2 (.of 1) (.of 1) (.of 1) triangleWeb :=
  a2ArcOf a2CombTwo a2VtxAt

/-- The arc of the triangle web through two vertices has exterior curvature `60°` (the source's
picture): `180° - 2·60°`.
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
theorem exteriorCurvature_triangleArc :
    triangleArc.comb.length = 2 ∧ triangleArc.exteriorCurvature = 60 := ⟨rfl, rfl⟩

/-- The three arcs `iArc` (one vertex, `120°`), `triangleArc` (two vertices, `60°`) and the
strand `cup` (`180°`) are distinct curvatures: the exterior curvature sees the number of vertices.
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
theorem exteriorCurvature_triangleArc_lt_iArc :
    triangleArc.exteriorCurvature < iArc.exteriorCurvature ∧
      iArc.exteriorCurvature < (arcOf (.cup (.of 1))).exteriorCurvature := by
  rw [exteriorCurvature_triangleArc.2, exteriorCurvature_iArc, exteriorCurvature_cup]
  omega

/-- `f ⊗ g` of `2 ∈ W(1 1*)` and `3 ∈ W(2 2*)` in the spider with rotations `-1` is `6`: not the
zero web, not the bare strand `1`, not either factor, not `-6` (a rotation dropped).
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider. -/
theorem tensor_test_signed :
    ((signed (FreeMonoid ℕ)).tensor (a := .of 1) (b := .of 1) (a' := .of 2) (b' := .of 2)
      (2 : ℤ) (3 : ℤ) : ℤ) = 6 := by
  rfl

/-- Gluing `2 ∈ W(1 (1 1)*)` to `3 ∈ W(1 1 1*)` along a strand in the scalar spider gives `6`: not
the zero web, not the bare strand `1`, not either piece.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-g2-spider. -/
theorem glue_test_scalar :
    ((scalar (FreeMonoid ℕ) ℤ).glue (h := .of 1) (f := .of 1) (h' := .of 1) (e := .of 1)
      (b := .of 1) (2 : ℤ) (3 : ℤ) : ℤ) = 6 := by
  rfl

/-- The B2 strip of the two diagonals of a bisected vertex `X = 5`, in the spider with rotations
`-1`, is `-25`: the turned tile is `-5`. Not `0`, not the empty strip `β_∅ = 1`, not `25`.
Catalogue: qt-def-cut-path-and-its-weight-for-the-clasped-b2-spider. -/
theorem stripWeb_test_bisect :
    ((signed (FreeMonoid ℕ)).stripWeb (b2CutTile _ (5 : ℤ)) [.bisect true, .bisect false] : ℤ) =
      -25 := by
  rfl

/-- One generator, of value `2`, at every boundary word. -/
def ιTwo : ∀ s, (fun _ : FreeMonoid ℕ => Unit) s → (scalar (FreeMonoid ℕ) ℤ).W s :=
  fun _ _ => (2 : ℤ)

/-- The one-vertex comb of the scalar spider with generators `2`: a vertex entered and left by `1`,
with one leg `1`. -/
def combTwoOne : (scalar (FreeMonoid ℕ) ℤ).Comb ιTwo (.of 1) (.of 1) (.of 1 * 1) :=
  .cons (h' := star (FreeMonoid.of 1)) (ιTwo _ ()) (.gen ()) (star_of_ne_one _)
    (.cup (FreeMonoid.of 1))

/-- The two-vertex comb of the scalar spider with generators `2`: legs `1 1`. -/
def combTwoTwo : (scalar (FreeMonoid ℕ) ℤ).Comb ιTwo (.of 1) (.of 1) (.of 1 * (.of 1 * 1)) :=
  .cons (h' := FreeMonoid.of 1) (ιTwo _ ()) (.gen ()) (FreeMonoid.of_ne_one _) combTwoOne

/-- The web of a two-vertex comb with vertices of value `2` is `4`, and of the one-vertex comb `2`:
not the zero web, not the bare strand `1` of the vertex-free comb `cup`.
Catalogue: qt-def-exterior-curvature-of-a-boundary-arc-of-a-web. -/
theorem comb_web_test :
    (Comb.web combTwoTwo : ℤ) = 4 ∧ (Comb.web combTwoOne : ℤ) = 2 := by
  exact ⟨rfl, rfl⟩

end Spider.CutPathSanity
