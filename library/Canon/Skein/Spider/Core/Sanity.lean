import Canon.Lemmas.ComplementaryLemmas.Skein.TensorSpider
import Canon.Skein.Spider.Core
import Mathlib.Tactic.IntervalCases

namespace Spider.CoreSanity

open Spider LinearSpiderData Kuperberg ComplementaryLemmas ComplementaryLemmas.HMove

universe u v w

/-- The scalar spider over `ℤ` with bare strands `b`. -/
abbrev scalarB (S : Type) [Monoid S] [StarMul S] (b : ℤ) : LinearSpiderData.{0, 0, 0} S ℤ where
  W _ := ModuleCat.of ℤ ℤ
  bare _ := b
  join _ _ := LinearMap.mul ℤ ℤ
  rotate _ _ := LinearMap.id
  stitch _ _ := LinearMap.id

/-- Generators `ℤ` at every boundary word, the generator `n` of value `n`. -/
def ιZ (S : Type) [Monoid S] [StarMul S] (b : ℤ) : ∀ s, (fun _ : S => ℤ) s → (scalarB S b).W s :=
  fun _ n => n

theorem memZ {S : Type} [Monoid S] [StarMul S] {b : ℤ} {s : S} (n : ℤ) :
    (n : (scalarB S b).W s) ∈ (scalarB S b).webs (ιZ S b) s := ⟨.label n, rfl⟩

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

/-- Sign strings with the A2 duality: `star` reverses and flips every sign. -/
def Signs : Type := FreeMonoid ℤˣ

instance : Monoid Signs := inferInstanceAs (Monoid (FreeMonoid ℤˣ))

instance : StarMul Signs where
  star a := FreeMonoid.reverse (FreeMonoid.map (fun u : ℤˣ => -u) a)
  star_involutive a := by
    change FreeMonoid.reverse (FreeMonoid.map _ (FreeMonoid.reverse (FreeMonoid.map _ a))) = a
    apply FreeMonoid.toList.injective
    change List.reverse (List.map _ (List.reverse (List.map _ _))) = _
    simp only [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def, neg_neg,
      List.map_id']
  star_mul a b := by
    apply FreeMonoid.toList.injective
    change List.reverse (List.map _ (FreeMonoid.toList a ++ FreeMonoid.toList b)) =
      List.reverse (List.map _ (FreeMonoid.toList b)) ++
        List.reverse (List.map _ (FreeMonoid.toList a))
    rw [List.map_append, List.reverse_append]

/-- The sign string with letters `l`. -/
def sg (l : List ℤˣ) : Signs := FreeMonoid.ofList l

section Webs

variable {S : Type u} [Monoid S] [StarMul S] {R : Type w} [CommRing R]
  {D : LinearSpiderData.{u, v, w} S R} {L : S → Type u} {ι : ∀ s, L s → D.W s}

theorem cast_mem_webs {a b : S} (h : a = b) (h' : (D.W a : Type v) = D.W b) {y : D.W a}
    (hy : y ∈ D.webs ι a) : cast h' y ∈ D.webs ι b := by
  subst h; rw [cast_eq]; exact hy

theorem rotate_mem_webs {a b : S} {y : D.W (a * b)} (hy : y ∈ D.webs ι _) :
    D.rotate a b y ∈ D.webs ι _ := by
  obtain ⟨T, rfl⟩ := hy; exact ⟨.rotate a b T, rfl⟩

theorem stitch_mem_webs {a b : S} {y : D.W (a * star a * b)} (hy : y ∈ D.webs ι _) :
    D.stitch a b y ∈ D.webs ι _ := by
  obtain ⟨T, rfl⟩ := hy; exact ⟨.stitch a b T, rfl⟩

theorem join_mem_webs {a b : S} {y : D.W a} {z : D.W b} (hy : y ∈ D.webs ι _)
    (hz : z ∈ D.webs ι _) : D.join a b y z ∈ D.webs ι _ := by
  obtain ⟨T, rfl⟩ := hy; obtain ⟨T', rfl⟩ := hz; exact ⟨.join T T', rfl⟩

theorem compose_mem_webs {a b c : S} {y : D.W (a * b)} {z : D.W (star b * c)}
    (hy : y ∈ D.webs ι _) (hz : z ∈ D.webs ι _) : D.compose y z ∈ D.webs ι _ := by
  unfold LinearSpiderData.compose SpiderData.midStitch
  exact rotate_mem_webs (stitch_mem_webs (cast_mem_webs (by simp only [mul_assoc]) _
    (rotate_mem_webs (cast_mem_webs (by simp only [mul_assoc]) _ (join_mem_webs hy hz)))))

end Webs

/-- The A2 H-web of vertices of values `2` and `3` has value `6`: both vertices, nothing else.
Catalogue: qt-def-h-web. -/
theorem hWeb_scalar :
    ((scalarB Signs 1).hWeb (sg [1]) (2 : ℤ) (3 : ℤ) : ℤ) = 6 := rfl

/-- The inverted A2 H-web of vertices of values `2` and `3` has value `6`.
Catalogue: qt-def-h-web. -/
theorem hWebInv_scalar :
    ((scalarB Signs 1).hWebInv (sg [1]) (2 : ℤ) (3 : ℤ) : ℤ) = 6 := rfl

/-- In any linear spider, the H-web of two webs (the generators) is a web.
Catalogue: qt-def-h-web. -/
theorem hWeb_mem_webs {S : Type u} [Monoid S] [StarMul S] {R : Type w} [CommRing R]
    {D : LinearSpiderData.{u, v, w} S R} {L : S → Type u} {ι : ∀ s, L s → D.W s} (x : S)
    {src : D.W (x * x * x)} {snk : D.W (star x * star x * star x)} (hs : src ∈ D.webs ι _)
    (hk : snk ∈ D.webs ι _) : D.hWeb x src snk ∈ D.webs ι _ := by
  unfold LinearSpiderData.hWeb
  exact cast_mem_webs (by simp only [star_mul, star_star, mul_assoc]) _ (rotate_mem_webs
    (cast_mem_webs (by simp only [mul_assoc]) _ (compose_mem_webs hs
      (cast_mem_webs (by simp only [mul_assoc]) _ hk))))

/-- In any linear spider, the inverted H-web of two webs is a web.
Catalogue: qt-def-h-web. -/
theorem hWebInv_mem_webs {S : Type u} [Monoid S] [StarMul S] {R : Type w} [CommRing R]
    {D : LinearSpiderData.{u, v, w} S R} {L : S → Type u} {ι : ∀ s, L s → D.W s} (x : S)
    {src : D.W (x * x * x)} {snk : D.W (star x * star x * star x)} (hs : src ∈ D.webs ι _)
    (hk : snk ∈ D.webs ι _) : D.hWebInv x src snk ∈ D.webs ι _ := by
  unfold LinearSpiderData.hWebInv
  exact cast_mem_webs (by simp only [star_mul, star_star, mul_assoc]) _ (rotate_mem_webs
    (cast_mem_webs (by simp only [mul_assoc]) _ (compose_mem_webs hs
      (cast_mem_webs (by simp only [mul_assoc]) _ hk))))

/-- An attached (inverted) H-web, `6 = hWebInv ∘ 1`, is deleted by the H-move: `6 ↦ 1`.
Catalogue: qt-def-h-move-a2-spider. -/
theorem isHMove_delete :
    (scalarB Signs 1).IsHMove (ιZ _ _) (sg [1]) (2 : ℤ) (3 : ℤ) (c := 1) (6 : ℤ) (1 : ℤ) :=
  ⟨memZ _, Or.inr (Or.inl ⟨1, memZ _, rfl, rfl⟩)⟩

/-- With bare strands of value `1`, the web `1` carries a bare strand at its endpoints: the H-move
reverses it (`1 ↦ 1`) and does not attach an H-web (`1 ↦ 6` is not an H-move).
Catalogue: qt-def-h-move-a2-spider. -/
theorem not_isHMove_attach_over_bare :
    ¬ (scalarB Signs 1).IsHMove (ιZ _ _) (sg [1]) (2 : ℤ) (3 : ℤ) (c := 1) (1 : ℤ) (6 : ℤ) := by
  rintro ⟨-, ⟨w₀, -, h1, h2⟩ | ⟨w₀, -, h1, -⟩ | ⟨h1, -, -⟩⟩
  · obtain ⟨a, ha, hb⟩ : ∃ a : ℤ, (1 : ℤ) = 1 * a ∧ (6 : ℤ) = 1 * a := ⟨w₀, h1, h2⟩
    omega
  · obtain ⟨a, ha⟩ : ∃ a : ℤ, (1 : ℤ) = 6 * a := ⟨w₀, h1⟩
    omega
  · exact h1 ⟨1, memZ _, rfl⟩

/-- With bare strands of value `0`, the web `2` carries neither a bare strand nor an H-web at its
endpoints, so the H-move attaches an H-web: `2 ↦ 12`.
Catalogue: qt-def-h-move-a2-spider. -/
theorem isHMove_attach :
    (scalarB Signs 0).IsHMove (ιZ _ _) (sg [1]) (2 : ℤ) (3 : ℤ) (c := 1) (2 : ℤ) (12 : ℤ) := by
  refine ⟨memZ _, Or.inr (Or.inr ⟨?_, ?_, rfl⟩)⟩
  · rintro ⟨w₀, -, h⟩
    obtain ⟨a, ha⟩ : ∃ a : ℤ, (2 : ℤ) = 0 * a := ⟨w₀, h⟩
    omega
  · rintro ⟨w₀, -, h⟩
    obtain ⟨a, ha⟩ : ∃ a : ℤ, (2 : ℤ) = 6 * a := ⟨w₀, h⟩
    omega

/-- The cut path of `6 ∈ W(2 1)` cutting off `[2]` through no strand, `6 = 6 ∘ 1`. -/
def q₀ : (scalarB M₁ 1).CutPath (ιZ _ _) (.ofAdd 2) (.ofAdd 1) (6 : ℤ) :=
  ⟨1, (6 : ℤ), (1 : ℤ), memZ _, memZ _, rfl⟩

theorem q₀_isMinimal : q₀.IsMinimal len₁ := ⟨trivial, fun _ _ _ => Nat.zero_le _⟩

/-- The core of `6 ∈ W(2 1)` relative to `[2]` is `1 ∈ W(∅ 1)`: everything on the clasp side of the
extremal cut path is cut away.
Catalogue: qt-def-core-of-a-basis-web-relative-to-a-clasp. -/
theorem isCore_six :
    (scalarB M₁ 1).IsCore (ιZ _ _) len₁ (s := .ofAdd 2) (c := .ofAdd 1) (6 : ℤ) 1 (1 : ℤ) := by
  refine ⟨q₀, ⟨q₀_isMinimal, fun q _ => ⟨q.outer, memZ _, q.eq_compose, (mul_one _).symm⟩⟩,
    rfl, HEq.rfl⟩

/-- The innermost minimal cut path (`6 = 1 ∘ 6`) does not give the core: `6` is not the core of `6`.
Catalogue: qt-def-core-of-a-basis-web-relative-to-a-clasp. -/
theorem not_isCore_innermost :
    ¬ (scalarB M₁ 1).IsCore (ιZ _ _) len₁ (s := .ofAdd 2) (c := .ofAdd 1) (6 : ℤ) 1 (6 : ℤ) := by
  rintro ⟨p, ⟨-, hext⟩, -, ho⟩
  obtain ⟨m, -, -, h2⟩ := hext q₀ q₀_isMinimal
  have e : p.outer = (6 : ℤ) := eq_of_heq ho
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (1 : ℤ) = a * 6 := ⟨m, by rw [← e]; exact h2⟩
  omega

/-- A core is cut off along a minimal cut path: `1` beyond a path through two strands (weight `2`,
not minimal) is not a core of `6`.
Catalogue: qt-def-core-of-a-basis-web-relative-to-a-clasp. -/
theorem not_isCore_nonminimal :
    ¬ (scalarB M₁ 1).IsCore (ιZ _ _) len₁ (s := .ofAdd 2) (c := .ofAdd 1) (6 : ℤ) (.ofAdd 2)
      (1 : ℤ) := by
  rintro ⟨p, ⟨hmin, -⟩, hw, -⟩
  have h := hmin.2 (j := q₀) trivial (Nat.zero_le _)
  simp only [CutPath.weight, hw] at h
  exact absurd h (by decide)

/-- Basis webs `6 ∈ W(s 1)` for `s` of length `2` only. -/
def B₂ : ∀ s : M₁, Set ((scalarB M₁ 1).W (s * .ofAdd 1)) := fun s => {y | len₁ s = 2 ∧ y = (6 : ℤ)}

/-- `1 ∈ W(∅ 1)` is a core of weight `2`.
Catalogue: qt-not-b-c-lambda-the-set-of-cores-of-weight-lambda. -/
theorem mem_coresOfWeight :
    (⟨1, (1 : ℤ)⟩ : (t : M₁) × (scalarB M₁ 1).W (t * .ofAdd 1)) ∈
      (scalarB M₁ 1).coresOfWeight (ιZ _ _) len₁ (.ofAdd 1) B₂ 2 :=
  ⟨.ofAdd 2, rfl, (6 : ℤ), ⟨rfl, rfl⟩, isCore_six⟩

/-- There are no cores of weight `3`: no clasp of weight `3` carries a basis web.
Catalogue: qt-not-b-c-lambda-the-set-of-cores-of-weight-lambda. -/
theorem not_mem_coresOfWeight :
    (⟨1, (1 : ℤ)⟩ : (t : M₁) × (scalarB M₁ 1).W (t * .ofAdd 1)) ∉
      (scalarB M₁ 1).coresOfWeight (ιZ _ _) len₁ (.ofAdd 1) B₂ 3 := by
  rintro ⟨s, hs, w, ⟨h2, -⟩, -⟩
  change len₁ s = 3 at hs
  omega

theorem hChain_val {c : Signs} {n : ℕ} {a b : (s : Signs) × (scalarB Signs 1).W (s * c)}
    (h : (scalarB Signs 1).HChain (sg [1]) (2 : ℤ) (3 : ℤ) c n a b) :
    (b.2 : ℤ) = 6 ^ n * a.2 := by
  induction h with
  | refl => simp only [pow_zero, one_mul]
  | attach u v _ ih => refine (congrArg (6 * ·) ih).trans ?_; ring
  | attachInv u v _ ih => refine (congrArg (6 * ·) ih).trans ?_; ring

theorem hChain_zero {c : Signs} {a b : (s : Signs) × (scalarB Signs 1).W (s * c)}
    (h : (scalarB Signs 1).HChain (sg [1]) (2 : ℤ) (3 : ℤ) c 0 a b) : a = b := by
  cases h; rfl

/-- The one-square chain `+- ↦ -+`, attaching one H-web. -/
theorem hChain_one : (scalarB Signs 1).HChain (sg [1]) (2 : ℤ) (3 : ℤ) 1 1
    ⟨sg [1, -1], (1 : ℤ)⟩ ⟨sg [-1, 1], (6 : ℤ)⟩ :=
  HChain.attach (D := scalarB Signs 1) (x := sg [1]) (src := (2 : ℤ)) (snk := (3 : ℤ)) (c := 1)
    (z := (1 : ℤ)) 1 1 (HChain.refl _)

/-- From `+-` to `-+` (one unit square) the stair step attaches one H-web: `1 ↦ 6`.
Catalogue: qt-con-stair-step-construction-of-a-basis-web-from-its-core. -/
theorem isStairStep_one_square :
    (scalarB Signs 1).IsStairStep (sg [1]) (2 : ℤ) (3 : ℤ) 1 (s := sg [1, -1]) (s' := sg [-1, 1])
      (1 : ℤ) (6 : ℤ) := by
  refine ⟨1, hChain_one, fun m w'' h => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := congrArg (fun y => FreeMonoid.toList (α := ℤˣ) y.1) (hChain_zero h)
    change FreeMonoid.toList (sg [1, -1]) = FreeMonoid.toList (sg [-1, 1]) at this
    exact absurd this (by decide)
  · exact hm

/-- The stair step attaches exactly one H-web per square: three H-webs (`+- ↦ -+ ↦ +- ↦ -+`,
value `216`) is not the stair step from `+-` to `-+`.
Catalogue: qt-con-stair-step-construction-of-a-basis-web-from-its-core. -/
theorem not_isStairStep_three :
    ¬ (scalarB Signs 1).IsStairStep (sg [1]) (2 : ℤ) (3 : ℤ) 1 (s := sg [1, -1]) (s' := sg [-1, 1])
      (1 : ℤ) (216 : ℤ) := by
  rintro ⟨n, h, hmin⟩
  have h1 := hmin 1 _ hChain_one
  have hv := hChain_val h
  change (216 : ℤ) = 6 ^ n * 1 at hv
  interval_cases n <;> norm_num at hv

/-- The B2/G2 H-web of vertices of value `2` has value `4`: two vertices.
Catalogue: qt-def-h-web-b2-and-g2-spiders. -/
theorem b2g2HWeb_scalar : (b2g2HWeb (scalarB (FreeMonoid ℕ) 1) (2 : ℤ) : ℤ) = 4 := rfl

/-- The inverse B2/G2 H-web of vertices of value `2` has value `4`.
Catalogue: qt-def-h-web-b2-and-g2-spiders. -/
theorem b2g2HWebInv_scalar : (b2g2HWebInv (scalarB (FreeMonoid ℕ) 1) (2 : ℤ) : ℤ) = 4 := rfl

/-- In any linear spider, the B2/G2 H-web of a web vertex is a web.
Catalogue: qt-def-h-web-b2-and-g2-spiders. -/
theorem b2g2HWeb_mem_webs {R : Type w} [CommRing R]
    {D : LinearSpiderData.{0, v, w} (FreeMonoid ℕ) R}
    {L : FreeMonoid ℕ → Type} {ι : ∀ s, L s → D.W s} {vtx : D.W (.ofList [1, 1, 2])}
    (hv : vtx ∈ D.webs ι _) : b2g2HWeb D vtx ∈ D.webs ι _ := by
  unfold Kuperberg.b2g2HWeb
  change _ ∈ D.webs ι (FreeMonoid.ofList [2, 1, 2] * FreeMonoid.of 1)
  apply rotate_mem_webs
  change _ ∈ D.webs ι (FreeMonoid.ofList [1, 2] * FreeMonoid.ofList [1, 2])
  apply compose_mem_webs
  · apply rotate_mem_webs
    exact hv
  · exact hv

/-- In any linear spider, the inverse B2/G2 H-web of a web vertex is a web.
Catalogue: qt-def-h-web-b2-and-g2-spiders. -/
theorem b2g2HWebInv_mem_webs {R : Type w} [CommRing R]
    {D : LinearSpiderData.{0, v, w} (FreeMonoid ℕ) R} {L : FreeMonoid ℕ → Type}
    {ι : ∀ s, L s → D.W s} {vtx : D.W (.ofList [1, 1, 2])} (hv : vtx ∈ D.webs ι _) :
    b2g2HWebInv D vtx ∈ D.webs ι _ := by
  unfold Kuperberg.b2g2HWebInv
  change _ ∈ D.webs ι (FreeMonoid.of 1 * FreeMonoid.ofList [2, 1, 2])
  apply rotate_mem_webs
  change _ ∈ D.webs ι (FreeMonoid.ofList [2, 1] * FreeMonoid.ofList [2, 1])
  apply compose_mem_webs
  · change _ ∈ D.webs ι (FreeMonoid.of 2 * FreeMonoid.ofList [1, 1])
    apply rotate_mem_webs
    exact hv
  · change _ ∈ D.webs ι (FreeMonoid.ofList [1, 2] * FreeMonoid.of 1)
    apply rotate_mem_webs
    exact hv

/-- An H-web at the endpoints, `4 = b2g2HWebInv ∘ 1`, is removed: `4 ↦ 1`.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem isB2G2HMove_delete :
    IsB2G2HMove (scalarB (FreeMonoid ℕ) 1) (2 : ℤ) (.b2 (5 : ℤ)) (ιZ _ _) (c := 1) (4 : ℤ)
      (1 : ℤ) :=
  ⟨memZ _, .inl (.inr (.inr (.inl ⟨memZ _, rfl⟩)))⟩

/-- A `Y` at the endpoints (`2 = y₁₂ ∘ 1`) is turned, `2 ↦ 2`; no H-web is attached to it (which
would give `(2 · 5) · 1 = 10`, after the double edge is replaced).
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem not_isB2G2HMove_attach_over_Y :
    ¬ IsB2G2HMove (scalarB (FreeMonoid ℕ) 1) (2 : ℤ) (.b2 (5 : ℤ)) (ιZ _ _) (c := 1) (2 : ℤ)
      (10 : ℤ) := by
  rintro ⟨-, (⟨w₀, -, h1, h2⟩ | ⟨T, hT, -⟩ | ⟨-, h1⟩ | ⟨w₁, -, h1, -⟩) | ⟨h1, -⟩⟩
  · obtain ⟨a, ha, hb⟩ : ∃ a : ℤ, (2 : ℤ) = 2 * a ∧ (10 : ℤ) = 2 * a := ⟨w₀, h1, h2⟩
    omega
  · cases hT
  · have h : (2 : ℤ) = 4 * 10 := h1
    omega
  · obtain ⟨a, ha⟩ : ∃ a : ℤ, (2 : ℤ) = 2 * 5 * a := ⟨w₁, h1⟩
    omega
  · exact h1 ⟨(2 : ℤ), .inl ⟨1, memZ _, rfl, rfl⟩⟩

/-- The odd web `3` has no `Y`, H-web or vertex at its endpoints: the H-web is attached, `3 ↦ 12`.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem isB2G2HMove_attach :
    IsB2G2HMove (scalarB (FreeMonoid ℕ) 1) (2 : ℤ) (.b2 (5 : ℤ)) (ιZ _ _) (c := 1) (3 : ℤ)
      (12 : ℤ) := by
  refine ⟨memZ _, .inr ⟨?_, .inr ⟨?_, rfl⟩⟩⟩
  · rintro ⟨w, ⟨w₀, -, h, -⟩ | ⟨T, hT, -⟩ | ⟨-, h⟩ | ⟨w₁, -, h, -⟩⟩
    · obtain ⟨a, ha⟩ : ∃ a : ℤ, (3 : ℤ) = 2 * a := ⟨w₀, h⟩
      omega
    · cases hT
    · obtain ⟨a, ha⟩ : ∃ a : ℤ, (3 : ℤ) = 4 * a := ⟨w, h⟩
      omega
    · obtain ⟨a, ha⟩ : ∃ a : ℤ, (3 : ℤ) = 2 * 5 * a := ⟨w₁, h⟩
      omega
  · rintro ⟨w, w₁, -, h, -⟩
    obtain ⟨a, ha⟩ : ∃ a : ℤ, (3 : ℤ) = 2 * 1 * a := ⟨w₁, h⟩
    omega

/-- At endpoints `2` and `1`, an H-web `4 = b2g2HWeb ∘ 1` is removed: `4 ↦ 1`.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem isB2G2HMoveRev_delete :
    IsB2G2HMoveRev (scalarB (FreeMonoid ℕ) 1) (2 : ℤ) (.b2 (5 : ℤ)) (ιZ _ _) (c := 1) (4 : ℤ)
      (1 : ℤ) :=
  ⟨memZ _, .inl (.inr (.inr (.inl ⟨memZ _, rfl⟩)))⟩

/-- At endpoints `2` and `1`, a `Y` (`2 = y₂₁ ∘ 1`) is turned, `2 ↦ 2`; no H-web is attached to it
(which would give `10`, after the double edge is replaced).
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem not_isB2G2HMoveRev_attach_over_Y :
    ¬ IsB2G2HMoveRev (scalarB (FreeMonoid ℕ) 1) (2 : ℤ) (.b2 (5 : ℤ)) (ιZ _ _) (c := 1) (2 : ℤ)
      (10 : ℤ) := by
  rintro ⟨-, (⟨w₀, -, h1, h2⟩ | ⟨T, hT, -⟩ | ⟨-, h1⟩ | ⟨w₁, -, h1, -⟩) | ⟨h1, -⟩⟩
  · obtain ⟨a, ha, hb⟩ : ∃ a : ℤ, (2 : ℤ) = 2 * a ∧ (10 : ℤ) = 2 * a := ⟨w₀, h1, h2⟩
    omega
  · cases hT
  · have h : (2 : ℤ) = 4 * 10 := h1
    omega
  · obtain ⟨a, ha⟩ : ∃ a : ℤ, (2 : ℤ) = 2 * 5 * a := ⟨w₁, h1⟩
    omega
  · exact h1 ⟨(2 : ℤ), .inl ⟨1, memZ _, rfl, rfl⟩⟩

/-- The generators of the term spider. -/
inductive Gen : FreeMonoid ℕ → Type
  | vtx : Gen (.ofList [1, 1, 2])
  | X : Gen (.ofList [1, 1, 1, 1])
  | u : Gen (.ofList [1, 1, 1])
  | e : Gen (.of 1)

/-- `1` on the generator `X`, else `0`. -/
def Gen.xCount : {s : FreeMonoid ℕ} → Gen s → ℕ
  | _, .X => 1
  | _, _ => 0

/-- The number of `X` in a term. -/
def nX : {s : FreeMonoid ℕ} → SpiderTerm Gen s → ℕ
  | _, .label l => l.xCount
  | _, .bare _ => 0
  | _, .join t t' => nX t + nX t'
  | _, .rotate _ _ t => nX t
  | _, .stitch _ _ t => nX t

/-- The word a composite `x ∘ y = ρ(σ_b(…))` is glued along. -/
def glued : {s : FreeMonoid ℕ} → SpiderTerm Gen s → Option (FreeMonoid ℕ)
  | _, .rotate _ _ (.stitch b _ _) => some b
  | _, _ => none

/-- The term spider. -/
noncomputable abbrev TD : LinearSpiderData (FreeMonoid ℕ) ℤ := termData ℤ Gen

/-- Generators are their own terms. -/
noncomputable def ιG : ∀ s, Gen s → TD.W s := fun _ l => Finsupp.single (SpiderTerm.label l) 1

theorem nX_cast {s s' : FreeMonoid ℕ} (h : s = s') (t : SpiderTerm Gen s) :
    nX (cast (congrArg (SpiderTerm Gen) h) t) = nX t := by subst h; rfl

theorem cast_single {s s' : FreeMonoid ℕ} (h : s = s') (h' : (TD.W s : Type) = TD.W s')
    (t : SpiderTerm Gen s) :
    cast h' (Finsupp.single t (1 : ℤ)) =
      Finsupp.single (cast (congrArg (SpiderTerm Gen) h) t) 1 := by
  subst h; rfl

theorem join_single {a b : FreeMonoid ℕ} (t : SpiderTerm Gen a) (y : TD.W b) :
    TD.join a b (Finsupp.single t 1) y = Finsupp.mapDomain (SpiderTerm.join t) y := by
  show (Finsupp.linearCombination ℤ (fun t => Finsupp.lmapDomain ℤ ℤ (SpiderTerm.join (b := b) t))
    (Finsupp.single t (1 : ℤ))) y = _
  rw [Finsupp.linearCombination_single, one_smul]; rfl

theorem rotate_single (a b : FreeMonoid ℕ) (t : SpiderTerm Gen (a * b)) :
    TD.rotate a b (Finsupp.single t 1) = Finsupp.single (.rotate a b t) 1 :=
  Finsupp.mapDomain_single

theorem bare_eq (a : FreeMonoid ℕ) : TD.bare a = Finsupp.single (.bare a) 1 := rfl

theorem compoundWeb_eq {s : FreeMonoid ℕ} (t : SpiderTerm Gen s) :
    TD.toSpiderData.compoundWeb ιG t = Finsupp.single t 1 := by
  induction t with
  | label l => rfl
  | bare a => rfl
  | join x y hx hy =>
    simp only [SpiderData.compoundWeb, hx, hy]
    exact (join_single _ _).trans Finsupp.mapDomain_single
  | rotate a b t ht =>
    simp only [SpiderData.compoundWeb, ht]; exact Finsupp.mapDomain_single
  | stitch a b t ht =>
    simp only [SpiderData.compoundWeb, ht]; exact Finsupp.mapDomain_single

theorem mem_websG {s : FreeMonoid ℕ} {v : TD.W s} {t : SpiderTerm Gen s}
    (h : v = Finsupp.single t 1) : v ∈ TD.webs ιG s := ⟨t, (compoundWeb_eq t).trans h.symm⟩

theorem eq_single_of_mem_websG {s : FreeMonoid ℕ} {v : TD.W s} (h : v ∈ TD.webs ιG s) :
    ∃ t, v = Finsupp.single t 1 := by
  obtain ⟨t, rfl⟩ := h; exact ⟨t, compoundWeb_eq t⟩

/-- The term of `t ∘ t'`. -/
def composeT {a b c : FreeMonoid ℕ} (t : SpiderTerm Gen (a * b))
    (t' : SpiderTerm Gen (star b * c)) : SpiderTerm Gen (a * c) :=
  .rotate c a (.stitch b (c * a) (cast (congrArg (SpiderTerm Gen) (mul_assoc _ c a))
    (.rotate a _ (cast (congrArg (SpiderTerm Gen) (by simp only [mul_assoc])) (.join t t')))))

theorem compose_single {a b c : FreeMonoid ℕ} (t : SpiderTerm Gen (a * b))
    (t' : SpiderTerm Gen (star b * c)) :
    TD.compose (Finsupp.single t 1) (Finsupp.single t' 1) = Finsupp.single (composeT t t') 1 := by
  unfold LinearSpiderData.compose SpiderData.midStitch
  erw [join_single, Finsupp.mapDomain_single,
    cast_single (by simp only [mul_assoc] : a * b * (star b * c) = a * (b * star b * c))]
  change Finsupp.mapDomain _ (Finsupp.mapDomain _ (cast _ (Finsupp.mapDomain _ _))) = _
  erw [Finsupp.mapDomain_single, cast_single (mul_assoc (b * star b) c a),
    Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rfl

/-- The term of `f ⊗ g`. -/
def tensorT {a b a' b' : FreeMonoid ℕ} (f : SpiderTerm Gen (a * star b))
    (g : SpiderTerm Gen (a' * star b')) : SpiderTerm Gen (a * a' * star (b * b')) :=
  cast (congrArg (SpiderTerm Gen) (by simp only [star_mul, mul_assoc]))
    (.rotate (a' * star b' * star b) a (cast (congrArg (SpiderTerm Gen)
      (by simp only [mul_assoc])) (.join g (.rotate a (star b) f))))

theorem tensor_single {a b a' b' : FreeMonoid ℕ} (f : SpiderTerm Gen (a * star b))
    (g : SpiderTerm Gen (a' * star b')) :
    TD.tensor (Finsupp.single f 1) (Finsupp.single g 1) = Finsupp.single (tensorT f g) 1 := by
  unfold LinearSpiderData.tensor
  erw [rotate_single, join_single, Finsupp.mapDomain_single,
    cast_single (by simp only [mul_assoc] :
      a' * star b' * (star b * a) = a' * star b' * star b * a),
    rotate_single, cast_single (by simp only [star_mul, mul_assoc] :
      a * (a' * star b' * star b) = a * a' * star (b * b'))]
  rfl

theorem nX_composeT {a b c : FreeMonoid ℕ} (t : SpiderTerm Gen (a * b))
    (t' : SpiderTerm Gen (star b * c)) : nX (composeT t t') = nX t + nX t' := by
  unfold composeT
  rw [nX, nX, nX_cast, nX, nX_cast, nX] <;> simp only [mul_assoc]

theorem nX_tensorT {a b a' b' : FreeMonoid ℕ} (f : SpiderTerm Gen (a * star b))
    (g : SpiderTerm Gen (a' * star b')) : nX (tensorT f g) = nX g + nX f := by
  unfold tensorT
  rw [nX_cast, nX, nX_cast, nX, nX] <;> simp only [star_mul, mul_assoc]

theorem ne_of_length {b b' : FreeMonoid ℕ} (h : b.toList.length ≠ b'.toList.length) : b ≠ b' :=
  fun e => h (e ▸ rfl)

/-- A single term glued along `b₀ ≠ b` is not a composite along `b`. -/
theorem ne_compose_of_glued {a b c b₀ : FreeMonoid ℕ} {v : TD.W (a * c)}
    {T : SpiderTerm Gen (a * c)} (hv : v = Finsupp.single T 1) (hT : glued T = some b₀)
    (hb : b₀ ≠ b) {x : TD.W (a * b)} (hx : ∃ X, x = Finsupp.single X 1)
    {y : TD.W (star b * c)} (hy : y ∈ TD.webs ιG _) : v ≠ TD.compose x y := by
  intro h
  obtain ⟨X, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := eq_single_of_mem_websG hy
  have e := (Finsupp.single_left_inj one_ne_zero).1 (hv.symm.trans (h.trans (compose_single X t)))
  exact hb (Option.some.inj (hT.symm.trans (congrArg glued e)))

/-- A single term with fewer `X` than `x` is not a composite `x ∘ y`. -/
theorem ne_compose_of_nX {a b c : FreeMonoid ℕ} {v : TD.W (a * c)}
    {T : SpiderTerm Gen (a * c)} (hv : v = Finsupp.single T 1) {x : TD.W (a * b)}
    {X : SpiderTerm Gen (a * b)} (hx : x = Finsupp.single X 1) (hT : nX T = 0) (hX : nX X = 1)
    {y : TD.W (star b * c)} (hy : y ∈ TD.webs ιG _) : v ≠ TD.compose x y := by
  intro h
  subst hx
  obtain ⟨t, rfl⟩ := eq_single_of_mem_websG hy
  have e := (Finsupp.single_left_inj one_ne_zero).1 (hv.symm.trans (h.trans (compose_single X t)))
  have := congrArg nX e
  rw [nX_composeT] at this
  omega

/-- The vertices of type `112`, `1111` and `111`, and a web `e ∈ W(1)`. -/
noncomputable def vG : TD.W (.ofList [1, 1, 2]) := ιG _ .vtx
noncomputable def XG : TD.W (.ofList [1, 1, 1, 1]) := ιG _ .X
noncomputable def uG : TD.W (.ofList [1, 1, 1]) := ιG _ .u
noncomputable def eG : TD.W (.of 1) := ιG _ .e

/-- The terms of the parts that the H-moves exchange. -/
def y₁₂T : SpiderTerm Gen (FreeMonoid.ofList [1, 2] * FreeMonoid.of 1) :=
  .rotate (FreeMonoid.of 1) (FreeMonoid.ofList [1, 2]) (.label Gen.vtx)
def y₂₁T : SpiderTerm Gen (FreeMonoid.of 2 * star (FreeMonoid.ofList [1, 1])) :=
  .rotate (FreeMonoid.ofList [1, 1]) (FreeMonoid.of 2) (.label Gen.vtx)
def h₁₂T : SpiderTerm Gen (FreeMonoid.ofList [1, 2] * FreeMonoid.ofList [1, 1]) :=
  .rotate (FreeMonoid.of 1) (FreeMonoid.ofList [1, 2, 1])
    (composeT (a := FreeMonoid.ofList [1, 1]) (b := FreeMonoid.of 1)
      (c := FreeMonoid.ofList [2, 1]) (.label Gen.u) y₁₂T)
def h₂₁T : SpiderTerm Gen (FreeMonoid.ofList [2, 1] * FreeMonoid.ofList [1, 1]) :=
  .rotate (FreeMonoid.of 1) (FreeMonoid.ofList [2, 1, 1])
    (composeT (a := FreeMonoid.ofList [1, 2]) (b := FreeMonoid.of 1)
      (c := FreeMonoid.ofList [1, 1]) y₁₂T (.label Gen.u))
def v₁₂T : SpiderTerm Gen (FreeMonoid.ofList [1, 2] * star (FreeMonoid.ofList [1, 1, 1])) :=
  tensorT (a := FreeMonoid.of 1) (b := FreeMonoid.of 1) (.bare (FreeMonoid.of 1)) y₂₁T
def v₂₁T : SpiderTerm Gen (FreeMonoid.ofList [2, 1] * star (FreeMonoid.ofList [1, 1, 1])) :=
  tensorT (a := FreeMonoid.of 2) (a' := FreeMonoid.of 1) (b' := FreeMonoid.of 1) y₂₁T
    (.bare (FreeMonoid.of 1))
def x₁₂T : SpiderTerm Gen (FreeMonoid.ofList [1, 2] * star (FreeMonoid.ofList [1, 1, 1])) :=
  .rotate (FreeMonoid.ofList [2, 1, 1, 1]) (FreeMonoid.of 1)
    (composeT (a := FreeMonoid.ofList [2, 1]) (b := FreeMonoid.of 1)
      (c := FreeMonoid.ofList [1, 1, 1]) y₂₁T
      (.rotate (FreeMonoid.of 1) (FreeMonoid.ofList [1, 1, 1]) (.label Gen.X)))
def x₂₁T : SpiderTerm Gen (FreeMonoid.ofList [2, 1] * star (FreeMonoid.ofList [1, 1, 1])) :=
  .rotate (FreeMonoid.of 1) (FreeMonoid.ofList [2, 1, 1, 1])
    (composeT (a := FreeMonoid.ofList [1, 2]) (b := FreeMonoid.of 1)
      (c := FreeMonoid.ofList [1, 1, 1]) y₁₂T (.label Gen.X))

theorem y₁₂_eq : y₁₂ vG = Finsupp.single y₁₂T 1 := by unfold y₁₂; exact rotate_single _ _ _
theorem y₂₁_eq : y₂₁ vG = Finsupp.single y₂₁T 1 := by unfold y₂₁; exact rotate_single _ _ _
theorem h₁₂_eq : h₁₂ vG uG = Finsupp.single h₁₂T 1 := by
  unfold h₁₂ uG ιG; rw [y₁₂_eq]; erw [compose_single, rotate_single]; rfl
theorem h₂₁_eq : h₂₁ vG uG = Finsupp.single h₂₁T 1 := by
  unfold h₂₁ uG ιG; rw [y₁₂_eq]; erw [compose_single, rotate_single]; rfl
theorem v₁₂_eq : v₁₂ vG = Finsupp.single v₁₂T 1 := by
  unfold v₁₂; rw [y₂₁_eq, bare_eq]
  exact tensor_single (a := .of 1) (b := .of 1) (a' := .of 2) (b' := .ofList [1, 1]) _ _
theorem v₂₁_eq : v₂₁ vG = Finsupp.single v₂₁T 1 := by
  unfold v₂₁; rw [y₂₁_eq, bare_eq]
  exact tensor_single (a := .of 2) (b := .ofList [1, 1]) (a' := .of 1) (b' := .of 1) _ _
theorem x₁₂_eq : x₁₂ vG (.b2 XG) = Finsupp.single x₁₂T 1 := by
  unfold x₁₂ SingleVertex.contraction XG ιG; rw [y₂₁_eq]
  erw [rotate_single, compose_single, rotate_single]; rfl
theorem x₂₁_eq : x₂₁ vG (.b2 XG) = Finsupp.single x₂₁T 1 := by
  unfold x₂₁ SingleVertex.contraction XG ιG; rw [y₁₂_eq]; erw [compose_single, rotate_single]; rfl
theorem x₁₂_g2_eq : ∃ X, x₁₂ vG (.g2 uG) = Finsupp.single X 1 := by
  refine eq_single_of_mem_websG (rotate_mem_webs (a := FreeMonoid.ofList [2, 1, 1, 1])
    (b := FreeMonoid.of 1) (compose_mem_webs (a := FreeMonoid.ofList [2, 1]) (b := FreeMonoid.of 1)
      (c := FreeMonoid.ofList [1, 1, 1]) ?_ ?_))
  · exact rotate_mem_webs (a := FreeMonoid.ofList [1, 1]) (b := FreeMonoid.of 2) (mem_websG rfl)
  · refine rotate_mem_webs (a := FreeMonoid.of 1) (b := FreeMonoid.ofList [1, 1, 1])
      (rotate_mem_webs (a := FreeMonoid.ofList [1, 1, 1]) (b := FreeMonoid.of 1) ?_)
    exact compose_mem_webs (a := FreeMonoid.ofList [1, 1]) (b := FreeMonoid.of 1)
      (c := FreeMonoid.ofList [1, 1]) (mem_websG rfl) (mem_websG rfl)
theorem b2g2HWeb_eq : ∃ T, b2g2HWeb TD vG = Finsupp.single T 1 := by
  exact ⟨_, by unfold b2g2HWeb vG ιG; erw [rotate_single, compose_single, rotate_single]; exact rfl⟩
theorem b2g2HWebInv_eq : ∃ T, b2g2HWebInv TD vG = Finsupp.single T 1 := by
  exact ⟨_, by
    unfold b2g2HWebInv vG ιG; erw [rotate_single, rotate_single, compose_single, rotate_single]
    exact rfl⟩

theorem nX_v₁₂T : nX v₁₂T = 0 := by unfold v₁₂T; erw [nX_tensorT]; rfl
theorem nX_v₂₁T : nX v₂₁T = 0 := by unfold v₂₁T; erw [nX_tensorT]; rfl
theorem nX_x₁₂T : nX x₁₂T = 1 := by unfold x₁₂T; erw [nX]; rfl
theorem nX_x₂₁T : nX x₂₁T = 1 := by unfold x₂₁T; erw [nX]; rfl

theorem nX_v₁₂_u : nX (composeT v₁₂T (.label Gen.u)) = 0 := by erw [nX_composeT, nX_v₁₂T]
theorem nX_v₂₁_u : nX (composeT v₂₁T (.label Gen.u)) = 0 := by erw [nX_composeT, nX_v₂₁T]

theorem h₁₂_bare_eq : TD.compose (h₁₂ vG uG) (TD.bare (.of 1)) =
    Finsupp.single (composeT (c := 1) h₁₂T (.bare (FreeMonoid.of 1))) 1 := by
  rw [h₁₂_eq, bare_eq]; exact compose_single _ _
theorem v₁₂_u_eq : TD.compose (v₁₂ vG) uG = Finsupp.single (composeT v₁₂T (.label .u)) 1 := by
  rw [v₁₂_eq]; exact compose_single _ _
theorem v₂₁_u_eq : TD.compose (v₂₁ vG) uG = Finsupp.single (composeT v₂₁T (.label .u)) 1 := by
  rw [v₂₁_eq]; exact compose_single _ _
theorem x₁₂_u_eq :
    TD.compose (x₁₂ vG (.b2 XG)) uG = Finsupp.single (composeT x₁₂T (.label .u)) 1 := by
  rw [x₁₂_eq]; exact compose_single _ _
theorem x₂₁_u_eq :
    TD.compose (x₂₁ vG (.b2 XG)) uG = Finsupp.single (composeT x₂₁T (.label .u)) 1 := by
  rw [x₂₁_eq]; exact compose_single _ _

/-- The type-`2` endpoint of `v₁₂ ∘ u` ends at a vertex, and none of the exceptional cases applies:
an H-web is attached, and the double edge replaced.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem isB2G2HMove_contract :
    IsB2G2HMove TD vG (.b2 XG) ιG (c := 1) (TD.compose (v₁₂ vG) uG)
      (TD.compose (x₂₁ vG (.b2 XG)) uG) := by
  refine ⟨mem_websG v₁₂_u_eq, .inr ⟨?_, .inl ⟨uG, mem_websG rfl, rfl, rfl⟩⟩⟩
  rintro ⟨w', ⟨w₀, hw₀, h, -⟩ | ⟨T, hT, -⟩ | ⟨hw₀, h⟩ | ⟨w₁, hw₁, h, -⟩⟩
  · exact ne_compose_of_glued v₁₂_u_eq rfl (ne_of_length (by decide)) ⟨_, y₁₂_eq⟩ hw₀ h
  · cases hT
  · exact ne_compose_of_glued v₁₂_u_eq rfl (ne_of_length (by decide)) b2g2HWebInv_eq hw₀ h
  · exact ne_compose_of_nX v₁₂_u_eq x₁₂_eq nX_v₁₂_u nX_x₁₂T hw₁ h

/-- If the type-`2` endpoint ends at a vertex, the H-move does not leave the double edge that the
H-web makes.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem not_isB2G2HMove_attach_at_vertex :
    ¬ IsB2G2HMove TD vG (.b2 XG) ιG (c := 1) (TD.compose (v₁₂ vG) uG)
      (TD.compose (b2g2HWeb TD vG) (TD.compose (v₁₂ vG) uG)) := by
  obtain ⟨H, hH⟩ := b2g2HWeb_eq
  have hw' := (congrArg₂ TD.compose hH v₁₂_u_eq).trans (compose_single H _)
  rintro ⟨-, (⟨w₀, hw₀, h, -⟩ | ⟨T, hT, -⟩ | ⟨hw₀, h⟩ | ⟨w₁, hw₁, h, -⟩) |
    ⟨-, ⟨w₁, hw₁, -, h⟩ | ⟨h, -⟩⟩⟩
  · exact ne_compose_of_glued v₁₂_u_eq rfl (ne_of_length (by decide)) ⟨_, y₁₂_eq⟩ hw₀ h
  · cases hT
  · exact ne_compose_of_glued v₁₂_u_eq rfl (ne_of_length (by decide)) b2g2HWebInv_eq hw₀ h
  · exact ne_compose_of_nX v₁₂_u_eq x₁₂_eq nX_v₁₂_u nX_x₁₂T hw₁ h
  · exact ne_compose_of_glued hw' rfl (ne_of_length (by decide)) ⟨_, x₂₁_eq⟩ hw₁ h
  · exact h ⟨_, uG, mem_websG rfl, rfl, rfl⟩

/-- A `Y` at the endpoints is turned.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem isB2G2HMove_turn_Y :
    IsB2G2HMove TD vG (.b2 XG) ιG (c := 1) (TD.compose (y₁₂ vG) eG) (TD.compose (y₂₁ vG) eG) := by
  refine ⟨mem_websG (t := composeT (c := 1) y₁₂T (.label Gen.e)) ?_,
    .inl (.inl ⟨eG, mem_websG rfl, rfl, rfl⟩)⟩
  rw [y₁₂_eq]; exact compose_single _ _

/-- In the `G₂` spider, an `H` with one strand of type `2` at the endpoints is turned.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem isB2G2HMove_turn_H :
    IsB2G2HMove TD vG (.g2 uG) ιG (c := 1) (TD.compose (h₁₂ vG uG) (TD.bare (.of 1)))
      (TD.compose (h₂₁ vG uG) (TD.bare (.of 1))) :=
  ⟨mem_websG h₁₂_bare_eq, .inl (.inr (.inl ⟨uG, rfl, TD.bare (.of 1), mem_websG rfl, rfl, rfl⟩))⟩

/-- In the `G₂` spider, no H-web is attached to an `H` with one strand of type `2`.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem not_isB2G2HMove_attach_over_H :
    ¬ IsB2G2HMove TD vG (.g2 uG) ιG (c := 1) (TD.compose (h₁₂ vG uG) (TD.bare (.of 1)))
      (TD.compose (b2g2HWeb TD vG) (TD.compose (h₁₂ vG uG) (TD.bare (.of 1)))) := by
  obtain ⟨H, hH⟩ := b2g2HWeb_eq
  obtain ⟨X, hX⟩ := x₁₂_g2_eq
  have hw' := (congrArg₂ TD.compose hH h₁₂_bare_eq).trans (compose_single H _)
  have ne (a : ℕ) (l : List ℕ) (h : [1, 1] ≠ a :: l) :
      FreeMonoid.ofList [1, 1] ≠ FreeMonoid.ofList (a :: l) := h
  rintro ⟨-, (⟨w₀, hw₀, h, -⟩ | ⟨T, hT, w₀, hw₀, -, h⟩ | ⟨hw₀, h⟩ | ⟨w₁, hw₁, h, -⟩) | ⟨h, -⟩⟩
  · exact ne_compose_of_glued h₁₂_bare_eq rfl (ne_of_length (by decide)) ⟨_, y₁₂_eq⟩ hw₀ h
  · cases hT
    exact ne_compose_of_glued hw' rfl (ne _ _ (by decide)).symm ⟨_, h₂₁_eq⟩ hw₀ h
  · exact ne_compose_of_glued h₁₂_bare_eq rfl (ne _ _ (by decide)) b2g2HWebInv_eq hw₀ h
  · exact ne_compose_of_glued h₁₂_bare_eq rfl (ne_of_length (by decide)) ⟨_, hX⟩ hw₁ h
  · exact h ⟨_, .inr (.inl ⟨uG, rfl, TD.bare (.of 1), mem_websG rfl, rfl, rfl⟩)⟩

/-- An H-web whose double edge was replaced is removed, after the double edge is restored.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem isB2G2HMove_undo :
    IsB2G2HMove TD vG (.b2 XG) ιG (c := 1) (TD.compose (x₁₂ vG (.b2 XG)) uG)
      (TD.compose (v₂₁ vG) uG) :=
  ⟨mem_websG x₁₂_u_eq, .inl (.inr (.inr (.inr ⟨uG, mem_websG rfl, rfl, rfl⟩)))⟩

/-- No second H-web is attached to such an H-web.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem not_isB2G2HMove_attach_over_x₁₂ :
    ¬ IsB2G2HMove TD vG (.b2 XG) ιG (c := 1) (TD.compose (x₁₂ vG (.b2 XG)) uG)
      (TD.compose (b2g2HWeb TD vG) (TD.compose (x₁₂ vG (.b2 XG)) uG)) := by
  obtain ⟨H, hH⟩ := b2g2HWeb_eq
  have hw' := (congrArg₂ TD.compose hH x₁₂_u_eq).trans (compose_single H _)
  rintro ⟨-, (⟨w₀, hw₀, h, -⟩ | ⟨T, hT, -⟩ | ⟨hw₀, h⟩ | ⟨w₁, hw₁, -, h⟩) | ⟨h, -⟩⟩
  · exact ne_compose_of_glued x₁₂_u_eq rfl (ne_of_length (by decide)) ⟨_, y₁₂_eq⟩ hw₀ h
  · cases hT
  · exact ne_compose_of_glued x₁₂_u_eq rfl (ne_of_length (by decide)) b2g2HWebInv_eq hw₀ h
  · exact ne_compose_of_glued hw' rfl (ne_of_length (by decide)) ⟨_, v₂₁_eq⟩ hw₁ h
  · exact h ⟨_, .inr (.inr (.inr ⟨uG, mem_websG rfl, rfl, rfl⟩))⟩

/-- At endpoints `2` and `1`, the inverse of `isB2G2HMove_undo`.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem isB2G2HMoveRev_contract :
    IsB2G2HMoveRev TD vG (.b2 XG) ιG (c := 1) (TD.compose (v₂₁ vG) uG)
      (TD.compose (x₁₂ vG (.b2 XG)) uG) := by
  refine ⟨mem_websG v₂₁_u_eq, .inr ⟨?_, .inl ⟨uG, mem_websG rfl, rfl, rfl⟩⟩⟩
  rintro ⟨w', ⟨w₀, hw₀, h, -⟩ | ⟨T, hT, -⟩ | ⟨hw₀, h⟩ | ⟨w₁, hw₁, h, -⟩⟩
  · exact ne_compose_of_glued v₂₁_u_eq rfl (ne_of_length (by decide)) ⟨_, y₂₁_eq⟩ hw₀ h
  · cases hT
  · exact ne_compose_of_glued v₂₁_u_eq rfl (ne_of_length (by decide)) b2g2HWeb_eq hw₀ h
  · exact ne_compose_of_nX v₂₁_u_eq x₂₁_eq nX_v₂₁_u nX_x₂₁T hw₁ h

/-- At endpoints `2` and `1`, the inverse of `isB2G2HMove_contract`.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem isB2G2HMoveRev_undo :
    IsB2G2HMoveRev TD vG (.b2 XG) ιG (c := 1) (TD.compose (x₂₁ vG (.b2 XG)) uG)
      (TD.compose (v₁₂ vG) uG) :=
  ⟨mem_websG x₂₁_u_eq, .inl (.inr (.inr (.inr ⟨uG, mem_websG rfl, rfl, rfl⟩)))⟩

/-- At endpoints `2` and `1`, a `Y` is turned.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem isB2G2HMoveRev_turn_Y :
    IsB2G2HMoveRev TD vG (.b2 XG) ιG (c := 1) (TD.compose (y₂₁ vG) eG)
      (TD.compose (y₁₂ vG) eG) := by
  refine ⟨mem_websG (t := composeT (a := .ofList [2, 1]) (b := .of 1) (c := 1) y₂₁T
    (.label Gen.e)) ?_, .inl (.inl ⟨eG, mem_websG rfl, rfl, rfl⟩)⟩
  rw [y₂₁_eq]; exact compose_single _ _

end Spider.CoreSanity

namespace Spider.CoreTensorRows

open Spider LinearSpiderData Kuperberg ComplementaryLemmas ComplementaryLemmas.HMove

/-! In the spider of tensors the double edge is itself a web that may stand for it. Then replacing
the double edge changes nothing, so `x₂₁` and `x₁₂` are H-webs attached at a vertex. -/

variable (v : List Bool → ℤ)

/-- The double edge that joins the first two legs to the last two. -/
def doubleEdge : tensorSpider.W (.ofList [1, 1, 1, 1]) :=
  tensorSpider.compose (a := .ofList [1, 1]) (b := .of 2) (c := .ofList [1, 1]) v
    (y₂₁ (D := tensorSpider) v)

theorem b2g2HWeb_apply (a b c d : Bool) :
    (b2g2HWeb tensorSpider v : List Bool → ℤ) [a, b, c, d] =
      v [false, d, a] * v [false, b, c] + v [true, d, a] * v [true, b, c] := rfl

theorem b2g2HWebInv_apply (a b c d : Bool) :
    (b2g2HWebInv tensorSpider v : List Bool → ℤ) [a, b, c, d] =
      v [c, false, b] * v [a, false, d] + v [c, true, b] * v [a, true, d] := rfl

theorem v₁₂_apply (a b c d e : Bool) :
    (v₁₂ (D := tensorSpider) v : List Bool → ℤ) [a, b, c, d, e] =
      v [c, d, b] * (if [a] = [e] then 1 else 0) := rfl

theorem v₂₁_apply (a b c d e : Bool) :
    (v₂₁ (D := tensorSpider) v : List Bool → ℤ) [a, b, c, d, e] =
      (if [b] = [c] then 1 else 0) * v [d, e, a] := rfl

/-- If the double edge is replaced by itself, `x₂₁` is the H-web attached to `v₁₂`.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem x₂₁_doubleEdge (a b c d e : Bool) :
    (x₂₁ (D := tensorSpider) v (.b2 (doubleEdge v)) : List Bool → ℤ) [a, b, c, d, e] =
      (tensorSpider.compose (a := .ofList [2, 1]) (b := star (.ofList [1, 2]))
        (c := star (.ofList [1, 1, 1])) (b2g2HWeb tensorSpider v) (v₁₂ (D := tensorSpider) v) :
          List Bool → ℤ) [a, b, c, d, e] := by
  change v [false, e, a] *
        (v [false, b, false] * v [c, d, false] + v [false, b, true] * v [c, d, true]) +
      v [true, e, a] *
        (v [true, b, false] * v [c, d, false] + v [true, b, true] * v [c, d, true]) =
    ((b2g2HWeb tensorSpider v : List Bool → ℤ) [a, b, false, false] *
          (v₁₂ (D := tensorSpider) v : List Bool → ℤ) [false, false, c, d, e] +
        (b2g2HWeb tensorSpider v : List Bool → ℤ) [a, b, false, true] *
          (v₁₂ (D := tensorSpider) v : List Bool → ℤ) [true, false, c, d, e]) +
      ((b2g2HWeb tensorSpider v : List Bool → ℤ) [a, b, true, false] *
          (v₁₂ (D := tensorSpider) v : List Bool → ℤ) [false, true, c, d, e] +
        (b2g2HWeb tensorSpider v : List Bool → ℤ) [a, b, true, true] *
          (v₁₂ (D := tensorSpider) v : List Bool → ℤ) [true, true, c, d, e])
  simp only [b2g2HWeb_apply, v₁₂_apply]
  cases e <;> simp <;> ring

/-- If the double edge is replaced by itself, `x₁₂` is the H-web attached to `v₂₁`.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem x₁₂_doubleEdge (a b c d e : Bool) :
    (x₁₂ (D := tensorSpider) v (.b2 (doubleEdge v)) : List Bool → ℤ) [a, b, c, d, e] =
      (tensorSpider.compose (a := .ofList [1, 2]) (b := star (.ofList [2, 1]))
        (c := star (.ofList [1, 1, 1])) (b2g2HWebInv tensorSpider v) (v₂₁ (D := tensorSpider) v) :
          List Bool → ℤ) [a, b, c, d, e] := by
  change v [c, false, b] *
        (v [a, false, false] * v [d, e, false] + v [a, false, true] * v [d, e, true]) +
      v [c, true, b] *
        (v [a, true, false] * v [d, e, false] + v [a, true, true] * v [d, e, true]) =
    ((b2g2HWebInv tensorSpider v : List Bool → ℤ) [a, b, false, false] *
          (v₂₁ (D := tensorSpider) v : List Bool → ℤ) [false, false, c, d, e] +
        (b2g2HWebInv tensorSpider v : List Bool → ℤ) [a, b, false, true] *
          (v₂₁ (D := tensorSpider) v : List Bool → ℤ) [true, false, c, d, e]) +
      ((b2g2HWebInv tensorSpider v : List Bool → ℤ) [a, b, true, false] *
          (v₂₁ (D := tensorSpider) v : List Bool → ℤ) [false, true, c, d, e] +
        (b2g2HWebInv tensorSpider v : List Bool → ℤ) [a, b, true, true] *
          (v₂₁ (D := tensorSpider) v : List Bool → ℤ) [true, true, c, d, e])
  simp only [b2g2HWebInv_apply, v₂₁_apply]
  cases c <;> simp <;> ring

end Spider.CoreTensorRows

namespace Spider.CoreValueRows

open Spider LinearSpiderData Kuperberg ComplementaryLemmas ComplementaryLemmas.HMove

/-- With bare strands of value `1`, the web `1 ∈ W(11)` carries a bare strand at its endpoints:
the H-move does not attach an H-web (`1 ↦ 6` is not an H-move).
Catalogue: qt-def-h-move-a2-spider. -/
theorem not_isHMove_free_attach_over_bare :
    ¬ LinearSpiderData.IsHMove
      (⟨fun _ => ModuleCat.of ℤ ℤ, fun _ => (1 : ℤ), fun _ _ => LinearMap.mul ℤ ℤ,
        fun _ _ => LinearMap.id, fun _ _ => LinearMap.id⟩ : LinearSpiderData (FreeMonoid ℕ) ℤ)
      (fun _ (n : ℤ) => n) (FreeMonoid.of 1) (2 : ℤ) (3 : ℤ) (c := 1) (1 : ℤ) (6 : ℤ) := by
  rintro ⟨-, ⟨w₀, -, h1, h2⟩ | ⟨w₀, -, h1, -⟩ | ⟨h1, -, -⟩⟩
  · obtain ⟨a, ha, hb⟩ : ∃ a : ℤ, (1 : ℤ) = 1 * a ∧ (6 : ℤ) = 1 * a := ⟨w₀, h1, h2⟩
    omega
  · obtain ⟨a, ha⟩ : ∃ a : ℤ, (1 : ℤ) = 6 * a := ⟨w₀, h1⟩
    omega
  · exact h1 ⟨1, ⟨.label 1, rfl⟩, rfl⟩

/-- The core of `6 ∈ W(11 1)` relative to `[11]` (weight the length) is `1 ∈ W(∅ 1)`, cut off
along the cut path `6 = 6 ∘ 1` through no strand.
Catalogue: qt-def-core-of-a-basis-web-relative-to-a-clasp. -/
theorem isCore_free_six :
    LinearSpiderData.IsCore
      (⟨fun _ => ModuleCat.of ℤ ℤ, fun _ => (1 : ℤ), fun _ _ => LinearMap.mul ℤ ℤ,
        fun _ _ => LinearMap.id, fun _ _ => LinearMap.id⟩ : LinearSpiderData (FreeMonoid ℕ) ℤ)
      (fun _ (n : ℤ) => n) (fun t : FreeMonoid ℕ => t.toList.length)
      (s := FreeMonoid.ofList [1, 1]) (c := FreeMonoid.of 1) (6 : ℤ) 1 (1 : ℤ) :=
  ⟨⟨1, (6 : ℤ), (1 : ℤ), ⟨.label 6, rfl⟩, ⟨.label 1, rfl⟩, rfl⟩,
    ⟨⟨trivial, fun _ _ _ => Nat.zero_le _⟩,
      fun q _ => ⟨q.outer, ⟨.label q.outer, rfl⟩, q.eq_compose, (mul_one _).symm⟩⟩,
    rfl, HEq.rfl⟩

/-- A core is cut off along a minimal cut path: `1` beyond a path through two strands (weight `2`,
while `6 = 6 ∘ 1` has weight `0`) is not a core of `6 ∈ W(11 1)`.
Catalogue: qt-def-core-of-a-basis-web-relative-to-a-clasp. -/
theorem not_isCore_free_nonminimal :
    ¬ LinearSpiderData.IsCore
      (⟨fun _ => ModuleCat.of ℤ ℤ, fun _ => (1 : ℤ), fun _ _ => LinearMap.mul ℤ ℤ,
        fun _ _ => LinearMap.id, fun _ _ => LinearMap.id⟩ : LinearSpiderData (FreeMonoid ℕ) ℤ)
      (fun _ (n : ℤ) => n) (fun t : FreeMonoid ℕ => t.toList.length)
      (s := FreeMonoid.ofList [1, 1]) (c := FreeMonoid.of 1) (6 : ℤ) (FreeMonoid.ofList [1, 1])
      (1 : ℤ) := by
  rintro ⟨p, ⟨hmin, -⟩, hw, -⟩
  have h := hmin.2 (j := ⟨1, (6 : ℤ), (1 : ℤ), ⟨.label 6, rfl⟩, ⟨.label 1, rfl⟩, rfl⟩) trivial
    (Nat.zero_le _)
  simp only [CutPath.weight, hw] at h
  exact absurd h (by decide)

/-- No core of weight `3`: the only basis web, `6 ∈ W(s 1)`, sits at clasps `s` of length `2`.
Catalogue: qt-not-b-c-lambda-the-set-of-cores-of-weight-lambda. -/
theorem not_mem_coresOfWeight_free_three :
    (⟨1, (1 : ℤ)⟩ : (_ : FreeMonoid ℕ) × ℤ) ∉
      LinearSpiderData.coresOfWeight
        (⟨fun _ => ModuleCat.of ℤ ℤ, fun _ => (1 : ℤ), fun _ _ => LinearMap.mul ℤ ℤ,
          fun _ _ => LinearMap.id, fun _ _ => LinearMap.id⟩ : LinearSpiderData (FreeMonoid ℕ) ℤ)
        (fun _ (n : ℤ) => n) (fun t : FreeMonoid ℕ => t.toList.length) (FreeMonoid.of 1)
        (fun s => {y | s.toList.length = 2 ∧ y = (6 : ℤ)}) 3 := by
  rintro ⟨s, hs, w, ⟨h2, -⟩, -⟩
  change s.toList.length = 3 at hs
  omega

/-- From `x x* = 1221` to `x* x = 2112` (`x = 12`, one unit square) every chain of H-webs of
values `6` multiplies by a power of `6`: the stair step of `1` is not `-6`.
Catalogue: qt-con-stair-step-construction-of-a-basis-web-from-its-core. -/
theorem not_isStairStep_free_neg_six :
    ¬ LinearSpiderData.IsStairStep
      (⟨fun _ => ModuleCat.of ℤ ℤ, fun _ => (1 : ℤ), fun _ _ => LinearMap.mul ℤ ℤ,
        fun _ _ => LinearMap.id, fun _ _ => LinearMap.id⟩ : LinearSpiderData (FreeMonoid ℕ) ℤ)
      (FreeMonoid.ofList [1, 2]) (2 : ℤ) (3 : ℤ) 1 (s := FreeMonoid.ofList [1, 2, 2, 1])
      (s' := FreeMonoid.ofList [2, 1, 1, 2]) (1 : ℤ) (-6 : ℤ) := by
  rintro ⟨n, h, -⟩
  have key : ∀ {n : ℕ} {a b}, LinearSpiderData.HChain
      (⟨fun _ => ModuleCat.of ℤ ℤ, fun _ => (1 : ℤ), fun _ _ => LinearMap.mul ℤ ℤ,
        fun _ _ => LinearMap.id, fun _ _ => LinearMap.id⟩ : LinearSpiderData (FreeMonoid ℕ) ℤ)
      (FreeMonoid.ofList [1, 2]) (2 : ℤ) (3 : ℤ) 1 n a b → (b.2 : ℤ) = 6 ^ n * a.2 := by
    intro n a b h
    induction h with
    | refl => simp only [pow_zero, one_mul]
    | attach u v _ ih => refine (congrArg (6 * ·) ih).trans ?_; ring
    | attachInv u v _ ih => refine (congrArg (6 * ·) ih).trans ?_; ring
  have hv : (-6 : ℤ) = 6 ^ n * 1 := key h
  have := pow_pos (by norm_num : (0 : ℤ) < 6) n
  linarith

/-- The stair step attaches one H-web per square: three H-webs (`1221 ↦ 2112 ↦ 1221 ↦ 2112`,
value `216`) is not the stair step of `1` from `1221` to `2112` (`x = 12`).
Catalogue: qt-con-stair-step-construction-of-a-basis-web-from-its-core. -/
theorem not_isStairStep_free_three :
    ¬ LinearSpiderData.IsStairStep
      (⟨fun _ => ModuleCat.of ℤ ℤ, fun _ => (1 : ℤ), fun _ _ => LinearMap.mul ℤ ℤ,
        fun _ _ => LinearMap.id, fun _ _ => LinearMap.id⟩ : LinearSpiderData (FreeMonoid ℕ) ℤ)
      (FreeMonoid.ofList [1, 2]) (2 : ℤ) (3 : ℤ) 1 (s := FreeMonoid.ofList [1, 2, 2, 1])
      (s' := FreeMonoid.ofList [2, 1, 1, 2]) (1 : ℤ) (216 : ℤ) := by
  rintro ⟨n, h, hmin⟩
  have key : ∀ {n : ℕ} {a b}, LinearSpiderData.HChain
      (⟨fun _ => ModuleCat.of ℤ ℤ, fun _ => (1 : ℤ), fun _ _ => LinearMap.mul ℤ ℤ,
        fun _ _ => LinearMap.id, fun _ _ => LinearMap.id⟩ : LinearSpiderData (FreeMonoid ℕ) ℤ)
      (FreeMonoid.ofList [1, 2]) (2 : ℤ) (3 : ℤ) 1 n a b → (b.2 : ℤ) = 6 ^ n * a.2 := by
    intro n a b h
    induction h with
    | refl => simp only [pow_zero, one_mul]
    | attach u v _ ih => refine (congrArg (6 * ·) ih).trans ?_; ring
    | attachInv u v _ ih => refine (congrArg (6 * ·) ih).trans ?_; ring
  have h1 := hmin 1 _ (HChain.attach (z := (1 : ℤ)) 1 1 (HChain.refl _))
  have hv : (216 : ℤ) = 6 ^ n * 1 := key h
  interval_cases n <;> norm_num at hv

/-- In the `G₂` spider, the single edges that replace double edges in the two directions are turned
into each other by one strand.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem rotate_contraction_g2 {R : Type*} [CommRing R] {D : LinearSpiderData (FreeMonoid ℕ) R}
    (hD : D.toSpiderData.IsPreSpider) (T : D.W (.ofList [1, 1, 1])) :
    D.rotate (.of 1) (.ofList [1, 1, 1]) (SingleVertex.g2 T).contraction =
      D.compose (a := .ofList [1, 1]) (b := .of 1) (c := .ofList [1, 1]) T T :=
  (congrArg (D.rotate (.of 1) (.ofList [1, 1, 1])) (eq_of_heq (hD.rotate_one_left
    (.ofList [1, 1, 1, 1]) (SingleVertex.g2 T).contraction)).symm).trans
    (eq_of_heq (hD.rotate_rotate_rotate (.of 1) (.ofList [1, 1, 1]) 1
      (D.compose (a := .ofList [1, 1]) (b := .of 1) (c := .ofList [1, 1]) T T)))

/-- A `Y` at the endpoints (`2 = y₁₂ ∘ 1`, with vertices `2` and `5`) is turned, `2 ↦ 2`; no H-web
is attached to it (which would give `10`, after the double edge is replaced).
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem not_isB2G2HMove_free_attach_over_Y :
    ¬ Kuperberg.IsB2G2HMove
      (⟨fun _ => ModuleCat.of ℤ ℤ, fun _ => (1 : ℤ), fun _ _ => LinearMap.mul ℤ ℤ,
        fun _ _ => LinearMap.id, fun _ _ => LinearMap.id⟩ : LinearSpiderData (FreeMonoid ℕ) ℤ)
      (2 : ℤ) (.b2 (5 : ℤ)) (fun _ (n : ℤ) => n) (c := 1) (2 : ℤ) (10 : ℤ) := by
  rintro ⟨-, (⟨w₀, -, h1, h2⟩ | ⟨T, hT, -⟩ | ⟨-, h1⟩ | ⟨w₁, -, h1, -⟩) | ⟨h1, -⟩⟩
  · obtain ⟨a, ha, hb⟩ : ∃ a : ℤ, (2 : ℤ) = 2 * a ∧ (10 : ℤ) = 2 * a := ⟨w₀, h1, h2⟩
    omega
  · cases hT
  · have h : (2 : ℤ) = 4 * 10 := h1
    omega
  · obtain ⟨a, ha⟩ : ∃ a : ℤ, (2 : ℤ) = 2 * 5 * a := ⟨w₁, h1⟩
    omega
  · exact h1 ⟨(2 : ℤ), .inl ⟨1, ⟨.label 1, rfl⟩, rfl, rfl⟩⟩

/-- At endpoints `2` and `1`, a `Y` (`2 = y₂₁ ∘ 1`) is turned, `2 ↦ 2`; no H-web is attached to it
(which would give `10`, after the double edge is replaced).
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem not_isB2G2HMoveRev_free_attach_over_Y :
    ¬ Kuperberg.IsB2G2HMoveRev
      (⟨fun _ => ModuleCat.of ℤ ℤ, fun _ => (1 : ℤ), fun _ _ => LinearMap.mul ℤ ℤ,
        fun _ _ => LinearMap.id, fun _ _ => LinearMap.id⟩ : LinearSpiderData (FreeMonoid ℕ) ℤ)
      (2 : ℤ) (.b2 (5 : ℤ)) (fun _ (n : ℤ) => n) (c := 1) (2 : ℤ) (10 : ℤ) := by
  rintro ⟨-, (⟨w₀, -, h1, h2⟩ | ⟨T, hT, -⟩ | ⟨-, h1⟩ | ⟨w₁, -, h1, -⟩) | ⟨h1, -⟩⟩
  · obtain ⟨a, ha, hb⟩ : ∃ a : ℤ, (2 : ℤ) = 2 * a ∧ (10 : ℤ) = 2 * a := ⟨w₀, h1, h2⟩
    omega
  · cases hT
  · have h : (2 : ℤ) = 4 * 10 := h1
    omega
  · obtain ⟨a, ha⟩ : ∃ a : ℤ, (2 : ℤ) = 2 * 5 * a := ⟨w₁, h1⟩
    omega
  · exact h1 ⟨(2 : ℤ), .inl ⟨1, ⟨.label 1, rfl⟩, rfl, rfl⟩⟩

/-- Let the stitch along a strand `1` be the multiplication by `3`, and let the vertices be `1` and
`5`. The web `1` has none of the exceptional parts at its endpoints (each gives a multiple of `3`),
but ends at a vertex, `1 = v₁₂ ∘ 1`: an H-web is attached and the double edge replaced,
`1 ↦ x₂₁ ∘ 1 = 3 · 5 = 15`. These data satisfy no laws, which the H-moves do not need.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem isB2G2HMove_weighted_contract :
    Kuperberg.IsB2G2HMove
      (⟨fun _ => ModuleCat.of ℤ ℤ, fun _ => (1 : ℤ), fun _ _ => LinearMap.mul ℤ ℤ,
        fun _ _ => LinearMap.id,
        fun a _ => LinearMap.mul ℤ ℤ (if a.toList = [1] then 3 else 1)⟩ :
          LinearSpiderData (FreeMonoid ℕ) ℤ)
      (1 : ℤ) (.b2 (5 : ℤ)) (fun _ (n : ℤ) => n) (c := 1) (1 : ℤ) (15 : ℤ) := by
  refine ⟨⟨.label 1, rfl⟩, .inr ⟨?_, .inl ⟨1, ⟨.label 1, rfl⟩, rfl, rfl⟩⟩⟩
  rintro ⟨w, ⟨w₀, -, h, -⟩ | ⟨T, hT, -⟩ | ⟨-, h⟩ | ⟨w₁, -, h, -⟩⟩
  · obtain ⟨a, ha⟩ : ∃ a : ℤ, (1 : ℤ) = 3 * (1 * a) := ⟨w₀, h⟩
    omega
  · cases hT
  · obtain ⟨a, ha⟩ : ∃ a : ℤ, (1 : ℤ) = 1 * (3 * a) := ⟨w, h⟩
    omega
  · obtain ⟨a, ha⟩ : ∃ a : ℤ, (1 : ℤ) = 1 * (15 * a) := ⟨w₁, h⟩
    omega

/-- The double edges to be replaced when an H-web is attached and to be restored when one is removed
have different directions. To see this, let a web with four ends be multiplied by `7` when its first
end becomes the last one, if all ends have type `1`. With vertices `2` and `5`, an H-web at the
endpoints with its double edge replaced is then `2 · (7 · 5)`, and not `2 · 5`: `70 ↦ 2`.
Catalogue: qt-def-h-move-b2-and-g2-spiders. -/
theorem isB2G2HMove_weighted_undo :
    Kuperberg.IsB2G2HMove
      (⟨fun _ => ModuleCat.of ℤ ℤ, fun _ => (1 : ℤ), fun _ _ => LinearMap.mul ℤ ℤ,
        fun _ b => LinearMap.mul ℤ ℤ (if b.toList = [1, 1, 1] then 7 else 1),
        fun _ _ => LinearMap.id⟩ : LinearSpiderData (FreeMonoid ℕ) ℤ)
      (2 : ℤ) (.b2 (5 : ℤ)) (fun _ (n : ℤ) => n) (c := 1) (70 : ℤ) (2 : ℤ) :=
  ⟨⟨.label 70, rfl⟩, .inl (.inr (.inr (.inr ⟨1, ⟨.label 1, rfl⟩, rfl, rfl⟩)))⟩

end Spider.CoreValueRows
