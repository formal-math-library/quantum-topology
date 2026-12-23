/-
Tests for the action of planar tangles on the Fuss–Catalan algebras.
-/
import Canon.TemperleyLieb.FussCatalan.TangleValue
import Canon.Lemmas.TemperleyLieb.FussCatalan
import Canon.Lemmas.TemperleyLieb.FussCatalan.SelfPresentation
import Canon.Lemmas.TemperleyLieb.FussCatalan.TangleMap
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Tests for tangles acting on Fuss–Catalan diagrams

With two colours and the loop values `2`, `3`: the empty list is the unit, a cup above a cap is
the generator with nested arcs, a box is filled with its label among straight strings, a closed
string gives `6`, a string pulled straight gives the unit (for all colours and loop values a
zigzag anywhere in a tangle may be removed), lists are read from the top, and the
inner generator closed around the right gives `2`, the value of the outer colour.  For all colours
and loop values the laws of a planar algebra hold: isotopic lists have one value, stacking
multiplies, a box alone is its label, the value is linear in each label, and a tangle inside a
tangle may be replaced by the box of its value.
-/

namespace TemperleyLiebB.FussCatalanTangleValueSanity

open TemperleyLiebB FussCatalan PlanarAlgebraB

/-- The loop values `2` and `3`. -/
abbrev w₂₃ : Fin 2 → ℚ := ![2, 3]

variable {K : Type} [CommRing K] {p q r s t : ℕ} {col : ℕ → Fin 2} {w : Fin 2 → K}

/-- A stack of three diagrams: its diagram and the loops of each colour. -/
theorem compose_three {x : ColouredDiagram col p q} {y : ColouredDiagram col q r}
    {z : ColouredDiagram col r s} (R : ColouredDiagram col p s) (e : Fin 2 → ℕ)
    (hR : (x.comp y).comp z = R)
    (he : ∀ i, x.1.colouredLoops col i y.1 + (x.comp y).1.colouredLoops col i z.1 = e i) :
    colouredCompose col w (colouredCompose col w (Finsupp.single x 1) (Finsupp.single y 1))
      (Finsupp.single z 1) = Finsupp.single R (w 0 ^ e 0 * w 1 ^ e 1) := by
  rw [colouredCompose_single_single, colouredCompose_single_single, hR, ← he 0, ← he 1,
    Fin.prod_univ_two, Fin.prod_univ_two, pow_add, pow_add]
  congr 1; ring

/-- A stack of four diagrams: its diagram and the loops of each colour. -/
theorem compose_four {x : ColouredDiagram col p q} {y : ColouredDiagram col q r}
    {z : ColouredDiagram col r s} {u : ColouredDiagram col s t} (R : ColouredDiagram col p t)
    (e : Fin 2 → ℕ) (hR : ((x.comp y).comp z).comp u = R)
    (he : ∀ i, x.1.colouredLoops col i y.1 + (x.comp y).1.colouredLoops col i z.1 +
      ((x.comp y).comp z).1.colouredLoops col i u.1 = e i) :
    colouredCompose col w (colouredCompose col w
      (colouredCompose col w (Finsupp.single x 1) (Finsupp.single y 1)) (Finsupp.single z 1))
      (Finsupp.single u 1) = Finsupp.single R (w 0 ^ e 0 * w 1 ^ e 1) := by
  rw [colouredCompose_single_single, colouredCompose_single_single, colouredCompose_single_single,
    hR, ← he 0, ← he 1, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, pow_add,
    pow_add, pow_add, pow_add]
  congr 1; ring

/-- A stack of five diagrams: its diagram and the loops of each colour. -/
theorem compose_five {v : ℕ} {x : ColouredDiagram col p q} {y : ColouredDiagram col q r}
    {z : ColouredDiagram col r s} {u : ColouredDiagram col s t} {o : ColouredDiagram col t v}
    (R : ColouredDiagram col p v) (e : Fin 2 → ℕ) (hR : (((x.comp y).comp z).comp u).comp o = R)
    (he : ∀ i, x.1.colouredLoops col i y.1 + (x.comp y).1.colouredLoops col i z.1 +
      ((x.comp y).comp z).1.colouredLoops col i u.1 +
      (((x.comp y).comp z).comp u).1.colouredLoops col i o.1 = e i) :
    colouredCompose col w (colouredCompose col w (colouredCompose col w
      (colouredCompose col w (Finsupp.single x 1) (Finsupp.single y 1)) (Finsupp.single z 1))
      (Finsupp.single u 1)) (Finsupp.single o 1) = Finsupp.single R (w 0 ^ e 0 * w 1 ^ e 1) := by
  rw [colouredCompose_single_single, colouredCompose_single_single, colouredCompose_single_single,
    colouredCompose_single_single, hR, ← he 0, ← he 1, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.prod_univ_two, Fin.prod_univ_two, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  congr 1; ring

/-- Without loops the value is the diagram. -/
theorem single_pow_zero {n : ℕ} (R : ColouredDiagram (colour 2) (n * 2) (n * 2)) :
    (Finsupp.single R (w₂₃ 0 ^ 0 * w₂₃ 1 ^ 0) : FussCatalan ℚ w₂₃ n) =
      FussCatalan.basis ℚ w₂₃ n R := by
  rw [basis_apply]; simp; rfl

/-- The empty list of slices is the unit. -/
theorem tangleValue_nil (n : ℕ) : tangleValue w₂₃ (n := n) [] rfl = 1 := rfl

/-- A cup above a cap at the first two strings is the generator with nested arcs. -/
theorem tangleValue_jonesE :
    tangleValue w₂₃ (n := 2) [Slice.cup 0, Slice.cap 0] ⟨le_rfl, Nat.le_refl _, rfl⟩ =
      blockGen w₂₃ 2 1 2 le_rfl one_lt_two le_rfl := by
  refine (compose_three _ (fun _ => 0) ?_ ?_).trans (single_pow_zero _)
  · decide +kernel
  · decide +kernel

/-- A cup above a cap at the last two of three strings is the generator at the second boundary. -/
theorem tangleValue_jonesE_second :
    tangleValue w₂₃ (n := 3) [Slice.cup 1, Slice.cap 1]
        ⟨Nat.le_refl 3, Nat.le_refl _, rfl⟩ =
      blockGen w₂₃ 3 2 2 one_le_two (by norm_num) le_rfl := by
  refine (compose_three _ (fun _ => 0) ?_ ?_).trans (single_pow_zero _)
  · decide +kernel
  · decide +kernel

/-- A zigzag is a straight string, whichever way it bends. -/
theorem tangleValue_zigzag :
    tangleValue w₂₃ (n := 1) [Slice.cap 1, Slice.cup 0] ⟨Nat.le_refl 1, by exact Nat.le_succ 2, rfl⟩ =
        1 ∧
      tangleValue w₂₃ (n := 1) [Slice.cap 0, Slice.cup 1] ⟨Nat.zero_le 1, Nat.le_refl 3, rfl⟩ = 1 := by
  constructor <;>
  · refine (compose_three (ColouredDiagram.id (colour 2) (1 * 2)) (fun _ => 0) ?_ ?_).trans
      ((single_pow_zero _).trans basis_id)
    · decide +kernel
    · decide +kernel

/-- A closed string gives the product of the loop values of both colours, in an unshaded and in
a shaded region. -/
theorem tangleValue_circle :
    tangleValue w₂₃ (n := 0) [Slice.cap 0, Slice.cup 0] ⟨le_rfl, le_rfl, rfl⟩ =
        (Finsupp.single (ColouredDiagram.id (colour 2) (0 * 2)) 6 : FussCatalan ℚ w₂₃ 0) ∧
      tangleValue w₂₃ (n := 1) [Slice.cap 1, Slice.cup 1] ⟨le_rfl, Nat.le_refl 3, rfl⟩ =
        (Finsupp.single (ColouredDiagram.id (colour 2) (1 * 2)) 6 : FussCatalan ℚ w₂₃ 1) := by
  constructor <;>
  · refine (compose_three (ColouredDiagram.id (colour 2) _) (fun _ => 1) ?_ ?_).trans ?_
    · decide +kernel
    · decide +kernel
    · norm_num; rfl

/-- The diagram with the inner arcs alone on two blocks. -/
abbrev dF : ColouredDiagram (colour 2) (2 * 2) (2 * 2) :=
  ColouredDiagram.cast (by rfl : 1 + (1 + 1) + 1 = 2 * 2) (by rfl : 1 + (1 + 1) + 1 = 2 * 2)
    ⟨_, isColoured_blockDiagram (k := 2) (j := 1) (r := 1) le_rfl one_le_two 1⟩

/-- A box alone has the value of its label, here five times a diagram. -/
theorem tangleValue_box :
    tangleValue w₂₃ (n := 2)
        [((0 : ℕ), Sum.inr ⟨2, (Finsupp.single dF 5 : FussCatalan ℚ w₂₃ 2)⟩)]
        ⟨⟨le_rfl, rfl⟩, rfl⟩ =
      (Finsupp.single dF 5 : FussCatalan ℚ w₂₃ 2) := by
  show colouredCompose (colour 2) w₂₃ (Finsupp.single _ 1)
    (Finsupp.mapDomain _ (Finsupp.single dF 5)) = Finsupp.single dF 5
  erw [Finsupp.mapDomain_single, colouredCompose_single_single]
  congr 1
  · decide +kernel
  · rw [Fin.prod_univ_two]
    have h : ∀ x : ℚ, 1 * 5 * (x ^ 0 * x ^ 0) = 5 := fun x => by simp
    exact h 1

/-- A box with two straight strings on its left is the inner generator at the third boundary:
there too the region on its left is unshaded. -/
theorem tangleValue_box_shift :
    tangleValue w₂₃ (n := 4) [((2 : ℕ), Sum.inr ⟨2, blockGen w₂₃ 2 1 1 le_rfl one_lt_two one_le_two⟩)]
        ⟨⟨le_rfl, rfl⟩, rfl⟩ =
      blockGen w₂₃ 4 3 1 (by norm_num) (by norm_num) one_le_two := by
  show colouredCompose (colour 2) w₂₃ (Finsupp.single _ 1)
    (Finsupp.mapDomain _ (Finsupp.single _ 1)) = Finsupp.single _ 1
  erw [Finsupp.mapDomain_single, colouredCompose_single_single]
  congr 1
  · decide +kernel
  · rw [Fin.prod_univ_two]
    have h : ∀ x : ℚ, (1 : ℚ) * 1 * (x ^ 0 * x ^ 0) = 1 := fun x => by simp
    exact h 1

/-- The list is read from the top: the first generator of the list is the left factor. -/
theorem tangleValue_mul :
    tangleValue w₂₃ (n := 3) [Slice.cup 0, Slice.cap 0, Slice.cup 1, Slice.cap 1]
        ⟨Nat.le_succ 2, Nat.zero_le 1, Nat.le_refl 3, Nat.le_refl 1, rfl⟩ =
      blockGen w₂₃ 3 1 2 le_rfl (by norm_num) le_rfl *
        blockGen w₂₃ 3 2 2 one_le_two (by norm_num) le_rfl := by
  let e₁ : ColouredDiagram (colour 2) (3 * 2) (3 * 2) :=
    ColouredDiagram.cast (by rfl : 0 + (2 + 2) + 2 = 3 * 2) (by rfl : 0 + (2 + 2) + 2 = 3 * 2)
      ⟨_, isColoured_blockDiagram (k := 2) (j := 1) (r := 2) le_rfl le_rfl 2⟩
  let e₂ : ColouredDiagram (colour 2) (3 * 2) (3 * 2) :=
    ColouredDiagram.cast (by rfl : 2 + (2 + 2) + 0 = 3 * 2) (by rfl : 2 + (2 + 2) + 0 = 3 * 2)
      ⟨_, isColoured_blockDiagram (k := 2) (j := 2) (r := 2) one_le_two le_rfl 0⟩
  have h : (e₂.1.colouredLoops (colour 2) 0 e₁.1, e₂.1.colouredLoops (colour 2) 1 e₁.1) =
      (0, 0) := by decide +kernel
  simp only [Prod.mk.injEq] at h
  show colouredCompose (colour 2) w₂₃ (colouredCompose (colour 2) w₂₃ (colouredCompose (colour 2) w₂₃
    (colouredCompose (colour 2) w₂₃ (Finsupp.single _ 1) (Finsupp.single _ 1))
      (Finsupp.single _ 1)) (Finsupp.single _ 1)) (Finsupp.single _ 1) = _
  refine (compose_five (e₂.comp e₁) (fun _ => 0) ?_ ?_).trans ((single_pow_zero _).trans ?_)
  · decide +kernel
  · decide +kernel
  · show FussCatalan.basis ℚ w₂₃ 3 (e₂.comp e₁) =
      FussCatalan.basis ℚ w₂₃ 3 e₁ * FussCatalan.basis ℚ w₂₃ 3 e₂
    rw [basis_mul_basis, Fin.prod_univ_two, h.1, h.2]
    simp

/-- The product of the two nested generators of three blocks, a diagram that is not symmetric
in the horizontal midline. -/
abbrev dX : ColouredDiagram (colour 2) (3 * 2) (3 * 2) :=
  (ColouredDiagram.cast (by rfl : 2 + (2 + 2) + 0 = 3 * 2) (by rfl : 2 + (2 + 2) + 0 = 3 * 2)
        ⟨_, isColoured_blockDiagram (k := 2) (j := 2) (r := 2) one_le_two le_rfl 0⟩).comp
  (ColouredDiagram.cast (by rfl : 0 + (2 + 2) + 2 = 3 * 2) (by rfl : 0 + (2 + 2) + 2 = 3 * 2)
        ⟨_, isColoured_blockDiagram (k := 2) (j := 1) (r := 2) le_rfl le_rfl 2⟩)

/-- A box is not turned upside down: a label that is not symmetric keeps its two edges. -/
theorem tangleValue_box_product :
    tangleValue w₂₃ (n := 3)
        [((0 : ℕ), Sum.inr ⟨3, (Finsupp.single dX 1 : FussCatalan ℚ w₂₃ 3)⟩)]
        ⟨⟨le_rfl, rfl⟩, rfl⟩ =
      (Finsupp.single dX 1 : FussCatalan ℚ w₂₃ 3) := by
  show colouredCompose (colour 2) w₂₃ (Finsupp.single _ 1)
    (Finsupp.mapDomain _ (Finsupp.single dX 1)) = Finsupp.single dX 1
  erw [Finsupp.mapDomain_single, colouredCompose_single_single]
  congr 1
  · decide +kernel
  · rw [Fin.prod_univ_two]
    have h : ∀ x : ℚ, (1 : ℚ) * 1 * (x ^ 0 * x ^ 0) = 1 := fun x => by simp
    exact h 1

/-- The inner generator closed around the right gives `2` times a string: the loop has the
colour of the last place. -/
theorem tangleValue_closeRight :
    tangleValue w₂₃ (n := 1)
        [Slice.cap 1, ((0 : ℕ), Sum.inr ⟨2, blockGen w₂₃ 2 1 1 le_rfl one_lt_two one_le_two⟩),
          Slice.cup 1]
        ⟨le_rfl, ⟨Nat.le_succ 2, rfl⟩, Nat.le_refl 3, rfl⟩ =
      (Finsupp.single (ColouredDiagram.id (colour 2) (1 * 2)) 2 : FussCatalan ℚ w₂₃ 1) := by
  show colouredCompose (colour 2) w₂₃ (colouredCompose (colour 2) w₂₃ (colouredCompose (colour 2) w₂₃
    (Finsupp.single _ 1) (Finsupp.single _ 1)) (Finsupp.mapDomain _ (Finsupp.single _ 1)))
    (Finsupp.single _ 1) = _
  erw [Finsupp.mapDomain_single]
  refine (compose_four (ColouredDiagram.id (colour 2) _) ![1, 0] ?_ ?_).trans ?_
  · decide +kernel
  · decide +kernel
  · norm_num; rfl

/-- For every number of colours, all loop values and every tangle, removing a zigzag between two
lists of slices does not change the value. -/
theorem tangleValue_zigzag_general {K : Type*} [CommRing K] {k : ℕ} [NeZero k] (a : Fin k → K)
    {n : ℕ} {u v l : List (Slice fun j => FussCatalan K a j)} (hl : Snake l)
    (h : Valid false n (u ++ l ++ v) n) (h' : Valid false n (u ++ v) n) :
    tangleValue a (u ++ l ++ v) h = tangleValue a (u ++ v) h' :=
  wordValue_eq_of_step a (p := fun _ => True)
    ⟨u, v, l, [], rfl, by simp, Or.inl ⟨hl, rfl⟩⟩ h h'

/-! ### The laws of a planar algebra, for all colours and loop values -/

section Laws

variable {K : Type*} [CommRing K] {k : ℕ} [NeZero k] (a : Fin k → K) {n j : ℕ}

/-- Lists of slices for one tangle up to isotopy have one value. -/
theorem tangleValue_eq_of_ofWord_eq {w w' : List (Slice fun j => FussCatalan K a j)}
    (h : Valid false n w n) (h' : Valid false n w' n)
    (e : TangleB.ofWord w h = TangleB.ofWord w' h') : tangleValue a w h = tangleValue a w' h' :=
  congrArg (tangleMap a) e

/-- Concatenation multiplies the values, the first list being the left factor. -/
theorem tangleValue_append (w w' : List (Slice fun j => FussCatalan K a j))
    (h : Valid false n w n) (h' : Valid false n w' n) :
    tangleValue a (w ++ w') (h.append h') = tangleValue a w h * tangleValue a w' h' :=
  tangleMap_mul a (TangleB.ofWord w h) (TangleB.ofWord w' h')

/-- A box alone has the value of its label. -/
theorem tangleValue_box_general (x : FussCatalan K a n)
    (h : Valid (L := fun j => FussCatalan K a j) false n [Slice.box 0 x] n) :
    tangleValue a [Slice.box 0 x] h = x :=
  tangleMap_box a x

/-- The value is linear in the label of each box. -/
theorem exists_linearMap_tangleValue_box {c p : ℕ}
    {u v : List (Slice fun j => FussCatalan K a j)} (hu : Valid false n u c)
    (hv : Valid false c v n) (hp : p + j ≤ c) (hs : shade false p = false) :
    ∃ F : FussCatalan K a j →ₗ[K] FussCatalan K a n,
      ∀ (x : FussCatalan K a j) (h : Valid (L := fun j => FussCatalan K a j) false n
          (u ++ Slice.box p x :: v) n),
        tangleValue a (u ++ Slice.box p x :: v) h = F x := by
  obtain ⟨F, hF⟩ := exists_linearMap_wordValue_box a hu hv hp hs
  exact ⟨F, hF⟩

/-- **Substitution.** A tangle inside a tangle may be replaced by the box of its value: the
operation of a composite tangle is the composite of the operations. -/
theorem tangleValue_substitution {c p : ℕ} {u t v : List (Slice fun j => FussCatalan K a j)}
    (hu : Valid false n u c) (hp : p + j ≤ c) (hs : shade false p = false)
    (ht : Valid false j t j) (hsh : Valid false c (t.map (Slice.shift p)) c)
    (hv : Valid false c v n) (h : Valid false n (u ++ (t.map (Slice.shift p) ++ v)) n)
    (h' : Valid false n (u ++ ([Slice.box p (tangleValue a t ht)] ++ v)) n) :
    tangleValue a (u ++ (t.map (Slice.shift p) ++ v)) h =
      tangleValue a (u ++ ([Slice.box p (tangleValue a t ht)] ++ v)) h' := by
  have hb : Valid (L := fun j => FussCatalan K a j) false c
      [Slice.box p (tangleValue a t ht)] c := ⟨⟨hp, hs⟩, by show c - j + j = c; omega⟩
  show wordValue a _ n n h = wordValue a _ n n h'
  rw [wordValue_append a u _ hu (hsh.append hv), wordValue_append a u _ hu (hb.append hv),
    wordValue_append a _ v hsh hv, wordValue_append a _ v hb hv,
    wordValue_shift_eq_box a hp hs t ht hsh hb]

end Laws

end TemperleyLiebB.FussCatalanTangleValueSanity
