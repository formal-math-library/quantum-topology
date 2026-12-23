/-
Tests of the skeins of coloured trees.
-/
import Canon.Lemmas.TemperleyLieb.NegligibleGenerated
import Canon.Published2.TemperleyLieb.Reflection
import Canon.Published2.TemperleyLieb.TreeSkein

/-!
# Tests of the skeins of coloured trees

The skeins of trees with different roots are orthogonal, and those with the same root pair to a
multiple of the idempotent of the root; the values for the vertices with two leaves of colour one.
-/

namespace Published2.TemperleyLieb.TreeSkeinSanity

open CategoryTheory TemperleyLiebB Polynomial

universe u

variable {K : Type u} [Field K] {δ : K} {c d n : ℕ}

/-- Property. The root edge carries its idempotent. -/
theorem clasp_comp_skein (hΔ : ∀ l < c, (Chebyshev.S K l).eval δ ≠ 0) (t : ColouredTree c n) :
    clasp K δ c ≫ t.skein K δ = t.skein K δ := by
  have h : clasp K δ c ≫ clasp K δ c = clasp K δ c :=
    jonesWenzl_mul_self fun l hl => (hΔ l hl).isUnit
  cases t with
  | edge => exact h
  | vertex ha hb hc he l r => rw [ColouredTree.skein, ← Category.assoc, h]

/-- Property. The same for the tree that merges the leaves. -/
theorem reflect_skein_comp_clasp (hΔ : ∀ l < c, (Chebyshev.S K l).eval δ ≠ 0)
    (t : ColouredTree c n) :
    reflect δ c n (t.skein K δ) ≫ clasp K δ c = reflect δ c n (t.skein K δ) := by
  have h : reflect δ c c (clasp K δ c) = clasp K δ c :=
    flip_jonesWenzl fun l hl => (hΔ l hl).isUnit
  conv_rhs => rw [← clasp_comp_skein hΔ t]
  refine Eq.trans ?_ (flipLin_compose δ (clasp K δ c) (t.skein K δ)).symm
  exact congrArg (reflect δ c n (t.skein K δ) ≫ ·) h.symm

/-- Property. The skein of one tree, merged by the reflection of another with a root of a different
colour, is zero. -/
theorem skein_comp_reflect_of_ne {s : ℕ} (hΔ : ∀ l < s, (Chebyshev.S K l).eval δ ≠ 0) (hc : c < s)
    (hd : d < s) (hcd : c ≠ d) (t : ColouredTree c n) (t' : ColouredTree d n) :
    t.skein K δ ≫ reflect δ d n (t'.skein K δ) = 0 := by
  rw [← clasp_comp_skein (fun l hl => hΔ l (hl.trans hc)) t,
    ← reflect_skein_comp_clasp (fun l hl => hΔ l (hl.trans hd)) t', Category.assoc,
    ← Category.assoc (t.skein K δ)]
  exact jonesWenzl_comp_comp_eq_zero s hΔ hc hd hcd _ rfl _ rfl _

/-- Property. If the roots have the same colour, the result is a multiple of the idempotent. -/
theorem exists_skein_comp_reflect (hΔ : ∀ l < c, (Chebyshev.S K l).eval δ ≠ 0)
    (t t' : ColouredTree c n) :
    ∃ x : K, t.skein K δ ≫ reflect δ c n (t'.skein K δ) = x • clasp K δ c := by
  rw [← clasp_comp_skein hΔ t, ← reflect_skein_comp_clasp hΔ t', Category.assoc,
    ← Category.assoc (t.skein K δ)]
  exact exists_jonesWenzl_comp_comp_eq_smul hΔ _ rfl _

/-- Property. A strand that turns back in a leaf gives zero. -/
theorem skein_edge_two (h : δ ≠ 0) :
    (ColouredTree.edge 2).skein K δ ≫ homBasis K δ 2 2 (Diagram.cupCap 0 (by decide)) = 0 := by
  refine gen_mul_jonesWenzl (k := K) (δ := δ) (n := 2) (fun j hj => ?_) 0 (by decide)
  interval_cases j
  · simp
  · simpa using h

/-- The vertex with a root of colour `c` and two leaves of colour one. -/
def pair (hc : c ≤ 2) (he : Even (1 + 1 + c)) : ColouredTree c 2 :=
  .vertex (a := 1) (b := 1) (by omega) (by omega) hc he (.edge 1) (.edge 1)

/-- The skein of this tree is its diagram below the idempotent of the root. -/
theorem skein_pair (hc : c ≤ 2) (he : Even (1 + 1 + c)) :
    (pair hc he).skein K δ = clasp K δ c ≫
      homBasis K δ c 2 (fork (a := 1) (b := 1) (by omega) (by omega) hc he) := by
  have h : tensorLin (clasp K δ 1) (clasp K δ 1) = 𝟙 (TLCat.obj K δ 2) := by
    refine (tensorLin_single_single (Diagram.id 1) (Diagram.id 1) (1 : K) 1).trans ?_
    rw [one_mul, show (Diagram.id 1).tensor (Diagram.id 1) = Diagram.id 2 by decide]
    rfl
  exact congrArg (clasp K δ c ≫ ·) ((congrArg (_ ≫ ·) h).trans (Category.comp_id _))

/-- Value. With a root of colour two it is the idempotent on two strands. -/
theorem skein_pair_two : (pair le_rfl (by decide)).skein K δ = clasp K δ 2 := by
  rw [skein_pair, show fork (a := 1) (b := 1) (c := 2) (by decide) (by decide) le_rfl (by decide) =
    Diagram.id 2 by decide]
  exact Category.comp_id _

/-- Value. With a root of colour zero it is an arc, which closes to a circle. -/
theorem skein_pair_zero : (pair zero_le_two (by decide)).skein K δ ≫
    reflect δ 0 2 ((pair zero_le_two (by decide)).skein K δ) = δ • 𝟙 (TLCat.obj K δ 0) := by
  have h : (pair zero_le_two (by decide)).skein K δ = homBasis K δ 0 2 (Diagram.rainbowCup 1) := by
    rw [skein_pair, show fork (a := 1) (b := 1) (c := 0) (by decide) (by decide) zero_le_two
      (by decide) = Diagram.rainbowCup 1 by decide]
    exact Category.id_comp _
  have h1 : compose δ (Finsupp.single (Diagram.rainbowCup 1) 1)
      (Finsupp.single (Diagram.rainbowCup 1).flip 1) = δ • Finsupp.single (Diagram.id 0) (1 : K) := by
    rw [compose_single_single, show (Diagram.rainbowCup 1).loops (Diagram.rainbowCup 1).flip = 1 by
      decide, show (Diagram.rainbowCup 1).comp (Diagram.rainbowCup 1).flip = Diagram.id 0 by decide]
    simp
  rw [h]
  exact (congrArg (compose δ _) (flipLin_single (Diagram.rainbowCup 1) 1)).trans h1

end Published2.TemperleyLieb.TreeSkeinSanity
